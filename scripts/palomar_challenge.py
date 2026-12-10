#!/usr/bin/env python3
"""Generate and byte-check the root Palomar Challenge and Comparator config.

The definition closure comes from the frozen declaration dependency manifest,
cross-checked against the transitive definition imports in the two existing
per-theorem Challenge modules.  Theorem proof bodies are excluded from this
closure, as in scripts/semantic_closure.py; only each theorem's statement is
copied into the root Challenge.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
MANIFEST_PATH = ROOT / "formalization" / "declarations.json"
CHALLENGE_PATH = ROOT / "Challenge.lean"
COMPARATOR_PATH = ROOT / "comparator.json"
ROOTS = ("GKEK.ek_cusp", "GKEK.ek_diffusive")
PERMITTED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
BASE_OPEN = (
    "open MeasureTheory Filter Topology Set Asymptotics",
    "open scoped ENNReal NNReal Laplacian",
)
DEFINITION_COMMANDS = {"def", "abbrev", "structure"}

HEADER = """/-
Copyright (c) 2026 Benny Avelin, Marçal Font. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font
-/
module

public import Mathlib

/-!
# Palomar Challenge

This module states the two main results of the paper: `GKEK.ek_cusp` for a cusp saddle and
`GKEK.ek_diffusive` for a diffusive saddle. The frozen definitions in their semantic closure are
included here so the statements can be checked using Mathlib alone. Each theorem has one deliberate
`sorry`; the matching proofs are supplied by the library through `Solution.lean`.

The declaration commands and their docstrings are generated from the frozen declaration slices by
`scripts/palomar_challenge.py`. The theorem proof bodies are replaced by the deliberate holes.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

"""


def fail(message: str) -> "NoReturn":
    raise SystemExit(f"palomar_challenge.py: {message}")


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_records() -> tuple[list[dict[str, Any]], dict[str, dict[str, Any]]]:
    try:
        document = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        fail(f"cannot read {MANIFEST_PATH.relative_to(ROOT)}: {error}")
    declarations = document.get("declarations")
    if not isinstance(declarations, list):
        fail("formalization/declarations.json has no declarations list")
    by_export = {entry.get("export"): entry for entry in declarations}
    if any(not isinstance(name, str) or not name for name in by_export):
        fail("manifest contains a declaration without an export name")
    for root in ROOTS:
        if root not in by_export or by_export[root].get("kind") != "theorem":
            fail(f"manifest does not contain frozen theorem {root}")
    return declarations, by_export


def manifest_closure(
    by_export: dict[str, dict[str, Any]],
) -> list[dict[str, Any]]:
    """Return a dependency-first closure of definitions in the two theorem types."""
    ordered: list[str] = []
    visiting: set[str] = set()
    visited: set[str] = set()

    def visit(name: str) -> None:
        record = by_export.get(name)
        if record is None:
            fail(f"manifest dependency {name} has no declaration record")
        if record.get("kind") == "theorem":
            # The semantic baseline walks theorem types and omits theorem proof bodies.
            return
        if name in visited:
            return
        if name in visiting:
            fail(f"cycle in frozen definition dependencies at {name}")
        visiting.add(name)
        dependencies = record.get("depends_on", [])
        if not isinstance(dependencies, list):
            fail(f"{name} has a malformed depends_on list")
        for dependency in dependencies:
            if not isinstance(dependency, str):
                fail(f"{name} has a non-string dependency")
            if dependency in by_export and by_export[dependency].get("kind") != "theorem":
                visit(dependency)
            elif dependency not in by_export and dependency.startswith("GKEK."):
                fail(f"{name} depends on unmanifested project declaration {dependency}")
        visiting.remove(name)
        visited.add(name)
        ordered.append(name)

    for root in ROOTS:
        for dependency in by_export[root].get("depends_on", []):
            if dependency in by_export and by_export[dependency].get("kind") != "theorem":
                visit(dependency)

    # Keep all ordinary GKEK definitions before Raw definitions, and definitions
    # which use Raw declarations after them. This preserves dependency order while
    # keeping the Challenge in one outer namespace and one nested Raw namespace.
    raw = [name for name in ordered if name.startswith("GKEK.Raw.")]

    def depends_on_raw(name: str, seen: set[str] | None = None) -> bool:
        if name.startswith("GKEK.Raw."):
            return True
        seen = seen or set()
        if name in seen:
            return False
        seen.add(name)
        for dependency in by_export[name].get("depends_on", []):
            if dependency in by_export and by_export[dependency].get("kind") != "theorem":
                if depends_on_raw(dependency, seen):
                    return True
        return False

    base = [name for name in ordered if not depends_on_raw(name)]
    dependent = [
        name for name in ordered
        if not name.startswith("GKEK.Raw.") and depends_on_raw(name)
    ]
    result = base + raw + dependent
    position = {name: index for index, name in enumerate(result)}
    if len(position) != len(result):
        fail("definition closure contains duplicate exports")
    for name in result:
        for dependency in by_export[name].get("depends_on", []):
            if dependency in position and position[dependency] >= position[name]:
                fail(f"topological order places {dependency} after {name}")
    return [by_export[name] for name in result]


def imported_definition_modules(by_export: dict[str, dict[str, Any]]) -> set[str]:
    """Walk the frozen definition imports already declared by the two Challenges."""
    import_re = re.compile(
        r"^(?:public )?import (GeometricKineticEK\.Frozen\.Defs\.[A-Za-z0-9_.]+)$",
        re.MULTILINE,
    )
    pending: list[str] = []
    for path in (
        ROOT / "GeometricKineticEKAudit/Challenge/EkCusp.lean",
        ROOT / "GeometricKineticEKAudit/Challenge/EkDiffusive.lean",
    ):
        try:
            source = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError) as error:
            fail(f"cannot read existing Challenge imports in {path.relative_to(ROOT)}: {error}")
        pending.extend(import_re.findall(source))

    module_to_path: dict[str, str] = {}
    for record in by_export.values():
        module = record.get("module")
        path = record.get("path")
        if isinstance(module, str) and isinstance(path, str):
            module_to_path[module] = path

    visited: set[str] = set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        if module not in module_to_path:
            fail(f"existing Challenge imports unmanifested frozen definition module {module}")
        visited.add(module)
        path = ROOT / module_to_path[module]
        source = path.read_text(encoding="utf-8")
        pending.extend(import_re.findall(source))
    return visited


def command_name(export: str) -> tuple[str, str]:
    prefix = "GKEK."
    if not export.startswith(prefix):
        fail(f"unexpected frozen export namespace: {export}")
    local = export[len(prefix):]
    if local.startswith("Raw."):
        return "Raw", local[len("Raw."):]
    return "GKEK", local


def extract_declaration(record: dict[str, Any]) -> tuple[str, tuple[str, ...]]:
    relative = record.get("path")
    export = record.get("export")
    kind = record.get("kind")
    if not isinstance(relative, str) or not isinstance(export, str):
        fail("declaration record is missing path or export")
    source_path = ROOT / relative
    if source_path.is_symlink() or not source_path.is_file():
        fail(f"frozen source is not a regular file: {relative}")
    raw = source_path.read_bytes()
    expected_file_sha = record.get("file_sha256")
    actual_file_sha = hashlib.sha256(raw).hexdigest()
    if expected_file_sha != actual_file_sha:
        fail(f"whole-file hash mismatch for release copy {relative}")
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        fail(f"frozen source is not UTF-8: {relative}: {error}")

    namespace, expected_name = command_name(export)
    lines = source.splitlines()
    found: list[int] = []
    for index, line in enumerate(lines):
        match = re.match(r"\s*(abbrev|def|structure|theorem)\s+([^\s(:{]+)", line)
        if match and match.group(1) == kind and match.group(2) == expected_name:
            found.append(index)
    if len(found) != 1:
        fail(f"expected one {kind} {expected_name} in {relative}; found {len(found)}")
    command_index = found[0]
    docs = [
        index for index in range(command_index)
        if lines[index].lstrip().startswith("/--")
    ]
    if not docs:
        fail(f"no declaration docstring for {export} in {relative}")
    start = docs[-1]
    ends = [
        index for index in range(command_index + 1, len(lines))
        if lines[index].strip() in {"end GKEK", "end GKEK.Raw"}
    ]
    if len(ends) != 1:
        fail(f"expected one namespace end after {export} in {relative}; found {len(ends)}")
    block = "\n".join(lines[start:ends[0]]).rstrip()
    expected_declaration_sha = record.get("declaration_sha256")
    if sha256(block) != expected_declaration_sha:
        fail(
            f"frozen declaration slice hash mismatch for {export}: "
            f"expected {expected_declaration_sha}, got {sha256(block)}"
        )

    source_opens = [line.strip() for line in lines if line.startswith("open ")]
    extras: list[str] = []
    base_unscoped = {"MeasureTheory", "Filter", "Topology", "Set", "Asymptotics"}
    base_scoped = {"ENNReal", "NNReal", "Laplacian"}
    for line in source_opens:
        words = line.split()
        if len(words) >= 3 and words[:2] == ["open", "scoped"]:
            extra = [word for word in words[2:] if word not in base_scoped]
            if extra:
                extras.append("open scoped " + " ".join(extra))
        elif len(words) > 1:
            extra = [word for word in words[1:] if word not in base_unscoped]
            if extra:
                extras.append("open " + " ".join(extra))
    return block, tuple(dict.fromkeys(extras))


def challenge_block(record: dict[str, Any], block: str) -> tuple[str, str | None]:
    if record.get("kind") != "theorem":
        return block, None
    marker = ":= by\n"
    location = block.rfind(marker)
    if location < 0:
        fail(f"cannot locate the frozen proof boundary in {record['export']}")
    proof = block[location + len(marker):].strip()
    if not re.fullmatch(r"exact GKEK\.Internal\.[A-Za-z0-9_']+(?: .+)?", proof):
        fail(f"unexpected sealed proof body for {record['export']}; review generator before use")
    challenge = block[:location] + marker + "  sorry"
    return challenge, block[:location]


def render_wrapped(block: str, extras: tuple[str, ...]) -> str:
    if not extras:
        return block
    return "section\n" + "\n".join(extras) + "\n\n" + block + "\nend"


def generate() -> tuple[str, dict[str, Any], list[tuple[str, str, str]]]:
    _, by_export = load_records()
    definitions = manifest_closure(by_export)
    modules = {record["module"] for record in definitions}
    imports = imported_definition_modules(by_export)
    if modules != imports:
        fail(
            "semantic definition closure disagrees with transitive existing Challenge imports; "
            f"only in manifest={sorted(modules - imports)}, only in imports={sorted(imports - modules)}"
        )

    raw_records = [r for r in definitions if r["export"].startswith("GKEK.Raw.")]
    raw_exports = {r["export"] for r in raw_records}
    base_records = [r for r in definitions if not depends_on_any(r, by_export, raw_exports)]
    dependent_records = [
        r for r in definitions
        if not r["export"].startswith("GKEK.Raw.")
        and depends_on_any(r, by_export, raw_exports)
    ]
    ordered_groups = (base_records, raw_records, dependent_records)
    ordered_records = [r for group in ordered_groups for r in group]
    ordered_position = {r["export"]: i for i, r in enumerate(ordered_records)}
    for record in ordered_records:
        for dependency in record.get("depends_on", []):
            if dependency in ordered_position and ordered_position[dependency] >= ordered_position[record["export"]]:
                fail(f"namespace grouping breaks dependency order: {dependency} after {record['export']}")

    rendered: list[str] = [HEADER.rstrip()]
    identities: list[tuple[str, str, str]] = []
    in_raw = False
    for record in ordered_records:
        wants_raw = record["export"].startswith("GKEK.Raw.")
        if wants_raw and not in_raw:
            rendered.append("namespace Raw")
            in_raw = True
        elif in_raw and not wants_raw:
            rendered.append("end Raw")
            in_raw = False
        source_block, extras = extract_declaration(record)
        rendered_block, statement_prefix = challenge_block(record, source_block)
        if record["export"] == "GKEK.Chart":
            # The frozen `Chart` module has its own generated proof of
            # `1 + 1 ≥ 2`, named `GKEK.Chart._proof_1`. A single-file Challenge
            # would otherwise reuse `GKEK.Phase._proof_1` when elaborating this
            # alias, changing the raw type of later theorem statements. Recreate
            # the auxiliary theorem and scope its instance only to the unchanged
            # frozen Chart command, matching the separate source module context.
            rendered.append(
                "section\n"
                "namespace Chart\n"
                "theorem _proof_1 : (1 + 1).AtLeastTwo := "
                "@Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)\n"
                "end Chart\n"
                "attribute [local instance] Chart._proof_1\n"
                + render_wrapped(rendered_block, extras)
                + "\nend"
            )
        else:
            rendered.append(render_wrapped(rendered_block, extras))
        if record.get("kind") == "theorem":
            identities.append((record["export"], statement_prefix or "", sha256(statement_prefix or "")))
        else:
            identities.append((record["export"], source_block, sha256(source_block)))
    if in_raw:
        rendered.append("end Raw")

    # Theorem statements are emitted after every definition in the selected closure.
    for root in ROOTS:
        source_block, extras = extract_declaration(by_export[root])
        rendered_block, statement_prefix = challenge_block(by_export[root], source_block)
        rendered.append(render_wrapped(rendered_block, extras))
        identities.append((root, statement_prefix or "", sha256(statement_prefix or "")))

    rendered.extend(("end GKEK", "end", ""))
    challenge = "\n\n".join(part.rstrip() for part in rendered if part.strip()) + "\n"
    # Lake Comparator's `definition_names` are definition holes, not all Lean
    # declarations: `structure` commands elaborate to inductives and are rejected
    # there as non-definitions. Their exact declarations remain in Challenge;
    # Comparator checks them through the theorem dependency closure.
    definition_names = [
        r["export"] for r in definitions if r.get("kind") in {"def", "abbrev"}
    ]
    comparator = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": list(ROOTS),
        "permitted_axioms": list(PERMITTED_AXIOMS),
        "definition_names": definition_names,
    }
    return challenge, comparator, identities


def depends_on_any(
    record: dict[str, Any],
    by_export: dict[str, dict[str, Any]],
    targets: set[str],
    seen: set[str] | None = None,
) -> bool:
    export = record["export"]
    if export in targets:
        return True
    seen = seen or set()
    if export in seen:
        return False
    seen.add(export)
    for dependency in record.get("depends_on", []):
        candidate = by_export.get(dependency)
        if candidate and candidate.get("kind") != "theorem":
            if depends_on_any(candidate, by_export, targets, seen):
                return True
    return False


def physical_lines(text: str) -> int:
    return len(text.splitlines())


def write_outputs(challenge: str, comparator: dict[str, Any]) -> None:
    CHALLENGE_PATH.write_text(challenge, encoding="utf-8")
    COMPARATOR_PATH.write_text(json.dumps(comparator, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def check_outputs(
    challenge: str,
    comparator: dict[str, Any],
    identities: list[tuple[str, str, str]],
) -> None:
    try:
        actual_challenge = CHALLENGE_PATH.read_text(encoding="utf-8")
        actual_config = json.loads(COMPARATOR_PATH.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        fail(f"cannot read generated Palomar files: {error}")
    if actual_challenge != challenge:
        fail("Challenge.lean is stale; run python3 scripts/palomar_challenge.py")
    if actual_config != comparator:
        fail("comparator.json is stale; run python3 scripts/palomar_challenge.py")
    allowed_keys = {
        "challenge_module", "solution_module", "theorem_names", "permitted_axioms", "definition_names"
    }
    if set(actual_config) != allowed_keys:
        fail(f"comparator.json has unexpected keys: {sorted(set(actual_config) - allowed_keys)}")
    for name, declaration, digest in identities:
        if declaration not in actual_challenge:
            fail(f"generated Challenge is missing the exact frozen slice for {name}")
        print(f"IDENTITY OK {name} {digest}")
    size = len(actual_challenge.encode("utf-8"))
    lines = physical_lines(actual_challenge)
    print(f"Challenge.lean: {lines} physical lines, {size} bytes")
    if lines > 1000 or size > 100 * 1024:
        fail(f"Challenge exceeds Palomar's hard size limit ({lines} lines, {size} bytes)")
    if len(comparator["definition_names"]) != len(set(comparator["definition_names"])):
        fail("comparator.json definition_names contains duplicates")
    print(
        f"CLOSURE OK {len(comparator['definition_names'])} definitions; "
        f"theorem_names={comparator['theorem_names']}"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify generated files without writing")
    args = parser.parse_args()
    challenge, comparator, identities = generate()
    if args.check:
        check_outputs(challenge, comparator, identities)
    else:
        write_outputs(challenge, comparator)
        check_outputs(challenge, comparator, identities)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
