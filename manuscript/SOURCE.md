# Manuscript source and frozen-declaration provenance

> **License.** The manuscript TeX, figure TeX and figure data are © Benny Avelin and Marçal
> Font and are licensed under the Creative Commons Attribution 4.0 International License
> (CC BY 4.0). [`LICENSE`](LICENSE)
>
> The Lean code and the figure generator are licensed under the Apache License 2.0.
> [`../LICENSE`](../LICENSE) · [`manuscript/figures/generate_cusp_tube.py`](figures/generate_cusp_tube.py)

*A geometric Eyring–Kramers formula for kinetic Langevin operators with
Lipschitz potentials*, by Benny Avelin and Marçal Font.

- Latest committed manuscript snapshot: 2026-12-10, source repository commit
  `86d4995869f6c9e4600201dc414432f91ecf441c`.
- The reader-facing `manuscript.tex` and `figures/` come from that commit. The
  author name in the title block (`\author`) and in the PDF metadata (`pdfauthor`) reads
  “Marçal Font” (owner decision 2026-12-10); no other line differs. The SHA-256 of the
  unmodified `86d4995` `manuscript.tex` is
  `8e7314a6dfce67ebd49f6a9baeed0c3b883bdda2017a3eacfb910bc17942dcd5`; the SHA-256 of this
  copy is listed below. `manuscript.pdf` was compiled from this exact TeX and these exact
  figures with `latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex`;
  the final log has no undefined references or citations.
- The frozen declarations remain pinned to the 2026-11-17 manuscript version at
  commit `93bf053467fd6ab8fd267d087c733d7a8b24f284`, whose TeX SHA-256 is
  `33b8b31fe385586db3d50e8622c3c765acf7355ddaa66233fc78ef61417a9fec`.
  CI resolves the manifest's historical `manuscript/manuscript.tex` path to the
  byte-identical [pinned TeX](pinned/manuscript-93bf053.tex) and verifies it against
  the SHA-256 recorded in `formalization/declarations.json`.
- The owner accepted the round-3 audit on 2026-12-10. It found no substantive
  difference affecting any frozen statement or definition between the pin and
  `86d4995`. The main-theorem blocks `thm:ek-cusp` and `thm:ek-diffusive`, together with
  their assumptions and definitions, are byte-identical apart from line shifts. The
  supporting Cauchy-problem prose has an editorial change but no mathematical change
  affecting a frozen declaration. Evidence: source-project
  `formalization_work/p4/audit3/g0/SOURCE_MAP.md`.
- The label table below gives `(pinned line, latest line)`. Labels and line citations in
  `formalization/declarations.json` continue to identify the pinned source. README line
  references identify the latest snapshot; `docs/ERRATA-AND-DEVIATIONS.md` explicitly
  identifies its line references as pinned-source references.

## SHA-256

```
33b8b31fe385586db3d50e8622c3c765acf7355ddaa66233fc78ef61417a9fec  pinned/manuscript-93bf053.tex
ceb9334c40eabe5fbbdf5d33ba8558e67f53b7c4dc277cf9a0765c7329e6cc77  manuscript.tex
b6788b17489612de58f298e8583617712b881e0b528b415c84f7a995a26d88a6  figures/cusp-tube-data.tex
51c265bae51b85c5533844ac13f7000541c3c54bd9cb0e2c4fcf305f13a54877  figures/cusp-tube.tex
8a12b4a7c5d0139e5eead03ca97b2983b879b66f442760e9f58b277372fcb634  figures/diffusive-neck.tex
3584dfb2b306a0570b0f7656034295bf009f4c9fbf60c5982a8686265dbe161a  figures/generate_cusp_tube.py
466435c38f01e6d377dfd25b1caf5c8d057af75bfabdc8d7309bda3b73121e4a  manuscript.pdf
```

## Labels cited by the two main theorems and their definitions

| Label | Pinned line (2026-11-17) | Latest line (2026-12-10) |
|---|---:|---:|
| `ass:ek-defect` | 357 | 358 |
| `ass:ek-global` | 349 | 350 |
| `ass:ek-profiles` | 316 | 317 |
| `ca:eq:kinetic-cauchy-weak` | 3155 | 3163 |
| `ca:lem:pde-kinetic-evolution` | 3179 | 3187 |
| `def:ek-geometry` | 1799 | 2003 |
| `eq:adjoint` | 126 | 126 |
| `eq:communication-height` | 130 | 130 |
| `eq:confinement` | 107 | 107 |
| `eq:ek-chart` | 309 | 310 |
| `eq:ek-cusp-time` | 394 | 395 |
| `eq:ek-diffusive-time` | 402 | 403 |
| `eq:ek-killed-evolution` | 148 | 148 |
| `eq:ek-matrices` | 302 | 303 |
| `eq:ek-neck` | 335 | 336 |
| `eq:ek-side-sets` | 342 | 343 |
| `eq:ek-t-selection` | 153 | 153 |
| `eq:geometric-capacity` | 383 | 384 |
| `eq:gibbs` | 114 | 114 |
| `eq:terminals` | 138 | 138 |
| `sh:ass:force` | 287 | 288 |
| `sh:ass:geometry` | 262 | 263 |
| `sh:ass:separation` | 273 | 274 |
| `sh:def:cuts` | 1297 | 1501 |
| `sh:eq:geometric-capacity` | 371 | 372 |
| `thm:ek-cusp` | 392 | 393 |
| `thm:ek-diffusive` | 400 | 401 |

`carrier`, cited for the phase-space carrier in the frozen declarations, is prose rather
than a LaTeX label; its context is lines 106–119 in both snapshots.

## PDF build

Build from a clean copy of this snapshot with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex
```
