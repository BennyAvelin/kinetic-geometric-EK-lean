# Manuscript source and frozen-declaration provenance

> **License.** The manuscript TeX, figure TeX and figure data are © Benny Avelin and Marçal
> Font and are licensed under the Creative Commons Attribution 4.0 International License
> (CC BY 4.0). [`LICENSE`](LICENSE)
>
> The Lean code and the figure generator are licensed under the Apache License 2.0.
> [`../LICENSE`](../LICENSE) · [`manuscript/figures/generate_cusp_tube.py`](figures/generate_cusp_tube.py)

*A geometric Eyring–Kramers formula for kinetic Langevin operators with
Lipschitz potentials*, by Benny Avelin and Marçal Font.

- Reader-facing manuscript snapshot and PDF: 2026-12-10, based on source repository commit
  `86d4995869f6c9e4600201dc414432f91ecf441c` dated 2026-11-24.
- The reader-facing `manuscript.tex` and `figures/` come from that commit. The
  author name in the title block (`\author`) and in the PDF metadata (`pdfauthor`) reads
  “Marçal Font” (owner decision 2026-12-10); no other line differs. The SHA-256 of the
  unmodified `86d4995` `manuscript.tex` is
  `8e7314a6dfce67ebd49f6a9baeed0c3b883bdda2017a3eacfb910bc17942dcd5`; the SHA-256 of this
  copy is listed below. `manuscript.pdf` was compiled from this exact TeX and these exact
  figures with `latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex`;
  the final log has no undefined references or citations.
- The frozen declarations were audited against the 2026-11-17 manuscript snapshot
  `93bf053467fd6ab8fd267d087c733d7a8b24f284` (TeX SHA-256
  `33b8b31fe385586db3d50e8622c3c765acf7355ddaa66233fc78ef61417a9fec`).
  The statements they cite are unchanged in the shipped manuscript. The two main theorem
  blocks, `thm:ek-cusp` and `thm:ek-diffusive`, are byte-identical across the two snapshots.
- The [declaration manifest](../formalization/declarations.json) records the source hash
  and line numbers of the shipped [TeX](manuscript.tex). The line numbers in the frozen
  Lean docstrings refer to the audit snapshot. The table below translates those citations.

## SHA-256

```
ceb9334c40eabe5fbbdf5d33ba8558e67f53b7c4dc277cf9a0765c7329e6cc77  manuscript.tex
b6788b17489612de58f298e8583617712b881e0b528b415c84f7a995a26d88a6  figures/cusp-tube-data.tex
51c265bae51b85c5533844ac13f7000541c3c54bd9cb0e2c4fcf305f13a54877  figures/cusp-tube.tex
8a12b4a7c5d0139e5eead03ca97b2983b879b66f442760e9f58b277372fcb634  figures/diffusive-neck.tex
3584dfb2b306a0570b0f7656034295bf009f4c9fbf60c5982a8686265dbe161a  figures/generate_cusp_tube.py
466435c38f01e6d377dfd25b1caf5c8d057af75bfabdc8d7309bda3b73121e4a  manuscript.pdf
```

## Labels cited by frozen Lean docstrings

| LaTeX label | Audit line (2026-11-17) | Shipped line (2026-12-10) |
|---|---:|---:|
| `ass:ek-defect` | 357 | 358 |
| `ass:ek-global` | 349 | 350 |
| `ass:ek-profiles` | 316 | 317 |
| `ca:eq:kinetic-cauchy-weak` | 3155 | 3163 |
| `ca:lem:pde-kinetic-evolution` | 3179 | 3187 |
| `cor:ek-morse` | 2794 | 2797 |
| `cor:ek-power` | 2490 | 2493 |
| `cor:ek-power-saddle` | 2833 | 2836 |
| `cor:ek-quadratic` | 2472 | 2475 |
| `cp:cor:kinetic-quartic` | 2873 | 2878 |
| `def:ek-geometry` | 1799 | 2003 |
| `eq:adjoint` | 126 | 126 |
| `eq:communication-height` | 130 | 130 |
| `eq:confinement` | 107 | 107 |
| `eq:ek-capacity-profile` | 1821 | 2025 |
| `eq:ek-chart` | 309 | 310 |
| `eq:ek-cusp-time` | 394 | 395 |
| `eq:ek-cut` | 1806 | 2010 |
| `eq:ek-diffusive-time` | 402 | 403 |
| `eq:ek-distance` | 1803 | 2007 |
| `eq:ek-global-corner-capacity` | 2900 | 2905 |
| `eq:ek-global-corner-potential` | 2893 | 2898 |
| `eq:ek-global-corner-time` | 2905 | 2910 |
| `eq:ek-killed-evolution` | 148 | 148 |
| `eq:ek-matrices` | 302 | 303 |
| `eq:ek-morse-time` | 2796 | 2799 |
| `eq:ek-neck` | 335 | 336 |
| `eq:ek-power` | 2501 | 2504 |
| `eq:ek-quadratic` | 2474 | 2477 |
| `eq:ek-quadratic-capacity` | 2703 | 2706 |
| `eq:ek-quadratic-determinant` | 2692 | 2695 |
| `eq:ek-quadratic-expansion` | 2670 | 2673 |
| `eq:ek-quadratic-minimum` | 2708 | 2711 |
| `eq:ek-quadratic-profiles` | 2683 | 2686 |
| `eq:ek-quadratic-rate` | 2676 | 2679 |
| `eq:ek-quadratic-remainder` | 2696 | 2699 |
| `eq:ek-quadratic-time` | 2712 | 2715 |
| `eq:ek-quartic-capacity` | 2875 | 2880 |
| `eq:ek-quartic-time` | 2880 | 2885 |
| `eq:ek-side-sets` | 342 | 343 |
| `eq:ek-t-selection` | 153 | 153 |
| `eq:geometric-capacity` | 383 | 384 |
| `eq:gibbs` | 114 | 114 |
| `eq:quadratic-minima` | 924 | 1129 |
| `eq:terminals` | 138 | 138 |
| `lem:ek-defect-powers` | 2596 | 2599 |
| `lem:ek-morse-global` | 2750 | 2753 |
| `prop:ek-global-corner-example` | 2898 | 2903 |
| `prop:ek-quadratic` | 2690 | 2693 |
| `sec:ek-examples` | 2587 | 2590 |
| `sh:ass:force` | 287 | 288 |
| `sh:ass:geometry` | 262 | 263 |
| `sh:ass:separation` | 273 | 274 |
| `sh:ass:sharp` | 1328 | 1532 |
| `sh:cor:cusp-time` | 2527 | 2530 |
| `sh:def:cuts` | 1297 | 1501 |
| `sh:eq:flat-capacity` | 2835 | 2838 |
| `sh:eq:geometric-capacity` | 371 | 372 |
| `sh:eq:quadratic-drift` | 2480 | 2483 |
| `sh:subsec:examples` | 2521 | 2524 |
| `sh:subsec:flat-power` | 2810 | 2813 |
| `subsec:ek-quadratic` | 2665 | 2668 |
| `thm:ek-cusp` | 392 | 393 |
| `thm:ek-diffusive` | 400 | 401 |
| `thm:ek-geometric-capacity` | 1811 | 2015 |
| `thm:ek-separable` | 2461 | 2464 |

Some docstrings give a line within the cited passage. These are the line numbers they use.

| Cited passage | Audit line (2026-11-17) | Shipped line (2026-12-10) |
|---|---:|---:|
| `eq:communication-height` | 134 | 134 |
| `eq:ek-cusp-time` | 395 | 396 |
| `remark after lem:ek-defect-powers` | 2642 | 2645 |
| `sec:ek-examples` | 2649 | 2652 |
| `sh:subsec:examples` | 2584 | 2587 |
| `subsec:ek-quadratic` | 2676 | 2679 |

The phase-space carrier, cited as `carrier` in the frozen declarations, is at lines
106–119 in both snapshots.

## PDF build

Build from a clean copy of this snapshot with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex
```
