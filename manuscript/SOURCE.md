# Pinned source manuscript

> **License.** The manuscript TeX, figure TeX and figure data are © Benny Avelin and Marçal
> Font i Elias and are licensed under the Creative Commons Attribution 4.0 International License
> (CC BY 4.0). [`LICENSE`](LICENSE)
>
> The Lean code and the figure generator are licensed under the Apache License 2.0.
> [`../LICENSE`](../LICENSE) · [`manuscript/figures/generate_cusp_tube.py`](figures/generate_cusp_tube.py)

*A geometric Eyring–Kramers formula for kinetic Langevin operators with
Lipschitz potentials*, by Benny Avelin and Marçal Font i Elias.

- Snapshot of the authors' manuscript source as of 2026-11-17, file
  `manuscript.tex`, with its figures in `figures/`.

This is a read-only snapshot. The frozen Lean declarations cite labels and line numbers in this
copy, and `formalization/declarations.json` records its SHA-256. A newer version
of the manuscript requires updating the files and hashes below and re-checking
every declaration that cites the manuscript.

## SHA-256

```
33b8b31fe385586db3d50e8622c3c765acf7355ddaa66233fc78ef61417a9fec  manuscript.tex
b6788b17489612de58f298e8583617712b881e0b528b415c84f7a995a26d88a6  figures/cusp-tube-data.tex
51c265bae51b85c5533844ac13f7000541c3c54bd9cb0e2c4fcf305f13a54877  figures/cusp-tube.tex
8a12b4a7c5d0139e5eead03ca97b2983b879b66f442760e9f58b277372fcb634  figures/diffusive-neck.tex
3584dfb2b306a0570b0f7656034295bf009f4c9fbf60c5982a8686265dbe161a  figures/generate_cusp_tube.py
```

Build: `cd manuscript && latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex`
