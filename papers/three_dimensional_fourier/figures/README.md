# Figures

Each script writes one PDF in this directory and prints the numbers quoted in the paper.
They need Python 3, NumPy and Matplotlib, and are run from any directory, for example
`python3 figures/harmonic.py`. The output PDFs carry no time stamp, so reruns give the
same bytes. `build.py` copies the PDFs into the LaTeX build and records their hashes and
those of the scripts in `BUILD_MANIFEST.json`.

| Figure | Script | What is computed |
|---|---|---|
| 4, `kinetic.pdf` | `kinetic.py` | Dispersion, normal velocity and face reflectivity from the closed formulas of Section 5; prints `C_f = 0.0633980800616` (midpoint rule on N^3 points, N = 16 to 128) and the range [10/9, 2] of w/v^2. |
| 5, `harmonic.pdf` | `harmonic.py` | Exact stationary conductance of the harmonic crystal (eps = 0) with the Langevin faces, from the transmission integral of each transverse mode, for n = M = 3, ..., 20; checked against the stationary covariance of the full lattice for small n, M. About 15 s. |
| 6, `contact.pdf` | `contact.py` | The synthetic finite-dimensional examples of `../check_contact.py` (not the lattice): excess resistance from the even and odd constructions, and the two estimators of Xi. |

Figures 1 to 3 are TikZ drawings in the LaTeX source.
