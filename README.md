# Gray 4-Cycle Q₂ Lean

[![Lean CI](https://github.com/BenFrohman/gray-4cycle-q2-lean/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/gray-4cycle-q2-lean/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/gray-4cycle-q2-lean/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/gray-4cycle-q2-lean/actions/workflows/truth-gate.yml)
[![Citation check](https://github.com/BenFrohman/gray-4cycle-q2-lean/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/gray-4cycle-q2-lean/actions/workflows/citation-check.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25818279.svg)](https://doi.org/10.5281/zenodo.25818279)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39.svg)](https://orcid.org/0009-0006-7068-3718)

Pure Lean 4 core formalization of the closed walk `0 → 1 → 3 → 2 → 0`: the cyclic 2-bit Gray code, the boundary of the square (Q_2), and the alternating Cayley walk of the Klein four-group (V_4).

The development has no Mathlib dependency. It proves five theorems:

1. **Hypercube.** (d(0,3)=2), so (0) and (3) are not adjacent. The walk (0 → 1 → 3 → 2 → 0) is a 4-cycle of (Q_2), and every 4-cycle of (Q_2) is one of its eight dihedral images. Every 2-face of every (Q_n) is graph-isomorphic to (Q_2), and the isomorphism carries the Gray cycle to the boundary of the face.
2. **Klein four-group.** Alternating the generators ((0,1)) and ((1,0)) from ((0,0)) traces (0 → 1 → 3 → 2 → 0). The permutation ((0\ 1\ 3\ 2)) is a bijection of exact order 4.
3. **Parity.** Bit parity makes (Q_2) the complete bipartite graph (K_{2,2}). Every 4-cycle strictly alternates parity.
4. **Discrete curl.** The signed circulation of every discrete gradient around the Gray cycle is zero, and the same holds on every 2-face of (Q_n). An antisymmetric 1-cochain on (Q_2) is a discrete gradient on the edges if and only if its circulation vanishes.
5. **Tanner graphs.** The Tanner graph of a binary parity-check matrix has no 4-cycle if and only if no two distinct rows share two or more ones, equivalently if and only if every pair of distinct rows has overlap cardinality at most one. The graph is bipartite, so every cycle has even length, and the (C_4)-free condition is equivalent to every simple cycle having length at least 6.

## Layout

| Path | Role |
|---|---|
| `Gray4Cycle/Hypercube.lean` | (Q_2), dihedral uniqueness, 2-faces of (Q_n) |
| `Gray4Cycle/KleinV4.lean` | (V_4) Cayley trace and the order-4 permutation |
| `Gray4Cycle/Parity.lean` | Bipartition and parity alternation |
| `Gray4Cycle/DiscreteCurl.lean` | Circulation and the converse on (Q_2) |
| `Gray4Cycle/TannerLDPC.lean` | (C_4)-free criterion and girth |
| `Semantics.lean` | `formal_claim`, independent `paper_claim`, `intended_correspondence` |
| `VerifyAxioms.lean` | `#print axioms` audit |
| `TRUTH_GATE.md` | Truth Gate rules |
| `truth-gate.lock.json` | Locked hashes and paper SHA-256 |
| `scripts/verify-lock.sh` | Truth Gate checker |
| `paper/main.tex`, `paper/main.pdf` | Open-research manuscript |

## Build

Toolchain: `leanprover/lean4:v4.30.0`. No packages are downloaded.

```bash
lake build
lake env lean VerifyAxioms.lean
bash scripts/verify-lock.sh
```

## Paper

- Version: v1.0.1
- Date: 2026-12-30
- Zenodo DOI: [10.5281/zenodo.25818279](https://doi.org/10.5281/zenodo.25818279)
- Concept DOI: [10.5281/zenodo.25728359](https://doi.org/10.5281/zenodo.25728359)

## Citation

Cite this repository using [`CITATION.cff`](CITATION.cff).

```bibtex
@software{Frohman2026Gray4Cycle,
  author  = {Frohman, Benjamin Stanley},
  title   = {The Gray 4-Cycle 0 → 1 → 3 → 2 → 0: Hypercube Faces, the Klein Four-Group, Parity, Discrete Curl, and the Tanner C4-Free Criterion},
  year    = {2026},
  version = {1.0.1},
  doi     = {10.5281/zenodo.25818279},
  url     = {https://doi.org/10.5281/zenodo.25818279},
  license = {Apache-2.0}
}
```

Zenodo DOI: [10.5281/zenodo.25818279](https://doi.org/10.5281/zenodo.25818279). Concept DOI: [10.5281/zenodo.25728359](https://doi.org/10.5281/zenodo.25728359).

## License

Code (Lean 4 sources and scripts): Apache License 2.0 — see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

Paper and deposit metadata (`paper/`): Creative Commons Attribution 4.0 International (CC BY 4.0) — see [`paper/LICENSE-CC-BY-4.0.txt`](paper/LICENSE-CC-BY-4.0.txt).

Contributor (Other): Mr. Pumpkin Head.

Sole author: Benjamin Stanley Frohman, ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718).
