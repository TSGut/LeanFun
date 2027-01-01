<p align="center">
  <a href="https://timon.gutleb.com/LeanFun/">
    <img src="assets/leanfun-revolver-readme.png" alt="Click for the LeanFun RevOLVER" width="300">
  </a>
</p>

<p align="center">
  <a href="https://github.com/TSGut/LeanFun/actions/workflows/ci.yml">
    <img src="https://github.com/TSGut/LeanFun/actions/workflows/ci.yml/badge.svg?branch=main" alt="LeanFun and RevOLVER CI">
  </a>
  <a href="LICENSE">
    <img src="https://img.shields.io/badge/License-MIT-blue.svg" alt="License: MIT">
  </a>
  <a href="https://doi.org/10.5281/zenodo.23590194">
    <img src="https://zenodo.org/badge/DOI/10.5281/zenodo.23590194.svg" alt="DOI">
  </a>
</p>

LeanFun is a [Lean 4](https://lean-lang.org/) library for orthogonal polynomials,
special functions and spectral approximation, built on
[Mathlib](https://github.com/leanprover-community/mathlib4). It formalises the
mathematics behind numerical methods used in [Chebfun](https://www.chebfun.org/)
and [ApproxFun](https://github.com/JuliaApproximation/ApproxFun.jl).

The [LeanFun RevOLVER](https://timon.gutleb.com/LeanFun/) is a living, browsable
mathematical textbook accompanying the library. Every result links directly to
its formal statement and machine-checked proof.

## Selected formalised results

- **Orthogonal polynomials.** Classical Jacobi, Gegenbauer, Legendre and Chebyshev
  theory, plus general orthogonality, recurrence and root-interlacing results.
- **Spectral approximation.** Coefficient decay, convergence and error bounds,
  interpolation, Gaussian quadrature, banded operators and Clenshaw evaluation.
- **Measure modification and multivariate families.** Gram/Cholesky conversion,
  sparse Proriol triangle conversions, Zernike disk bases and semiclassical Jacobi operators.
- **Spectral methods.** Convergence of ultraspherical discretisations, Volterra
  integral equations, power-law operators and spectral solvers on annuli.

See the [LeanFun RevOLVER](https://timon.gutleb.com/LeanFun/) for precise statements, hypotheses and the [interactive dependency graph](https://timon.gutleb.com/LeanFun/dep_graph_document.html).

## Language models and human review

LLM agents write most LeanFun proofs. Lean's kernel checks them, and CI rejects
`sorry` and non-standard axioms.

Human reviewers check that formal definitions and theorem statements faithfully
express the intended mathematics. Each review is tied to a fingerprint of the Lean
statement and to its description in the book. A change to either automatically
invalidates the review. LLM audits never count as human review.

The RevOLVER shows review status in the book and its dependency graph.

- 🙂 **Human-reviewed.** A person has checked that the Lean statement says what the mathematics claims.
- 🫥 **Human review stale.** The Lean statement or book text has changed since review and needs a fresh check.
- 🤖 **LLM only.** Lean has checked the proof. The statement awaits human review.

Results imported from Mathlib carry no marker. The counts below update with
every RevOLVER build.

<p align="center">
  <a href="https://timon.gutleb.com/LeanFun/">
    <img src="https://timon.gutleb.com/LeanFun/review-status.svg" alt="Human-reviewed, stale and LLM-only statements in the LeanFun RevOLVER" width="640">
  </a>
</p>

## Building and checking

You need Git and [elan](https://github.com/leanprover/elan), which installs the
pinned Lean toolchain automatically.

```sh
git clone https://github.com/TSGut/LeanFun.git
cd LeanFun
lake exe cache get   # download prebuilt Mathlib
lake build           # check every proof
```

To build the RevOLVER locally, you also need Python 3.12, Graphviz (with
development headers) and a TeX installation.

```sh
pip install -r requirements-blueprint.txt
leanblueprint web    # HTML book in blueprint/web
leanblueprint pdf    # PDF in blueprint/print
python3 -m http.server -d blueprint/web   # then open http://localhost:8000
```

Use the HTTP server to view the dependency graph. Opening the HTML files
directly leaves it blank.

## Contributing

Contributions and discussion of the mathematics, definitions and API design
are welcome. See [CONTRIBUTING.md](CONTRIBUTING.md) for guidelines.
