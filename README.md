# Harmonic representations and ball rigidity for Clifford Szegő kernels

**Ren Hu** · [Hexagon 2612.11886v1](https://hexagonmath.org/2612.11886v1) · [PDF](https://hexagonmath.org/pdf/2612.11886v1) · December 30, 2026

[Main theorems](lean/domain/SzegoDomain/MainTwo.lean) · [Verification guide and theorem index](docs/verification.md) · [Axiom checks](lean/domain/Check.lean)

This repository formalizes the main results of the paper in Lean 4 with Mathlib. The paper studies a boundary decomposition proposed by [Bernstein and Lanzani](https://doi.org/10.1155/S0161171202011870). The decomposition specifies boundary traces. We ask when multipliers with the specified inverse traces, fixed independently of the data, give harmonic functions in the interior.

## The result

Fix a pole $a$ in a bounded, connected smooth domain $\Omega \subset \mathbb{R}^d$. The surface measure includes every boundary component. Write $F = S_a$ for the left Clifford Szegő kernel, $P_\ell$ for the orthogonal projection onto left Hardy traces, and $\mathcal E_\ell$ for the Hardy extension. The first summand has the form

$$
A\,\mathcal E_\ell P_\ell(F\varphi), \qquad A^+ = F^{-1}\quad\text{almost everywhere on }\partial\Omega.
$$

For $d\geq 3$, a single $A$ makes this summand harmonic for every smooth boundary datum $\varphi$ if and only if $\Omega$ is a ball centred at $a$. The classification also treats harmonicity of the sum, inverse equations with boundary control, and unweighted orthogonality. In the plane the fixed-multiplier representation is equivalent to connectedness of the boundary.

In Lean, open `Szego.Geometry` and start with these declarations in [MainTwo.lean](lean/domain/SzegoDomain/MainTwo.lean).

- `Para.MainTwo.bounded_open` starts from local defining functions and gives the classification for every choice of pole.
- `Para.MainTwo.classification` collects the equivalent conditions and their variants for a smooth-domain realization.
- `Para.MainTwo.plane` treats dimension two.
- `Para.MainTwo.interior_equations` proves local inverse rigidity in dimensions three and four and excludes poles close to the boundary in every dimension at least three.

In dimensions at least five, the classification under interior invertibility and a one-sided monogenic inverse equation alone remains open.

## Reproduce the main verification

Install [elan](https://github.com/leanprover/elan) and Git. Run the following commands from the repository root in a shell with access to the network for dependencies.

```sh
cd lean/domain
lake exe cache get
lake build SzegoDomain
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker --fresh -v SzegoDomain
```

This project uses [Lean 4.36.0](lean/domain/lean-toolchain) and the [locked dependencies](lean/domain/lake-manifest.json), including the `ClassicalAnalysis` library from Michael Brackx's [Clifford Analysis in Lean, v0.6.0](https://doi.org/10.5281/zenodo.25592471). It builds the shared source files from the parent directory with the same toolchain. No separate build of the parent package is required.

The check prints theorem statements and checks the axiom dependencies of all declarations in the 584 project modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The last command replays the imported environment from scratch.

The [verification guide](docs/verification.md) connects the numbered results to Lean declarations, describes differences between the formal and written proofs, and gives the separate Lean 4.28.0 check for the shared library.

## Cite the paper

```bibtex
@misc{Hu2026CliffordSzego,
  author       = {Hu, Ren},
  title        = {Harmonic representations and ball rigidity for {Clifford} {Szeg\H{o}} kernels},
  year         = {2026},
  howpublished = {Hexagon preprint 2612.11886v1},
  url          = {https://hexagonmath.org/2612.11886v1}
}
```

[Hexagon BibTeX export](https://hexagonmath.org/api/bibtex/2612.11886v1) · [Software and paper metadata](CITATION.cff)
