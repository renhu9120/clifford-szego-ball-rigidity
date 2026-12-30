# Verification guide

The entry point for the paper is [SzegoDomain.lean](../lean/domain/SzegoDomain.lean). The library combines the geometric construction of the Hardy spaces and kernels with the rigidity arguments. The [shared library](../lean/Szego.lean) is a dependency of this construction. Some of its intermediate results take analytic hypotheses as inputs. The final smooth-domain theorems supply those inputs.

## Read the classification

Start with [MainTwo.lean](../lean/domain/SzegoDomain/MainTwo.lean). The name `MainTwo` dates from an earlier draft. The table below follows [Hexagon 2612.11886v1](https://hexagonmath.org/2612.11886v1) ([PDF](https://hexagonmath.org/pdf/2612.11886v1)). The main classification is Theorem 3.1. The interior inverse results are Theorem 7.3 and Proposition 7.4.

Lean uses the ambient dimension $d=n+1$ in the paravector model. The hypothesis `1 < n` means $d\geq 3$. The theorem `Para.MainTwo.bounded_open` takes an open, bounded, connected set with [local regular defining functions](../lean/domain/SzegoDomain/LocalDomainNormals.lean). It supplies a [global realization](../lean/domain/SzegoDomain/LocalDomain.lean) and shows that the outer normal and full surface measure [agree across realizations](../lean/domain/SzegoDomain/LocalDomainInvariant.lean). The pole ranges over the entire domain. Holes are allowed.

The definition `Para.MainTwo.Classification` places the centred-ball condition (i) on the right of each equivalence. The left sides in (ii)–(vi) are:

| Condition | Lean predicate | Meaning |
|---|---|---|
| (ii) | `Para.Local.First` | One fixed multiplier makes the first summand harmonic for every smooth datum. |
| (iii) | `Para.Local.Both` | Two fixed multipliers give a harmonic sum. |
| (iv) | `Para.LocalInverse` | The kernel is invertible on the closure and its inverse is harmonic on a nonempty open subset. |
| (v) | `Para.Local.InteriorInverse` | The inverse is harmonic in the domain, with almost everywhere boundary invertibility and a square-integrable first term for every smooth datum. |
| (vi) | `Para.Local.Unweighted` | Both terms are square integrable and orthogonal in the original real inner product for every smooth datum. |

See [LocalTraceMain.lean](../lean/domain/SzegoDomain/LocalTraceMain.lean) and [LiteralInverse.lean](../lean/domain/SzegoDomain/LiteralInverse.lean) for the full predicates. In (ii) and (iii) the multipliers have the prescribed inverse traces and are quantified before the boundary datum. The classification also gives the separate harmonicity, square-integrable data and left and right monogenic variants.

## Theorem index

Names in this table are relative to `Szego.Geometry`. Each link opens the file that declares the indicated result. A statement in the paper may combine several Lean declarations.

| Paper | Subject | Lean declarations |
|---|---|---|
| Lemma 2.1 | Kernel and projection regularity | [`Para.kernel_regularity`](../lean/domain/SzegoDomain/KernelRegularity.lean), [`Para.regular_remainder`](../lean/domain/SzegoDomain/KernelRegularity.lean), [`Para.smooth_projection`](../lean/domain/SzegoDomain/KernelRegularity.lean) |
| Theorem 3.1 | Classification at a prescribed pole | [`Para.MainTwo.bounded_open`](../lean/domain/SzegoDomain/MainTwo.lean), [`Para.MainTwo.classification`](../lean/domain/SzegoDomain/MainTwo.lean), [`Para.fixed_solution`](../lean/domain/SzegoDomain/MainTheorems.lean) |
| Theorem 3.2 | First-order reproducing identity | [`Variation.first_order_closed`](../lean/domain/SzegoDomain/FirstOrder.lean), [`Variation.product_reproduction`](../lean/domain/SzegoDomain/FirstOrder.lean), [`Variation.first_order_column`](../lean/domain/SzegoDomain/ColumnIdentity.lean) |
| Lemma 3.3 | A single constant column | [`Variation.constant_column`](../lean/domain/SzegoDomain/ColumnIdentity.lean), [`centre_class`](../lean/domain/SzegoDomain/BallBoundary.lean) |
| Theorem 3.4 | Invertibility on the closure | [`Para.local_inverse_iff`](../lean/domain/SzegoDomain/LiteralInverse.lean) |
| Lemma 4.1 | Joint density | [`Para.Joint.dense`](../lean/domain/SzegoDomain/JointDensity.lean) |
| Lemma 4.2 | Separation of the two inputs | [`Para.Affine.split_first`](../lean/domain/SzegoDomain/AffineSplit.lean), [`Para.Affine.split_sum`](../lean/domain/SzegoDomain/AffineSplit.lean) |
| Proposition 4.3 | Multiplier equations and affine forms | [`Para.Affine.multiplier_criterion`](../lean/domain/SzegoDomain/AffineSmooth.lean), [`Para.Affine.left_affine_iff`](../lean/domain/SzegoDomain/AffineLeft.lean), [`Para.Affine.right_affine_iff`](../lean/domain/SzegoDomain/AffineReversion.lean) |
| Proposition 4.4 | Direct use of the interior inverses | [`Para.direct_inverse`](../lean/domain/SzegoDomain/DirectInverse.lean), [`Para.Direct.direct_laplacian_ne`](../lean/domain/SzegoDomain/DirectExpansionProof.lean) |
| Proposition 4.5 | The second term on a centred ball | [`Para.second_term`](../lean/domain/SzegoDomain/SecondTerm.lean) |
| Theorem 5.1 | Unweighted orthogonality | [`Para.unweighted_all`](../lean/domain/SzegoDomain/MainTheorems.lean) |
| Proposition 5.2 | Square integrability of the first term | [`Para.integrability_all`](../lean/domain/SzegoDomain/AllDimensions.lean) |
| Theorem 5.3 | Planar classification and Dirichlet solution | [`Para.MainTwo.plane`](../lean/domain/SzegoDomain/MainTwo.lean), [`Counting.fixed_iff`](../lean/domain/SzegoDomain/PlanarClassification.lean), [`Counting.planar_dirichlet`](../lean/domain/SzegoDomain/PlanarClassification.lean), [`Para.Plane.Products.admissible_unique`](../lean/domain/SzegoDomain/PlaneProductsExact.lean) |
| Lemma 6.1 | Reproduction along an exhaustion | [`KS.singular_reproduction`](../lean/domain/SzegoDomain/SingularReproduction.lean) |
| Theorem 6.2 | Single harmonic column of polynomial growth | [`KS.one_column_real`](../lean/domain/SzegoDomain/AllDimensions.lean) |
| Proposition 6.3 | Boundary flatness and growth | [`Para.flat_growth`](../lean/domain/SzegoDomain/FlatEquivalence.lean), [`Para.OpenHarmonic.positive_log`](../lean/domain/SzegoDomain/PositiveDeterminantLog.lean) |
| Corollary 6.4 | One smooth datum violating both integrability conditions | [`Para.bad_datum`](../lean/domain/SzegoDomain/BadDatum.lean) |
| Proposition 7.1 | Two-point interpolation | [`Para.interpolation`](../lean/domain/SzegoDomain/Interpolation.lean) |
| Example 7.2 | Simultaneously invertible kernels on a nonball | [`Perturb.radial_units`](../lean/domain/SzegoDomain/RadialPerturbation.lean), [`Perturb.example_units`](../lean/domain/SzegoDomain/UnequalAxes.lean) |
| Theorem 7.3 | The two local inverse equations in dimensions three and four | [`Para.low_sides`](../lean/domain/SzegoDomain/LowRight.lean) |
| Proposition 7.4 | The collar exclusion and its leading term | [`Para.collar_exclusion`](../lean/domain/SzegoDomain/PoleQuantifier.lean), [`Pole.lap_asymptotic`](../lean/domain/SzegoDomain/CollarHessianAsymptotic.lean) |
| Corollary 7.5 | Quantifiers on the pole | [`Para.ball_local_inverse`](../lean/domain/SzegoDomain/PoleQuantifier.lean), [`Para.local_pole`](../lean/domain/SzegoDomain/MainTheorems.lean), [`Para.admissible_pole`](../lean/domain/SzegoDomain/MainTheorems.lean), [`Para.unique_pole`](../lean/domain/SzegoDomain/MainTheorems.lean) |
| Lemma A.1 | Local square in a summand | [`Low.Block.local_square`](../lean/domain/SzegoDomain/LowLeft.lean) |
| Appendix B | Covariance on bounded domains and the ball–half-space transformation | [`Para.Covariance.Mobius.covariance`](../lean/domain/SzegoDomain/MobiusLift.lean), [`Para.Covariance.Half.half_covariance`](../lean/domain/SzegoDomain/HalfCovariance.lean) |

## Scope of the proofs

The formalization constructs the [kernel](../lean/domain/SzegoDomain/Kernel.lean) from projection onto a closed trace space. It proves the [nontangential description of the Hardy spaces](../lean/domain/SzegoDomain/SmoothClosure.lean), the [Plemelj formula](../lean/domain/SzegoDomain/CliffordJump.lean), and the [boundary relation between the two kernels](../lean/domain/SzegoDomain/BoundaryUnits.lean). The results for Clifford-valued data use the real coefficient inner product. Intermediate matrix arguments use a positive Clifford representation.

The theorem index records statements. Several formal proofs follow different routes.

- The regularity proof uses tangential differentiation. The proof of [unweighted rigidity](../lean/domain/SzegoDomain/UnweightedRigidity.lean) uses moment identities.
- The planar zero count uses the family $S_a-\lambda L_a$, $|\lambda|=1$, and a regularized logarithmic flux calculation.
- Lemma 6.1 in the paper takes a limit over all sufficiently close interior parallel surfaces. The formal theorem takes a sequence of smooth defining-function levels tending to zero under the [exhaustion hypotheses](../lean/domain/SzegoDomain/InnerSurfaces.lean). This is the version used for Theorem 6.2.
- Appendix B uses Fourier approximation in the half-space argument. The formal argument uses Green's formula with expanding cutoffs.

The hypothesis of boundary control matters. For $d\geq 5$ and a prescribed pole, the paper leaves open whether invertibility throughout the interior and a one-sided monogenic inverse there force a centred ball. See the [necessary restrictions](../lean/domain/SzegoDomain/OpenConsequences.lean) on a possible counterexample.

## Build and check

The [main instructions](../README.md#reproduce-the-main-verification) start in the repository root and then switch to `lean/domain`. That package uses Lean 4.36.0. Its [Lake configuration](../lean/domain/lakefile.lean) compiles both libraries from source, using the shared files one directory up and the `ClassicalAnalysis` modules of [Michael Brackx's library](https://github.com/brackxm/clifford-analysis-lean/tree/v0.6.0). Keep both source directories together.

[Check.lean](../lean/domain/Check.lean) prints the main theorem signatures. It inspects declarations by their module of origin, including generated declarations. It rejects any project axiom declaration and any axiom dependency outside `propext`, `Classical.choice` and `Quot.sound`. The two generated constructor tag implementations for [Side](../lean/domain/SzegoDomain/InverseSides.lean) and [Lift](../lean/domain/SzegoDomain/ConformalLift.lean) have Lean's unsafe flag. The check recognizes those two names and applies the same axiom traversal to them. The final `leanchecker --fresh` invocation replays the root module and its imports in an empty kernel environment.

To check the shared library separately, run from the repository root in a new shell.

```sh
cd lean
lake exe cache get
lake build Szego
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker -v Szego
```

This additional check uses [Lean 4.28.0](../lean/lean-toolchain) and [Mathlib v4.28.0](../lean/lake-manifest.json). The [shared checker](../lean/Check.lean) visits the transitive axiom dependencies of all declarations in that library. With this toolchain, `leanchecker -v Szego` replays each shared module against its imports.

## Local verification

The local run used Linux under WSL with installed Lean toolchains and precompiled external dependencies. The project sources were compiled directly with Lean in new build directories. Lake read the release configurations with local package paths for the two `Check.lean` runs. The public source files were compared directly with the source files used in these builds. A network installation on a new machine remains untested.

| Toolchain | Imported project modules | Checked declarations | Project build time |
|---|---:|---:|---:|
| Lean 4.36.0, full library | 584 | 9,556 | 19 min 17 s |
| Lean 4.28.0, shared library | 27 | 448 | 54 s |

The full library includes the shared modules. Counts include generated declarations. For each toolchain the axiom union was exactly `propext`, `Classical.choice` and `Quot.sound`. Both checker files passed with `-DwarningAsError=true`. The library builds themselves emitted deprecation and linter warnings, including unused alternatives for tactics across the two toolchains.

Under Lean 4.36.0, `leanchecker --fresh -v SzegoDomain` replayed the full root module and its imports in an empty kernel environment. It exited successfully in 11 min 25 s. Under Lean 4.28.0, `leanchecker -v Szego` passed module-by-module replay in 26 s.
