# The planar Griffith crack tip in Lean

This project proves a **conditional global comparison and equality theorem** for the positive mode-I field. The argument starts from the explicit displacement and an arbitrary admissible competitor. It now derives the scalar estimate, admissibility of the reference field and the competitor reduction used by the original [conditional theorem](Griffith/Planar.lean#L323).

The [input register](ClassicalInputs.md) gives the precise external statements, their normalizations and the mathematical reasons for using them. They are hypotheses in theorem types. Accepting the underlying classical theory still requires checking its translation to these statements.

## Endpoints

| Declaration in Griffith.Planar | Result | Additional mathematical inputs |
|---|---|---|
| [conjecture_from_classical](Griffith/Classical.lean#L46) | [Conjecture](Griffith/Planar.lean#L102) for changes in a compact subset of a bounded open set | 1–7 |
| [ball_from_classical](Griffith/Equality.lean#L14) | Agreement on the complement of an arbitrary open ball | 1–7 |
| [open_from_classical](Griffith/ResidualLength.lean#L11) | [OpenConjecture](Griffith/OpenComparison.lean#L28) for exterior agreement on any bounded open set | 1–7 |
| [equality_from_classical](Griffith/Equality.lean#L37) | Closed null vertical projection and vanishing Fourier traction components at equality | 1–7 |
| [rigidity_from_classical](Griffith/Rigidity.lean#L78) | [Rigidity](Griffith/Planar.lean#L105) for compact changes | 1–8 |
| [comparison_and_rigidity](Griffith/Rigidity.lean#L99) | The inequality and both implications in the equality statement for all bounded open sets under exterior agreement | 1–8 |
| [reduced_eq_slit](Griffith/ResidualLength.lean#L98) | Exact set equality for a reduced crack containing the slit with zero extra length | Elementary consequence of the given set and length conditions |

Inputs 1–7 are the scalar Bonnet–David theorem, a half-plane trace principle, a Green identity, Poisson extension facts, the local Sobolev slicing theorem, the Besicovitch–Federer projection theorem and the rectifiable area formula. The two geometric inputs share one argument. Input 8 is interior real analyticity of weak solutions of the homogeneous constant-coefficient Lamé system. It is used only for the displacement rigidity conclusion.

The target uses $\mu>0$ and $\lambda+\mu>0$ and the bulk density
$W(S)=2\mu(S_{11}^2+2S_{12}^2+S_{22}^2)+\lambda(\mathrm{tr}\,S)^2$.
The surface coefficient is one. The [definitions](Griffith/Planar.lean#L21) use the Euclidean plane, weak gradient tests on the complement of a closed crack, locally finite energy, and one-dimensional Hausdorff measure. There is no containment, connectivity, contact or reduction hypothesis on the competitor. In the exterior-agreement version, the crack sets agree everywhere on the complement, including the boundary. Displacements agree almost everywhere there. At equality the displacement agrees almost everywhere in the entire plane, the whole original slit is present, and any extra closed-crack points contribute zero length.

## Proof map

* [ScalarField](Griffith/ScalarField.lean) treats the upper square-root branch and the singularity. [ScalarBridge](Griffith/ScalarBridge.lean) constructs the test pair, calculates the boundary work and proves convergence of the cutoff gradients. [ScalarLimit](Griffith/ScalarLimit.lean) passes to the one-dimensional estimate.
* [Reference admissibility](Griffith/ReductionProof.lean#L31), [stress representation](Griffith/Classical.lean#L22) and [mixed work](Griffith/Classical.lean#L29) require no external analytic inputs. The Airy calculation uses the angular integral, two weak derivatives, linear pullback and averaging. The mixed work is integrable before any exchange of integrals.
* [FourierBridge](Griffith/FourierBridge.lean#L952) derives the frequency and trace estimates without an additional premise. [FourierNotes](FourierNotes.md) records the transforms, the signed radial coordinate, the Gagliardo identity and the projection argument.
* [SlicingBridge](Griffith/SlicingBridge.lean#L482) computes the actual longitudinal jump. [GeometryBridge](Griffith/GeometryBridge.lean#L232) constructs the crack decomposition and estimates projected length. [Planar](Griffith/Planar.lean#L275) combines the estimates. [OpenComparison](Griffith/OpenComparison.lean#L72) uses three longitudinal directions and derivative locality to cover boundaries of positive area.
* At equality [VerticalProjection](Griffith/VerticalProjection.lean#L114) handles the exceptional vertical direction. [LocalMinimum](Griffith/LocalMinimum.lean#L192) and [FirstVariation](Griffith/FirstVariation.lean#L75) give weak elastic equilibrium in crack-free regions. Analytic continuation on [countably many strips](Griffith/StripCover.lean#L58) fixes the displacement. [SlitRecovery](Griffith/SlitRecovery.lean#L100) uses vertical traces and closedness to recover the slit.

## Reproduce the checks

Use Lean 4.36.0 and the Mathlib revision in [lakefile.toml](lakefile.toml). From this directory, on a fresh checkout with the toolchain installed, run the following commands. The cache command fetches prebuilt Mathlib dependencies.

~~~sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true DependencyAudit.lean
lake env lean -DwarningAsError=true --run Replay.lean
~~~

[Audit.lean](Audit.lean) prints the axioms for 285 named results. Every [recorded entry](audit.txt) lists only propext, Classical.choice and Quot.sound. [DependencyAudit.lean](DependencyAudit.lean) walks the values of imported proof terms, including project-private auxiliaries, and fails if a selected proof no longer reaches a listed lemma. Its [report](dependencies.txt) distinguishes the comparison path from the equality path. [Replay.lean](Replay.lean) loads the project modules with their private bodies, constructs a base environment from the external imports alone and sends all project declarations to the Lean kernel again. The [replay report](replay.txt) covers 1,102 distinct declarations in 37 proof modules and their umbrella import. This count includes definitions, generated declarations and private auxiliaries. Ten repeated occurrences of generated equation lemmas have identical contents and are counted once per distinct name. The script checks the module count for this snapshot. All checks use the same Lean kernel. They do not prove the hypotheses or independently certify the translation of the manuscript.

## Scope relative to the manuscript

The [manuscript](../paper/griffith-mode-I.pdf) and the code use the same positive reference field. The code checks the comparison and equality conclusions in Theorem 1.1 under the explicit hypotheses above. For rigidity the code derives weak equilibrium from displacement variations. The text derives it from a Fourier residual. The latter distributional argument has not been reproduced line by line.

The quantitative estimate in the code uses a difference of quadratic energies for the residual and a common measurable angle satisfying the projection area identities. The paper's Cartesian residual integral and a pointwise identification of the actual approximate tangent are separate interpretations. The closed kink formula, changes of normalization, sign and rigid motions, and the independent rearrangement proof in Appendix A are outside the claims of this audit. The [verification record](../paper/verification.md) separates mathematical review and numerical checks from formal verification.
