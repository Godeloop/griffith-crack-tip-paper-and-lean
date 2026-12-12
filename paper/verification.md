# Verification record

*Global minimality of the mode-I crack tip for the planar Griffith energy*  
12 December 2026 · [Manuscript](griffith-mode-I.pdf) · [LaTeX source](griffith-mode-I.tex)

**Status.** The mathematical draft gives an argument for the full comparison. Two separate AI-assisted internal reviews found no counterexample or unresolved inference in the stated class. The machine-checked result is conditional. No external peer review or independent determination of priority is claimed. The manuscript is unsigned.

## Mathematical review

The detailed reports refer to the original [working note](../griffith.tex). Both reviewers subsequently checked their corresponding sections in the English manuscript. The final text clarifies exceptional lines in Sobolev slicing, the scalar separation condition, projection measurability and the comparison domain for finite kinks.

| English text | Independent check | Result |
|---|---|---|
| §1, Theorems 1.1 and 1.2 | Compare the field, energy and competitors with [Labourie, Lemenant and Nahon, Definitions 2–4 and (1.8)](https://arxiv.org/pdf/2611.09562v1#page=3). | The classification in their Theorem 5 is never used to deduce sufficiency. A half-line has connected complement. The replacement need not contain the old crack. |
| §2, Lemma 2.1 | [Scalar review](../review-scalar.md) checks [Bonnet and David, p. 3](https://www.numdam.org/item/AST_2001__274__R1_0.pdf#page=10), gluing and integration by parts before removing the cutoff. | Two half-planes give the factor $4/\pi$. Removing old crack length has the opposite sign to adding it. |
| §§3–4 | [Elastic review](../review-elastic.md) computes the stress integral directly in a rotated frame, separately from the Airy argument. It checks the Jacobian with signed radial frequency. | The same $J\sqrt{\cos\alpha}$ occurs in the jump constraint and the mixed term. The omitted Fourier squares are exactly the equilibrium residual. |
| §5 | Check shortened slits, overlapping projections, the exceptional vertical direction and a detached point. | The area formula applies to the specified vertical projection after the unrectifiable part has zero length. A point added off the slit disproves literal set uniqueness without reduction. |
| Appendix A | Check the tail seminorm of the translated profile and compress disjoint measurable sets using a generalized inverse. | The translation need not belong to $L^2$. Cutoff approximations attain the bound in the limit for both signs of the endpoint translation. |

## A check on admissible physical competitors

[check_circle.py](check_circle.py) adds the circle $\partial B_a(0)$ to the slit. It changes the displacement by $bSx$ inside that circle only, for a constant symmetric matrix $S$. This gives a genuine displacement and crack with the prescribed exterior. The circle may overlap the slit only at a single point. The bulk increment has the form $b^2 A+bL$ and the surface increment is $2\pi a$.

The first calculation uses the constant strain in the disk and the work of the original traction on the circle. The traction is computed by differentiating the displacement in polar coordinates. The second uses the longitudinal integral

$$
F_\alpha(t)=2(q^\top S q)\sqrt{(a^2-t^2)_+}
$$

at unit amplitude. The code integrates the Gagliardo kernel inside the support with the exterior tails included, computes the mixed term from the singular half-line kernel, and calculates the residual from the radial symmetry of the Fourier transform of a disk. It checks the quadratic and linear coefficients separately. For this family the whole crack projects to $(-\infty,a]$ in every direction considered, so the signed projection bound and the weaker tangent bound can both be tested.

The choices comprise four Lamé pairs, three radii, four strain matrices and three amplitudes, including the optimum $-L/(2A)$ in each case. All 144 tests passed at both quadrature orders. The largest discrepancies at order 96 in the recorded run were $5.65\times10^{-16}$ for $|A-\mathcal D-Q_{\rm retained}|/A$ and $7.16\times10^{-15}$ for $|L-L_{\rm slices}|/(1+|L|)$. These tests can expose sign and normalization errors. They cannot establish a universal estimate.

## Reproduction and proof boundary

From the directory containing this record, run the commands below with Python 3, NumPy, SymPy and mpmath available. The [recorded results](checks.txt) used NumPy 2.0.2, SymPy 1.14.0 and mpmath 1.3.0. The second script checks 21 exact identities, singular quadrature, endpoint shifts, disjoint sets on finite grids and several projected crack geometries. Its equation numbers refer to the working note.

~~~sh
python3 -Werror -B check_circle.py
python3 -Werror -B ../verify_griffith.py
latexmk -pdf -halt-on-error griffith-mode-I.tex
~~~

### Updated Lean results, 12 December 2026

See the [Lean README](../lean/README.md) for exact theorem names and reproduction commands. The [first reduction](../lean/Griffith/Planar.lean#L323) required three mathematical inputs. The current project proves reference admissibility, derives the scalar estimate and constructs the analytic data for arbitrary competitors. The [comparison theorem](../lean/Griffith/Classical.lean#L46) now uses seven explicit principles described in the [input register](../lean/ClassicalInputs.md). The [exterior-agreement version](../lean/Griffith/ResidualLength.lean#L11) applies even when the boundary has positive area.

The [comparison and equality theorem](../lean/Griffith/Rigidity.lean#L99) adds interior analyticity of weak Lamé solutions. The proof uses fixed-crack variations to derive weak equilibrium, followed by analytic continuation and recovery of the original slit. It proves both directions of the equality assertion. The manuscript uses a Fourier argument for the equilibrium step. The alternative scalar rearrangement proof, the closed kink formula and the separate interpretations of the quantitative residual are outside the scope of this verification.

The [axiom report](../lean/audit.txt), [proof-dependency report](../lean/dependencies.txt) and [kernel replay](../lean/replay.txt) concern the conditional theorems. The [external hypotheses](../lean/ClassicalInputs.md) need mathematical review in their precise formal versions. No external referee or independent formal verifier is implied.
