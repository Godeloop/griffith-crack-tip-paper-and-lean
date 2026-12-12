# The Planar Griffith Mode-I Crack Tip — Paper and Lean Formalization

This repository contains a [research manuscript](paper/griffith-mode-I.pdf) and a [Lean 4 formalization](lean/README.md) of global energy comparison and rigidity for the critical opening field on a slit plane in isotropic linear elasticity. The competitor can change both the displacement and the crack, including removing portions of the original slit.

**Proof status.** The Lean results are conditional. Seven explicit mathematical inputs suffice for the energy inequality. Rigidity also uses interior analyticity of weak Lamé solutions. The [input register](lean/ClassicalInputs.md) explains the exact hypotheses in Chinese. The [formalization guide](lean/README.md) describes the proof in English and lists differences from the manuscript.

## Main results

| Result | Lean declaration |
| --- | --- |
| Global minimality under compact changes | [conjecture_from_classical](lean/Griffith/Classical.lean#L46) |
| Comparison on bounded open sets with agreement on the complement | [open_from_classical](lean/Griffith/ResidualLength.lean#L11) |
| Energy inequality and characterization of equality | [comparison_and_rigidity](lean/Griffith/Rigidity.lean#L99) |

## Reproduce the checks

With Lean's toolchain manager installed, run these commands from the repository root. The project pins Lean 4.36.0 and a Mathlib revision.

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true DependencyAudit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

The recorded reports cover [axioms](lean/audit.txt), [proof dependencies](lean/dependencies.txt) and [kernel replay](lean/replay.txt). These checks verify the implications under the stated hypotheses. The external inputs and their correspondence to classical theorems remain open to review.

The [verification record](paper/verification.md) links the mathematical reviews, numerical tests and reproduction instructions. The [English LaTeX source](paper/griffith-mode-I.tex) accompanies the PDF. The [earlier working note](griffith.tex) is retained for the equation references in the review files.
