import Lean
import Griffith

/-!
Traverse the actual proof terms in the imported project modules.
Fail if a listed step is no longer reached. This audit is separate from
the proof and from the check for axioms in Audit.lean.
-/
open Lean
open Griffith Griffith.Planar Griffith.ScalarBridge

private def checkPath (root : Name) (required : List Name) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut todo := [root]
  let mut seen : NameSet := {}
  for _ in [:100000] do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing declaration {n}"
    let some e := ci.value? (allowOpaque := true) | continue
    for dep in e.getUsedConstants do
      let some idx := env.getModuleIdxFor? dep | continue
      let some mod := env.header.moduleNames[idx.toNat]? | continue
      if (`Griffith).isPrefixOf mod then todo := dep :: todo
  unless todo.isEmpty do throwError "unfinished traversal for {root}"
  logInfo m!"{root} visits {seen.toList.length} project declarations including auxiliaries."
  for dep in required do
    unless seen.contains dep do throwError "{root} does not reach {dep}"
    logInfo m!"  reached {dep}"

run_cmd do
  checkPath ``conjecture_from_classical
    [``scalar_of_half_plane, ``sqrt_potential, ``scalarTip_local_energy,
     ``green_of_identity, ``poisson_cutoffs, ``cutoff_convergence,
     ``trial_competitor, ``finite_comparison, ``scalar_of_cutoffs,
     ``reference_admissible, ``tip_admissible, ``strain_difference,
     ``polarRules, ``airy_potential, ``power_three, ``pullback_rule,
     ``weak_average, ``weak_airy, ``airy_mix, ``stress_kernel, ``mixed_bridge,
     ``fourierFacts, ``gagliardo_fourier, ``tensor_plancherel, ``slice_transform,
     ``slicing_of_sobolev, ``tipU_longitudinal_jump, ``single_crossing_formula,
     ``geometry_bridge, ``split_finite_crack, ``projection_estimate, ``surface_change,
     ``mode_identity, ``comparison_from_modes, ``quantitative_comparison,
     ``compare_pair, ``conjecture_of_inputs]
  checkPath ``ball_from_classical [``conjecture_from_classical, ``conjecture_iff_ball]
  checkPath ``equality_from_classical
    [``geometry_with_vertical, ``vertical_closed, ``reduction_for_geometry,
     ``necessary_of_equality]
  checkPath ``open_from_classical
    [``conjecture_from_classical, ``conjecture_iff_open, ``open_delta_outside,
     ``qq_outside, ``ae_deriv_equal_on_coincidence, ``cancel_exterior]
  checkPath ``comparison_and_rigidity
    [``open_from_classical, ``rigidity_from_classical, ``equality_from_classical,
     ``local_minimum, ``first_variation, ``analytic_local_minimum, ``analytic_agreement,
     ``strip_cover, ``displacement_rigidity, ``slit_recovery, ``residual_length_zero,
     ``energy_eq_of_same_pair]

