module
public import Griffith.SlicingBridge

/-!
# Recovering the whole slit from equality of displacements

A vertical line on which the competitor has a continuous representative
at a negative abscissa cannot carry the two different opening traces.
The argument uses no pointwise identification of the two displacements
on the crack itself.
-/

@[expose] public noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace Griffith.Planar

private theorem vertical_eq_ae {v : Pair} {l μ : ℝ}
    (heq : v.u =ᵐ[volume] tipU l μ) :
    ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, v.u (coords 0 t s) = tipU l μ (coords 0 t s) := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae heq
  rw [Measure.volume_eq_prod] at h
  have h' := Measure.ae_ae_of_ae_prod h
  simpa only [Complex.measurableEquivRealProd_symm_apply,coords,cos_zero,sin_zero,
    mul_one,mul_zero,sub_zero,zero_add] using h'

private theorem vertical_cont (t : ℝ) : Continuous (coords 0 t) := by
  have he : coords 0 t = fun s => Complex.equivRealProdCLM.symm (t,s) := by
    funext s
    simp only [coords,cos_zero,sin_zero,mul_one,mul_zero,sub_zero,zero_add]
    rfl
  rw [he]
  exact Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk_right t)

/-- Away from the crossing, equality almost everywhere along the line is
pointwise equality of the two continuous representatives. -/
private theorem vertical_eq {v : Pair} {l μ t : ℝ} {U : ℝ → ℝ}
    (hc : IsClosed v.crack) (hu : SliceRepresentative v 0 t U)
    (he : ∀ᵐ s : ℝ, v.u (coords 0 t s) = tipU l μ (coords 0 t s)) :
    EqOn U (fun s => longitudinal 0 (tipU l μ (coords 0 t s)))
      ((coords 0 t ⁻¹' v.crackᶜ) ∩ {s | s ≠ crossing 0 t}) := by
  have ho := (hc.isOpen_compl.preimage (vertical_cont t)).inter
    (show IsOpen {s | s ≠ crossing 0 t} from isOpen_ne_fun continuous_id continuous_const)
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ho
  · intro s hs
    exact (hu.cont s hs.1).continuousWithinAt
  · intro s hs
    have hz : coords 0 t s ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      have hp : 0 < cos 0 := by simp
      rw [coords_im_crossing hp]
      exact mul_ne_zero (sub_ne_zero.mpr hs.2) hp.ne'
    have hp : Continuous (fun p : ℝ × ℝ => polarLong l μ 0 p.1 p.2) := by
      unfold polarLong
      fun_prop
    have h := (vertical_cont t).continuousAt (x := s)
    simp only [tipU_long]
    exact (hp.continuousAt.comp (h.norm.prodMk
      ((Complex.continuousAt_arg hz).comp h))).continuousWithinAt
  · apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [hu.agrees,he] with s hs he'
    intro hr
    rw [hs hr.1,he']

private theorem negative_crossing {v : Pair} {l μ t : ℝ} {U : ℝ → ℝ}
    (hm : 0 < μ) (hl : 0 < l+μ) (hc : IsClosed v.crack)
    (hu : SliceRepresentative v 0 t U) (ht : t < 0)
    (he : ∀ᵐ s : ℝ, v.u (coords 0 t s) = tipU l μ (coords 0 t s)) :
    (t : ℂ) ∈ v.crack := by
  by_contra hn
  have hp : 0 < cos 0 := by simp
  have hx : coords 0 t (crossing 0 t) ∉ v.crack := by
    simpa only [crossing_coords hp,cos_zero,div_one] using hn
  have hu0 := (hu.cont _ hx).tendsto
  have ho : coords 0 t ⁻¹' v.crackᶜ ∈ 𝓝 (crossing 0 t) :=
    (hc.isOpen_compl.preimage (vertical_cont t)).mem_nhds hx
  have heq := (vertical_eq hc hu he).symm
  have hL : Tendsto U (𝓝[<] (crossing 0 t)) (𝓝 (sideTrace l μ 0 (t / cos 0) (-1))) := by
    apply (tipU_left_limit hp ht.ne).congr'
    apply heq.eventuallyEq_of_mem
    exact inter_mem (nhdsWithin_le_nhds ho)
      (mem_of_superset self_mem_nhdsWithin (fun _ h => LT.lt.ne h))
  have hR : Tendsto U (𝓝[>] (crossing 0 t)) (𝓝 (sideTrace l μ 0 (t / cos 0) 1)) := by
    apply (tipU_right_limit hp ht.ne).congr'
    apply heq.eventuallyEq_of_mem
    exact inter_mem (nhdsWithin_le_nhds ho)
      (mem_of_superset self_mem_nhdsWithin (fun _ h => LT.lt.ne' h))
  have hj := tipU_longitudinal_jump hm hl hp ht.ne
  rw [tendsto_nhds_unique hR (tendsto_nhdsWithin_of_tendsto_nhds hu0),
      tendsto_nhds_unique hL (tendsto_nhdsWithin_of_tendsto_nhds hu0),sub_self] at hj
  have hE := modulus_pos hm hl
  have hneg := neg_pos.mpr ht
  apply (ne_of_gt (show 0 < cos 0 * (opening (modulus l μ) * √(-t / cos 0)) from ?_)) hj.symm
  unfold opening
  positivity

/-- The closed crack of any admissible representative of the opening
displacement must contain every point of the slit, including its tip. -/
theorem slit_recovery (acl : SobolevSlices) {v : Pair} {l μ : ℝ}
    (hm : 0 < μ) (hl : 0 < l+μ) (hv : Admissible l μ v)
    (heq : v.u =ᵐ[volume] tipU l μ) : slit ⊆ v.crack := by
  have hae : ∀ᵐ t : ℝ, t < 0 → (t : ℂ) ∈ v.crack := by
    filter_upwards [acl.representatives hm hl hv 0,vertical_eq_ae heq] with t h he
    obtain ⟨U,hu⟩ := h
    exact fun ht => negative_crossing hm hl hv.closed hu ht he
  have hc := hv.closed.preimage Complex.continuous_ofReal
  have ho := (isOpen_Iio (a := (0:ℝ))).inter hc.isOpen_compl
  have hzero : volume (Iio (0:ℝ) ∩ (Complex.ofReal ⁻¹' v.crack)ᶜ) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    exact fun t ht h => ht.2 (h ht.1)
  have hsub : Iio (0:ℝ) ⊆ Complex.ofReal ⁻¹' v.crack := by
    intro t ht
    by_contra hn
    exact (ho.measure_pos volume ⟨t,ht,hn⟩).ne' hzero
  have hall := closure_minimal hsub hc
  rw [closure_Iio] at hall
  rintro z ⟨hz,hr⟩
  have he : (↑z.re : ℂ) = z := by apply Complex.ext <;> simp [hz]
  exact he ▸ (show (↑z.re : ℂ) ∈ v.crack from hall hr)

end Griffith.Planar
