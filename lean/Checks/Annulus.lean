module

public import Checks.Boundary
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A homogeneous potential with a strict angular sign gives a compactly
supported gradient test. The two transition integrals are exactly constant
as the annulus grows. No smoothness at the origin is needed. -/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

namespace CasseseChecks

abbrev UnitSphere := ↥(sphere (0 : Space) 1)

private theorem radial_log {L : ℝ} (hL : 2 ≤ L) :
    (∫ r : Ioi (0:ℝ), (Ioc (2:ℝ) L).indicator (fun t => (t^14)⁻¹) r
      ∂Measure.volumeIoiPow 13) = Real.log (L/2) := by
  let g := (Ioc (2:ℝ) L).indicator (fun t => (t^14)⁻¹)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const 13).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi (fun a => Real.toNNReal (a^13) • g a)]
  have he : EqOn (fun a => Real.toNNReal (a^13) • g a)
      ((Ioc (2:ℝ) L).indicator fun a => a⁻¹) (Ioi 0) := by
    intro a ha
    have ha' : 0 < a := ha
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ha'.le _)]
    by_cases hx : a ∈ Ioc (2:ℝ) L
    · simp only [g, indicator_of_mem hx, smul_eq_mul]; field_simp
    · simp [g, hx]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc (2:ℝ) L ⊆ Ioi 0 from fun _ hx =>
      lt_trans (by norm_num : (0:ℝ) < 2) hx.1), ← intervalIntegral.integral_of_le hL,
    integral_inv_of_pos (by norm_num) (by linarith)]

/-- Polar coordinates at the critical degree `-14` with an arbitrary
angular integrand. -/
theorem annulus_log (F : Space → ℝ) (h : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = (r^14)⁻¹ * F x)
    {L : ℝ} (hL : 2 ≤ L) :
    (∫ x in {x : Space | ‖x‖ ∈ Ioc (2:ℝ) L}, F x) =
      (∫ x : UnitSphere, F x ∂(volume : Measure Space).toSphere) * Real.log (L/2) := by
  let f := {x : Space | ‖x‖ ∈ Ioc (2:ℝ) L}.indicator F
  let g := (Ioc (2:ℝ) L).indicator (fun t => (t^14)⁻¹)
  let μ := (volume : Measure Space)
  let e := homeomorphUnitSphereProd Space
  have hm : MeasurableSet {x : Space | ‖x‖ ∈ Ioc (2:ℝ) L} := measurableSet_Ioc.preimage measurable_norm
  rw [← integral_indicator hm, ← radial_log hL, ← integral_prod_mul]
  have he := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding
    (fun y => f (e.symm y))
  simp only [e, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe] at he
  rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton,
    show Module.finrank ℝ Space - 1 = 13 by simp [Space]] at he
  refine he.trans (integral_congr_ae (.of_forall ?_))
  rintro ⟨⟨x,hx⟩, ⟨r,hr⟩⟩
  have hx' := mem_sphere_zero_iff_norm.mp hx
  have hr' : 0 < r := hr
  change f (r • x) = F x * g r
  simp only [f, g, indicator, mem_ofPred, norm_smul, Real.norm_of_nonneg hr'.le, hx', mul_one]
  split <;> simp [h r hr', mul_comm]

private noncomputable def dual : (Space →L[ℝ] ℝ) ≃L[ℝ] Space :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv

private theorem symmetric_hessian {φ : Space → ℝ} (h : ContDiff ℝ 2 φ) (x : Space) :
    (fderiv ℝ (∇ φ) x).toLinearMap.IsSymmetric := by
  intro a b
  have hd := h.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  change ⟪fderiv ℝ (dual ∘ fderiv ℝ φ) x a, b⟫ = ⟪a, fderiv ℝ (dual ∘ fderiv ℝ φ) x b⟫
  rw [dual.comp_fderiv, real_inner_comm _ a]
  exact InnerProductSpace.toDual_symm_apply.trans ((hd a b).trans InnerProductSpace.toDual_symm_apply.symm)

private noncomputable def energy (H : Endomorphism → ℝ) (φ : Space → ℝ) (x : Space) :=
  H (fderiv ℝ (∇ φ) x)

private theorem local_energy {H : Endomorphism → ℝ} {φ ψ : Space → ℝ} {x : Space}
    (he : φ =ᶠ[𝓝 x] ψ) : energy H φ x = energy H ψ x := congrArg H he.gradient.fderiv_eq

private theorem scaled_energy {H : Endomorphism → ℝ} {φ ψ : Space → ℝ} {x : Space}
    {k : ℕ} {γ r : ℝ} (hk : γ * k = 14) (hr : 0 < r)
    (hh : ∀ t : ℝ, 0 < t → ∀ A, H (t • A) = t^k * H A)
    (he : (fun y => φ (r • y)) =ᶠ[𝓝 x] (r^(2-γ)) • ψ) :
    energy H φ (r • x) = (r^14)⁻¹ * energy H ψ x := by
  have hg : (fun y => ∇ φ (r • y)) =ᶠ[𝓝 x] (r⁻¹*r^(2-γ)) • (∇ ψ) := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    have h := hy.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at h
    have h' := congrArg (fun B : Space →L[ℝ] ℝ => r⁻¹ • B) h
    simp only [inv_smul_smul₀ hr.ne', smul_smul] at h'
    change dual (fderiv ℝ φ (r • y)) = (r⁻¹*r^(2-γ)) • dual (fderiv ℝ ψ y)
    rw [h', map_smul]
  have h := hg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at h
  have h' := congrArg (fun B : Endomorphism => r⁻¹ • B) h
  simp only [inv_smul_smul₀ hr.ne', smul_smul] at h'
  have hc : r⁻¹*(r⁻¹*r^(2-γ)) = r^(-γ) := by
    rw [Real.rpow_sub hr, Real.rpow_two, Real.rpow_neg hr.le]
    field_simp
  unfold energy
  rw [h', hc, hh _ (by positivity), ← Real.rpow_mul_natCast hr.le, neg_mul, hk,
    Real.rpow_neg hr.le]
  norm_num

private noncomputable def χ : ContDiffBump (0 : Space) := ⟨5/4, 7/4, by norm_num, by norm_num⟩

private theorem inner_cut {x : Space} (hx : ‖x‖ ≤ 1) : χ =ᶠ[𝓝 x] 1 := by
  apply χ.eventuallyEq_one_of_mem_ball
  rw [mem_ball, dist_zero_right]
  exact hx.trans_lt (by norm_num [χ])

private theorem outer_cut {x : Space} (hx : 2 ≤ ‖x‖) : χ =ᶠ[𝓝 x] 0 := by
  have h : χ.rOut < ‖x‖ := lt_of_lt_of_le (by norm_num [χ]) hx
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)

private noncomputable def test (Φ : Space → ℝ) (L : ℝ) (x : Space) :=
  (χ (L⁻¹ • x) - χ x)*Φ x

private theorem cut_regular {Φ : Space → ℝ} (hd : ∀ x ≠ 0, ContDiffAt ℝ 2 Φ x)
    {L : ℝ} (hL : 2 ≤ L) : ContDiff ℝ 2 (test Φ L) ∧ HasCompactSupport (test Φ L) := by
  have hp : 0 < L := by linarith
  have hcont : Continuous (fun y : Space => L⁻¹ • y) := by fun_prop
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      have ht : Tendsto (fun y : Space => L⁻¹ • y) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      filter_upwards [χ.eventuallyEq_one, ht.eventually χ.eventuallyEq_one] with y hy hy'
      simp [test, show χ y = 1 from hy, show χ (L⁻¹ • y) = 1 from hy']
    · exact ((χ.contDiffAt.comp x (f := fun y => L⁻¹ • y) (by fun_prop)).sub χ.contDiffAt).mul
        (hd x hx)
  · apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space) (2*L)) isClosed_closedBall
    intro x hx
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    have hx' : 2 ≤ ‖L⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹), ← div_eq_inv_mul]
      exact (le_div_iff₀ hp).mpr hx.le
    rw [test, (outer_cut hx').self_of_nhds, (outer_cut (by linarith : 2 ≤ ‖x‖)).self_of_nhds]
    simp

private theorem split_shell {F : Space → ℝ} (h : Integrable F) {L : ℝ} (hL : 2 ≤ L) :
    (∫ x, F x) = (∫ x in {x : Space | ‖x‖ ≤ 2}, F x) +
      (∫ x in {x : Space | ‖x‖ ∈ Ioc (2:ℝ) L}, F x) + (∫ x in {x : Space | L < ‖x‖}, F x) := by
  let A := {x : Space | ‖x‖ ≤ 2}
  let B := {x : Space | ‖x‖ ∈ Ioc (2:ℝ) L}
  let C := {x : Space | L < ‖x‖}
  have hB : MeasurableSet B := measurableSet_Ioc.preimage measurable_norm
  have hC : MeasurableSet C := measurableSet_Ioi.preimage measurable_norm
  have h₁ : Disjoint A B := disjoint_left.mpr fun _ ha hb => hb.1.not_ge ha
  have h₂ : Disjoint (A ∪ B) C := disjoint_left.mpr fun x hab hc =>
    not_le.mpr (show L < ‖x‖ from hc) (hab.elim (fun ha => le_trans ha hL) (fun hb => hb.2))
  have he : A ∪ B ∪ C = univ := by
    ext x
    simp only [A, B, C, mem_union, mem_ofPred, mem_Ioc, mem_univ, iff_true]
    grind
  rw [← setIntegral_union h₁ hB h.integrableOn h.integrableOn,
    ← setIntegral_union h₂ hC h.integrableOn h.integrableOn, he, setIntegral_univ]

/-- For the manuscript take `k = 14*l`, `γ = 1/l`, `Φ` the homogeneous
Cartan potential, and `H` the extension of `h` by the symmetric part.
The conclusion supplies the symmetric test required by `reduction`. -/
theorem cutoff_test (H : Endomorphism → ℝ) (hc : Continuous H) (h₀ : H 0 = 0)
    {k : ℕ} {γ : ℝ} (hk : γ * k = 14) (hh : ∀ t : ℝ, 0 < t → ∀ A, H (t • A) = t^k * H A)
    (Φ : Space → ℝ) (hd : ∀ x ≠ 0, ContDiffAt ℝ 2 Φ x)
    (hΦ : ∀ r : ℝ, 0 < r → ∀ x, Φ (r • x) = r^(2-γ)*Φ x)
    (hneg : (∫ x : UnitSphere, H (fderiv ℝ (∇ Φ) x) ∂(volume : Measure Space).toSphere) < 0) :
    ∃ v : Space → Space, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧
      (∀ x, (fderiv ℝ v x).toLinearMap.IsSymmetric) ∧ (∫ x, H (fderiv ℝ v x)) < 0 := by
  let f := energy H Φ
  let a := energy H (fun y => (1-χ y)*Φ y)
  let b := energy H (fun y => χ y*Φ y)
  let A := ∫ x in {x : Space | ‖x‖ ≤ 2}, a x
  let B := ∫ x in {x : Space | 1 < ‖x‖}, b x
  let S := ∫ x : UnitSphere, f x ∂(volume : Measure Space).toSphere
  have hs : 0 < -S := neg_pos.mpr hneg
  have hlim : Tendsto (fun L : ℝ => Real.log (L/2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  obtain ⟨L,hL,hlt⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (hlim.eventually (eventually_gt_atTop ((A+B)/(-S))))).exists
  have hp : 0 < L := by linarith
  obtain ⟨hφ,hcφ⟩ := cut_regular hd hL
  let v := ∇ (test Φ L)
  have hv : ContDiff ℝ 1 v := dual.contDiff.comp (hφ.fderiv_right (by norm_num))
  have hv' : HasCompactSupport v := (hcφ.fderiv ℝ).comp_left dual.map_zero
  refine ⟨v, hv, hv', symmetric_hessian hφ, ?_⟩
  let F := energy H (test Φ L)
  have hF : Integrable F := (hc.comp (hv.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
    ((hv'.fderiv ℝ).comp_left h₀)
  have hcut (x : Space) (hx : ‖x‖ ≤ L) : ∀ᶠ y in 𝓝 x, χ (L⁻¹ • y) = 1 := by
    have hx' : ‖L⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹), ← div_eq_inv_mul]
      exact (div_le_one hp).mpr hx
    exact (show Continuous (fun y : Space => L⁻¹ • y) by fun_prop).continuousAt.eventually
      (inner_cut hx')
  have ha : (∫ x in {x : Space | ‖x‖ ≤ 2}, F x) = A := by
    apply setIntegral_congr_fun (measurableSet_Iic.preimage measurable_norm)
    intro x hx
    apply local_energy
    filter_upwards [hcut x (le_trans hx hL)] with y hy
    rw [test, hy]
  have hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = (r^14)⁻¹ * f x := fun r hr x =>
    scaled_energy hk hr hh (.of_forall (hΦ r hr))
  have hm : (∫ x in {x : Space | ‖x‖ ∈ Ioc (2:ℝ) L}, F x) = S * Real.log (L/2) := by
    refine Eq.trans ?_ (annulus_log f hf hL)
    apply setIntegral_congr_fun (measurableSet_Ioc.preimage measurable_norm)
    intro x hx
    apply local_energy
    filter_upwards [hcut x hx.2, outer_cut hx.1.le] with y hy hz
    simp [test, hy, show χ y = 0 from hz]
  have hb : (∫ x in {x : Space | L < ‖x‖}, F x) = B := by
    let A₁ := {x : Space | L < ‖x‖}
    let B₁ := {x : Space | 1 < ‖x‖}
    have he : (fun x => A₁.indicator F (L • x)) = fun x => (L^14)⁻¹ * B₁.indicator b x := by
      funext x
      have heq : L • x ∈ A₁ ↔ x ∈ B₁ := by
        change L < ‖L • x‖ ↔ 1 < ‖x‖
        rw [norm_smul, Real.norm_of_nonneg hp.le]
        simpa using (mul_lt_mul_iff_right₀ hp (b := 1) (c := ‖x‖))
      by_cases hx : x ∈ B₁
      · rw [indicator_of_mem (heq.mpr hx), indicator_of_mem hx]
        apply scaled_energy hk hp hh
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (show 1 < ‖x‖ from hx))]
          with y hy
        have hy' : 2 ≤ ‖L • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hp.le]
          exact hL.trans (le_mul_of_one_le_right hp.le hy.le)
        rw [test, inv_smul_smul₀ hp.ne', (outer_cut hy').self_of_nhds, hΦ L hp]
        simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem (mt heq.mp hx), indicator_of_notMem hx, mul_zero]
    have hm₁ : MeasurableSet A₁ := measurableSet_Ioi.preimage measurable_norm
    have hm₂ : MeasurableSet B₁ := measurableSet_Ioi.preimage measurable_norm
    have h := Measure.integral_comp_smul_of_nonneg volume (A₁.indicator F) L (hR := hp.le)
    rw [he, integral_const_mul, integral_indicator hm₂, integral_indicator hm₁,
      show Module.finrank ℝ Space = 14 by simp [Space], smul_eq_mul] at h
    exact mul_left_cancel₀ (by positivity : (L^14)⁻¹ ≠ 0) h.symm
  change (∫ x, F x) < 0
  rw [split_shell hF hL, ha, hm, hb]
  linarith only [(div_lt_iff₀ hs).mp hlt]

end CasseseChecks
