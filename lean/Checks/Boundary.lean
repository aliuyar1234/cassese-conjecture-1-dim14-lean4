module

public import Checks.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer of a strict test at the identity to a Lipschitz test on the unit
cube. The cutoff is the difference of two maps agreeing outside the larger
sphere. The theorem does not assume a quasiconvexity or approximation result. -/

@[expose] public section

open Filter MeasureTheory Set Topology EuclideanGeometry
open scoped RealInnerProductSpace NNReal

namespace CasseseChecks

abbrev Space := EuclideanSpace ℝ (Fin 14)
abbrev Endomorphism := Space →L[ℝ] Space

noncomputable def mirror (x : Space) : Endomorphism :=
  ((ℝ ∙ x)ᗮ.reflection : Space →L[ℝ] Space)

private noncomputable def foldAt (R : ℝ) (x : Space) : Space :=
  if ‖x‖ ≤ R then R⁻¹^2 • x else inversion 0 1 x

private theorem inverse_bound {R : ℝ} (hR : 1 ≤ R) : R⁻¹^2 ≤ 1 :=
  pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)

private theorem fold_lipschitz (R : ℝ) (hR : 1 ≤ R) : LipschitzWith 3 (foldAt R) := by
  have hp := zero_lt_one.trans_le hR
  have linear (x y : Space) : dist (R⁻¹^2 • x) (R⁻¹^2 • y) ≤ dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left dist_nonneg (inverse_bound hR)
  have across (x y : Space) (hx : ‖x‖ ≤ R) (hy : R < ‖y‖) :
      dist (R⁻¹^2 • x) (inversion 0 1 y) ≤ 3 * dist x y := by
    have hy₀ := hp.trans hy
    have hg : ‖y‖ - R ≤ dist x y := by
      rw [dist_comm, dist_eq_norm]
      exact (sub_le_sub_left hx _).trans (norm_sub_norm_le y x)
    have hinv : ‖y‖⁻¹^2 ≤ R⁻¹^2 := pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ hy₀ hp).mpr hy.le) 2
    have hdist : dist (R⁻¹^2 • y) (inversion 0 1 y) ≤ 2 * (‖y‖ - R) := by
      simp only [inversion, vsub_eq_sub, sub_zero, one_div, vadd_eq_add,
        add_zero, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hinv)]
      calc
        _ = (‖y‖ - R) * (‖y‖ + R) / (R^2 * ‖y‖) := by field_simp; ring
        _ ≤ _ := by
          apply (div_le_iff₀ (by positivity)).mpr
          have h₁ := le_mul_of_one_le_left hy₀.le (one_le_pow₀ hR (n := 2))
          have h₂ : ‖y‖ + R ≤ 2 * (R^2 * ‖y‖) := by linarith
          linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hy.le)]
    linarith only [dist_triangle (R⁻¹^2 • x) (R⁻¹^2 • y) (inversion 0 1 y),
      linear x y, hdist, hg]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  norm_num only [foldAt, NNReal.coe_ofNat]
  have hxy : 0 ≤ dist x y := dist_nonneg
  split_ifs with hx hy hy
  · linarith only [linear x y, hxy]
  · exact across x y hx (lt_of_not_ge hy)
  · rw [dist_comm, dist_comm x y]; exact across y x hy (lt_of_not_ge hx)
  · have hx' := hp.trans (lt_of_not_ge hx)
    have hy' := hp.trans (lt_of_not_ge hy)
    rw [dist_inversion_inversion (norm_pos_iff.mp hx') (norm_pos_iff.mp hy'),
      dist_zero_right, dist_zero_right, one_pow, one_div]
    have hu := one_le_mul_of_one_le_of_one_le (hR.trans (le_of_not_ge hx)) (hR.trans (le_of_not_ge hy))
    exact mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hu).trans (by norm_num)) hxy

private theorem inside {x : Space} {R : ℝ} (h : ‖x‖ < R) :
    HasFDerivAt (foldAt R) (R⁻¹^2 • ContinuousLinearMap.id ℝ Space) x := by
  apply ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (R⁻¹^2)).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  exact ite_eq_left (le_of_lt hy)

private theorem outside {x : Space} (h : 1 < ‖x‖) :
    HasFDerivAt (foldAt 1) (‖x‖⁻¹^2 • mirror x) x := by
  have hd := hasFDerivAt_inversion (R := 1) (c := 0) (norm_pos_iff.mp (zero_lt_one.trans h))
  rw [dist_zero_right, sub_zero, one_div] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact ite_eq_right (not_le.mpr hy)

private theorem ae_radius (R : ℝ) : ∀ᵐ x : Space, ‖x‖ ≠ R := by
  rw [ae_iff]
  simpa [Metric.sphere] using (volume : Measure Space).addHaar_sphere 0 R

private noncomputable def cut (v : Space → Space) (R : ℝ) : Space → Space :=
  foldAt 1 - foldAt R + v

section Cut
variable {v : Space → Space} (hs : ∀ x, 1 < ‖x‖ → v x = 0)
  {R : ℝ} (hR : 1 < R) {x : Space}

include hs hR in
private theorem cut_zero (hx : R < ‖x‖) : cut v R x = 0 := by
  simp [cut, foldAt, hx.not_ge, (hR.trans hx).not_ge, hs x (hR.trans hx)]

include hs in
private theorem dv_zero (hx : 1 < ‖x‖) : fderiv ℝ v x = 0 := by
  have h : v =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy using hs y hy
  simpa using h.fderiv_eq (𝕜 := ℝ)

include hs hR in
private theorem dcut_zero (hx : R < ‖x‖) : fderiv ℝ (cut v R) x = 0 := by
  have h : cut v R =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      using cut_zero hs hR hy
  simpa using h.fderiv_eq (𝕜 := ℝ)

include hR in
private theorem dcut_inside (hd : Differentiable ℝ v) (hx : ‖x‖ < 1) :
    fderiv ℝ (cut v R) x = ContinuousLinearMap.id ℝ Space -
      R⁻¹^2 • ContinuousLinearMap.id ℝ Space + fderiv ℝ v x := by
  simpa [cut] using (((inside hx).sub (inside (hx.trans hR))).add (hd x).hasFDerivAt).fderiv

include hs in
private theorem dcut_middle (hd : Differentiable ℝ v) (hx : 1 < ‖x‖) (hx' : ‖x‖ < R) :
    fderiv ℝ (cut v R) x = ‖x‖⁻¹^2 • mirror x - R⁻¹^2 • ContinuousLinearMap.id ℝ Space := by
  simpa [cut, dv_zero hs hx] using
    (((outside hx).sub (inside hx')).add (hd x).hasFDerivAt).fderiv

end Cut

private theorem density_power (r p : ℝ) (hr : 0 ≤ r) : (r⁻¹^2)^p = r^(-2*p) := by
  rw [inv_pow, Real.inv_rpow (sq_nonneg _), neg_mul, Real.rpow_neg hr,
    ← Real.rpow_natCast_mul hr]
  norm_num

section Limit

variable {p : ℝ} {F : Endomorphism → ℝ} {v : Space → Space}
  (hp : 7 < p) (hc : Continuous F) (hh : ∀ (r : ℝ), 0 ≤ r → ∀ A, F (r • A) = r^p * F A)
  (hi : F (ContinuousLinearMap.id ℝ Space) = 1) (hj : ∀ x ≠ 0, F (mirror x) = 1-p/7)
  (hs : ∀ x, 1 < ‖x‖ → v x = 0) (hd : Differentiable ℝ v)

include hp hh in
private theorem at_zero : F 0 = 0 := by
  have hz := hh 0 le_rfl 0
  rw [zero_smul ℝ (0 : Endomorphism), Real.zero_rpow (show p ≠ 0 by linarith), zero_mul] at hz
  exact hz

include hc hh hi hj hs hd in
private theorem energy_limit {x : Space} (hx : ‖x‖ ≠ 1) :
    Tendsto (fun R => F (fderiv ℝ (cut v R) x)) atTop
      (𝓝 (inversionDensity p ‖x‖ + (F (ContinuousLinearMap.id ℝ Space + fderiv ℝ v x) - 1))) := by
  let I := ContinuousLinearMap.id ℝ Space
  have hlim : Tendsto (fun R : ℝ => R⁻¹^2 • I) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).smul (tendsto_const_nhds (x := I))
    rw [zero_pow (by decide : (2:ℕ) ≠ 0), zero_smul ℝ I] at h
    exact h
  rcases hx.lt_or_gt with hx | hx
  · have hlin : Tendsto (fun R : ℝ => I - R⁻¹^2 • I + fderiv ℝ v x) atTop
        (𝓝 (I + fderiv ℝ v x)) := by
      simpa using ((tendsto_const_nhds (x := I)).sub hlim).add
        (tendsto_const_nhds (x := fderiv ℝ v x))
    rw [inversionDensity, ite_eq_left hx.le, add_comm, sub_add_cancel]
    refine (hc.continuousAt.tendsto.comp hlin).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
    simp only [Function.comp_apply, dcut_inside hR hd hx, I]
  · have hlin : Tendsto (fun R : ℝ => ‖x‖⁻¹^2 • mirror x - R⁻¹^2 • I) atTop
        (𝓝 (‖x‖⁻¹^2 • mirror x)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ‖x‖⁻¹^2 • mirror x)).sub hlim
    have hval : F (‖x‖⁻¹^2 • mirror x) = inversionDensity p ‖x‖ := by
      rw [hh _ (sq_nonneg _), hj x (norm_pos_iff.mp (zero_lt_one.trans hx)),
        density_power _ _ (norm_nonneg _), mul_comm, inversionDensity, ite_eq_right hx.not_ge]
    rw [dv_zero hs hx, add_zero, hi, sub_self, add_zero, ← hval]
    refine (hc.continuousAt.tendsto.comp hlin).congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖] with R hR
    simp only [Function.comp_apply, dcut_middle hs hd hx hR, I]

include hp hc hh hs hd in
private theorem energy_bound {K : ℝ≥0} (hv : LipschitzWith K v) :
    ∃ B : ℝ, ∀ R : ℝ, 1 < R → ∀ᵐ x : Space,
      ‖F (fderiv ℝ (cut v R) x)‖ ≤ B * ‖inversionDensity p ‖x‖‖ := by
  let I := ContinuousLinearMap.id ℝ Space
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Endomorphism) (2 + K)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb (A : Endomorphism) (hA : ‖A‖ ≤ 2 + K) : ‖F A‖ ≤ C :=
    hC A (by simpa using hA)
  have hC₀ := (norm_nonneg _).trans (hb 0 (by simp; positivity))
  have ha : 0 < p/7 - 1 := by linarith
  let B := C + C / (p/7 - 1)
  have hB : C ≤ B := le_add_of_nonneg_right (div_nonneg hC₀ ha.le)
  have hB' : C ≤ B * (p/7 - 1) := by
    rw [show B = C + C / (p/7 - 1) from rfl, add_mul, div_mul_cancel₀ C ha.ne']
    exact le_add_of_nonneg_left (mul_nonneg hC₀ ha.le)
  refine ⟨B, fun R hR => ?_⟩
  filter_upwards [ae_radius 1, ae_radius R] with x hx hx'
  rcases hx.lt_or_gt with hx | hx
  · rw [inversionDensity, ite_eq_left hx.le, norm_one, mul_one, dcut_inside hR hd hx]
    apply le_trans _ hB
    apply hb
    refine le_trans (norm_add_le _ _) (add_le_add ?_ (norm_fderiv_le_of_lipschitz ℝ hv))
    apply le_trans (norm_sub_le _ _)
    rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (sq_nonneg _), mul_one]
    linarith only [inverse_bound hR.le]
  rcases hx'.lt_or_gt with hx' | hx'
  · have hx₀ := zero_lt_one.trans hx
    have hk : 0 < ‖x‖⁻¹^2 := by positivity
    let t := R⁻¹^2 / ‖x‖⁻¹^2
    have ht : t ≤ 1 := (div_le_one hk).mpr (pow_le_pow_left₀ (by have := hx₀.trans hx'; positivity)
      ((inv_le_inv₀ (hx₀.trans hx') hx₀).mpr hx'.le) 2)
    have ht₀ : 0 ≤ t := div_nonneg (sq_nonneg _) hk.le
    have hA : ‖mirror x - t • I‖ ≤ 2 + K := by
      apply le_trans (norm_sub_le _ _)
      rw [norm_smul, Real.norm_of_nonneg ht₀, show ‖I‖ = 1 from ContinuousLinearMap.norm_id,
        show ‖mirror x‖ = 1 from LinearIsometryEquiv.norm_toContinuousLinearMap _]
      linarith only [ht, K.coe_nonneg]
    have he : fderiv ℝ (cut v R) x = ‖x‖⁻¹^2 • (mirror x - t • I) := by
      rw [dcut_middle hs hd hx hx', smul_sub, smul_smul, mul_div_cancel₀ _ hk.ne']
    rw [he, hh _ hk.le, density_power _ _ hx₀.le, norm_mul, inversionDensity,
      ite_eq_right hx.not_ge, norm_mul, Real.norm_eq_abs (1-p/7),
      abs_of_neg (by linarith : 1-p/7 < 0), neg_sub, ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hb _ hA).trans hB') (norm_nonneg _)
  · rw [dcut_zero hs hR hx', at_zero hp hh, norm_zero]
    exact mul_nonneg (hC₀.trans hB) (norm_nonneg _)

include hp hc hh hi hj hs hd in
private theorem cut_negative {K : ℝ≥0} (hv : LipschitzWith K v)
    (hneg : (∫ x, F (ContinuousLinearMap.id ℝ Space + fderiv ℝ v x) - 1) < 0) :
    ∃ R : ℝ, 1 < R ∧ (∫ x, F (fderiv ℝ (cut v R) x)) < 0 := by
  obtain ⟨B,hB⟩ := energy_bound hp hc hh hs hd hv
  obtain ⟨hμ,hzero⟩ := inversion_cancellation (volume : Measure Space) (by simp [Space]) p hp
  have himp : Integrable (fun x => F (ContinuousLinearMap.id ℝ Space + fderiv ℝ v x) - 1) :=
    Integrable.of_integral_ne_zero hneg.ne
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun R x => F (fderiv ℝ (cut v R) x))
    (f := fun x => inversionDensity p ‖x‖ + (F (ContinuousLinearMap.id ℝ Space + fderiv ℝ v x) - 1))
    (fun x => B * ‖inversionDensity p ‖x‖‖)
    (Eventually.of_forall fun R => (hc.measurable.comp (measurable_fderiv ℝ (cut v R))).aestronglyMeasurable)
    ((eventually_gt_atTop 1).mono hB) (hμ.norm.const_mul B)
    ((ae_radius 1).mono fun _ hx => energy_limit hc hh hi hj hs hd hx)
  rw [integral_add hμ himp, hzero, zero_add] at hlim
  exact ((eventually_gt_atTop 1).and (hlim.eventually (gt_mem_nhds hneg))).exists

end Limit

private noncomputable def rescale (a : ℝ) (v : Space → Space) : Space → Space :=
  a⁻¹ • (fun x => v (a • x))

private theorem drescale {a : ℝ} (ha : 0 < a) (v : Space → Space) (x : Space) :
    fderiv ℝ (rescale a v) x = fderiv ℝ v (a • x) := by
  rw [rescale, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ ha.ne']

private theorem rescale_negative {a : ℝ} (ha : 0 < a) (F : Endomorphism → ℝ) (v : Space → Space)
    (h : (∫ x, F (fderiv ℝ v x)) < 0) : (∫ x, F (fderiv ℝ (rescale a v) x)) < 0 := by
  simp_rw [drescale ha]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun y => F (fderiv ℝ v y)) a (hR := ha.le),
    smul_eq_mul]
  exact mul_neg_of_pos_of_neg (by positivity) h

private theorem rescale_lip (a : ℝ) {v : Space → Space} {K : ℝ≥0} (hv : LipschitzWith K v) :
    LipschitzWith (‖a⁻¹‖₊ * (K * ‖a‖₊)) (rescale a v) :=
  (lipschitzWith_smul a⁻¹).comp (hv.comp (lipschitzWith_smul a))

/-- For any continuous homogeneous integrand with the two specified values, a
compactly supported C¹ perturbation improving the identity gives a Lipschitz
map zero off the open unit cube, with strictly negative integral on the closed
unit cube. `Space` is Euclidean 14-space; the matrices act as linear maps. -/
theorem zero_boundary_transfer (p : ℝ) (hp : 7 < p) (F : Endomorphism → ℝ)
    (hc : Continuous F) (hh : ∀ (r : ℝ), 0 ≤ r → ∀ A, F (r • A) = r^p * F A)
    (hi : F (ContinuousLinearMap.id ℝ Space) = 1) (hj : ∀ x ≠ 0, F (mirror x) = 1-p/7)
    (v : Space → Space) (hd : ContDiff ℝ 1 v) (hs : HasCompactSupport v)
    (hneg : (∫ x, F (ContinuousLinearMap.id ℝ Space + fderiv ℝ v x) - 1) < 0) :
    ∃ (u : Space → Space) (L : ℝ≥0), LipschitzWith L u ∧
      (∀ x, (¬ ∀ i, x i ∈ Ioo (0:ℝ) 1) → u x = 0) ∧
      (∫ x in {x : Space | ∀ i, x i ∈ Icc (0:ℝ) 1}, F (fderiv ℝ u x)) < 0 := by
  obtain ⟨a,ha,hA⟩ := hs.isCompact.isBounded.exists_pos_norm_lt
  obtain ⟨K,hK,hD⟩ := ((hs.fderiv ℝ).isCompact_range
    (hd.continuous_fderiv one_ne_zero)).isBounded.exists_pos_norm_lt
  have hv : LipschitzWith ⟨K,hK.le⟩ v :=
    lipschitzWith_of_nnNorm_fderiv_le (hd.differentiable one_ne_zero) fun x =>
      NNReal.coe_le_coe.mp (hD _ (mem_range_self x)).le
  let w := rescale a v
  have hw : Differentiable ℝ w := by
    have hv' := hd.differentiable one_ne_zero
    unfold w rescale
    fun_prop
  have hs' (x : Space) (hx : 1 < ‖x‖) : w x = 0 := by
    have hax : a • x ∉ tsupport v := by
      intro h
      have hlt := hA _ h
      rw [norm_smul, Real.norm_of_nonneg ha.le] at hlt
      exact hlt.not_ge (le_mul_of_one_le_right ha.le hx.le)
    simp only [w, rescale, Pi.smul_apply, image_eq_zero_of_notMem_tsupport hax, smul_zero]
  have hneg' := rescale_negative ha (fun A => F (ContinuousLinearMap.id ℝ Space + A) - 1) v hneg
  obtain ⟨R,hR,hsmall⟩ := cut_negative hp hc hh hi hj hs' hw (rescale_lip a hv) hneg'
  let c : Space := WithLp.toLp 2 (fun _ : Fin 14 => (1:ℝ)/2)
  let b := 4*R
  have hb : 0 < b := by unfold b; linarith
  let u := fun x => rescale b (cut w R) (x-c)
  have hfar (x : Space) (hx : ¬ ∀ i, x i ∈ Ioo (0:ℝ) 1) : R < ‖b • (x-c)‖ := by
    have hdist : 1/2 ≤ ‖x-c‖ := by
      by_contra! h
      apply hx
      intro i
      have hi' : ‖x i - 1/2‖ < 1/2 := (PiLp.norm_apply_le (x-c) i).trans_lt h
      rw [Real.norm_eq_abs, abs_lt] at hi'
      exact ⟨by linarith, by linarith⟩
    rw [norm_smul, Real.norm_of_nonneg hb.le]
    have h := mul_le_mul_of_nonneg_left hdist hb.le
    unfold b at h ⊢
    linarith
  have hlip := ((fold_lipschitz 1 le_rfl).sub (fold_lipschitz R hR.le)).add (rescale_lip a hv)
  refine ⟨u, _, (rescale_lip b (v := cut w R) hlip).comp
    (LipschitzWith.id.sub (LipschitzWith.const c)), ?_, ?_⟩
  · intro x hx
    simp only [u, rescale, Pi.smul_apply, cut_zero hs' hR (hfar x hx), smul_zero]
  have du (x : Space) : fderiv ℝ u x = fderiv ℝ (rescale b (cut w R)) (x-c) := fderiv_comp_sub c
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [du]
    rw [integral_sub_right_eq_self (fun y => F (fderiv ℝ (rescale b (cut w R)) y)) c]
    exact rescale_negative hb F (cut w R) hsmall
  · intro x hx
    have hx' : ¬ ∀ i, x i ∈ Ioo (0:ℝ) 1 := fun h => hx (fun i => Ioo_subset_Icc_self (h i))
    rw [du, drescale hb, dcut_zero hs' hR (hfar x hx'), at_zero hp hh]

end CasseseChecks
