module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radial cancellation. We check integrability as well as equality, since Lean
    defines the Bochner integral of a nonintegrable function to be zero. -/

@[expose] public section

open Set MeasureTheory

namespace CasseseChecks

noncomputable def inversionDensity (p r : ℝ) :=
  if r ≤ 1 then (1:ℝ) else (1-p/7)*r^(-2*p)

private theorem radial (p : ℝ) (hp : 7 < p) :
    IntegrableOn (fun r : ℝ => r^13 * inversionDensity p r) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, r^13 * inversionDensity p r) = 0 := by
  let F := fun r : ℝ => r^13 * inversionDensity p r
  have h₁ : EqOn F (fun r => r^13) (Ioc 0 1) := by
    intro r hr
    simp [F, inversionDensity, hr.2]
  have h₂ : EqOn F (fun r => (1-p/7)*r^(13-2*p)) (Ioi 1) := by
    intro r hr
    have hr' : 1 < r := hr
    have h13 : r^(13:ℝ) = r^13 := by simp
    simp only [F, inversionDensity, ite_eq_right hr'.not_ge, sub_eq_add_neg (13:ℝ),
      Real.rpow_add (zero_lt_one.trans hr'), h13, neg_mul]
    ring
  have he : 13-2*p < -1 := by linarith
  have hi : IntegrableOn F (Ioc 0 1) :=
    (continuous_id'.pow 13).integrableOn_Ioc.congr_fun h₁.symm measurableSet_Ioc
  have hj : IntegrableOn F (Ioi 1) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul (1-p/7))
      h₂.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine ⟨hi.union hj, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj,
    setIntegral_congr_fun measurableSet_Ioc h₁, setIntegral_congr_fun measurableSet_Ioi h₂,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, integral_const_mul,
    integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow]
  rw [show 13-2*p+1 = -2*(p-7) by ring]
  norm_num
  field_simp [(sub_pos.mpr hp).ne']
  ring

/-- In dimension fourteen, the density with interior value 1 and exterior
coefficient `1-p/7` is integrable and has zero integral for every `p > 7`. -/
theorem inversion_cancellation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 14)
    (p : ℝ) (hp : 7 < p) :
    Integrable (fun x : E => inversionDensity p ‖x‖) μ ∧
    (∫ x : E, inversionDensity p ‖x‖ ∂μ) = 0 := by
  rw [integrable_fun_norm_addHaar μ (f := inversionDensity p),
    integral_fun_norm_addHaar μ (inversionDensity p), hd]
  simpa only [smul_eq_mul, show (14:ℕ)-1 = 13 by rfl, (radial p hp).2, mul_zero,
    smul_zero, and_true] using (radial p hp).1

end CasseseChecks
