module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The angular comparison allows the profile to depend on the power. -/

public section

open Filter MeasureTheory Set Topology

namespace CasseseChecks

/-- Take `r` to be half the spectral spread and `F l` the raw profile for
`γ = 1/l`. The profile need only be uniformly negative where `r > a`.
`V` is a smaller neighborhood of the maximizing directions, of positive measure. -/
theorem angular_negative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (r : Ω → ℝ) (F : ℕ → Ω → ℝ) (a b c M : ℝ) (V : Set Ω)
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) (hM : 0 ≤ M)
    (hr : ∀ x, 0 ≤ r x) (hV : MeasurableSet V) (hv : 0 < μ.real V) (hb : ∀ x ∈ V, b ≤ r x)
    (hf : ∀ᶠ l : ℕ in atTop, ∀ x, F l x ≤ M ∧ (a < r x → F l x ≤ -c))
    (hi : ∀ᶠ l : ℕ in atTop, Integrable (fun x => (r x)^(14*l) * F l x) μ) :
    ∀ᶠ l : ℕ in atTop, (∫ x, (r x)^(14*l) * F l x ∂μ) < 0 := by
  have hb₀ := ha.trans_lt hab
  have hratio := (div_lt_one hb₀).mpr hab
  have hlim : Tendsto (fun l : ℕ => μ.real univ * M * (a/b)^(14*l)) atTop (𝓝 0) := by
    have h₀ := div_nonneg ha hb₀.le
    have h₁ := pow_lt_one₀ h₀ hratio (by decide : (14:ℕ) ≠ 0)
    have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg h₀ 14) h₁
    simpa only [pow_mul, mul_zero] using h₂.const_mul (μ.real univ * M)
  filter_upwards [hf, hi, hlim.eventually (gt_mem_nhds (mul_pos hv hc))] with l hF hI hsmall
  let k := 14*l
  have hA : Integrable (fun _ : Ω => M*a^k) μ := integrable_const _
  have hB : Integrable (V.indicator fun _ : Ω => c*b^k) μ := (integrable_const _).indicator hV
  have hdom : (fun x => (r x)^k * F l x) ≤
      (fun _ : Ω => M*a^k) - V.indicator (fun _ => c*b^k) := by
    intro x
    simp only [Pi.sub_apply]
    have hn : 0 ≤ M*a^k := by positivity
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
      have hneg := (hF x).2 (hab.trans_le (hb x hx))
      linarith only [hn, mul_le_mul_of_nonneg_left hneg (pow_nonneg (hr x) k),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀.le (hb x hx) k) hc.le]
    · rw [indicator_of_notMem hx, sub_zero]
      rcases le_or_gt (r x) a with hr' | hr'
      · rw [mul_comm (r x ^ k)]
        exact mul_le_mul (hF x).1 (pow_le_pow_left₀ (hr x) hr' k) (pow_nonneg (hr x) k) hM
      · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hr x) k)
          ((hF x).2 hr' |>.trans (neg_nonpos.mpr hc.le))).trans hn
  apply lt_of_le_of_lt (integral_mono hI (hA.sub hB) hdom)
  simp only [Pi.sub_apply]
  rw [integral_sub hA hB, integral_const, integral_indicator_const _ hV,
    smul_eq_mul, smul_eq_mul]
  change μ.real univ * M * (a/b)^k < μ.real V * c at hsmall
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hb₀ k)] at hsmall
  linarith only [hsmall]

end CasseseChecks
