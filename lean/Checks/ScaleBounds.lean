module

public import Checks.ScaleJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted estimates for `d`, including two last-slot derivatives. -/

@[expose] public section

namespace CasseseChecks.Seed

open Jet

variable {s : Spectrum}

theorem deviation_pos (hs : Chamber s) (hc : Cap s) : 0 < deviation s := by
  linarith only [hs.width_pos, show width s ≤ down s 13 from (hc.down_bounds 12).2,
    hc.axis_distance.1]

private theorem unit_slope (hs : Chamber s) (hc : Cap s) (i : Fin 14) : |first s d i| ≤ 1 := by
  have hv := deviation_pos hs hc
  have hi := hc.down_bounds i
  have hw : width s ≤ down s 13 := (hc.down_bounds 12).2
  rw [abs_le]; constructor
  · apply le_of_mul_le_mul_left _ hv
    linarith only [d_first hv i, hi.2, hc.total_bounds.1, hc.axis_distance.1, hv]
  · apply le_of_mul_le_mul_left _ hv
    linarith only [d_first hv i, hi.1, hc.total_bounds.2, hc.axis_distance.1, hw, hv]

theorem slope_bound (hs : Chamber s) (hc : Cap s) (i : Fin 14) :
    |first s d i| ≤ 4 * weight s i := by
  by_cases hi : i = 13
  · subst i
    have hv := deviation_pos hs hc
    have he := d_first hv 13
    have hpos : 0 < down s 13 := hs.width_pos.trans_le (hc.down_bounds 12).2
    have hb : deviation s * |first s d 13| ≤ width s/7 := by
      rw [← abs_of_pos hv, ← abs_mul, abs_le]
      constructor
      · linarith only [he, hc.total_bounds.1, hc.axis_distance.2]
      · linarith only [he, hc.total_bounds.2, hc.deviation_upper, hs.width_pos]
    simp only [weight, ite_true, ← mul_div_assoc]
    rw [le_div_iff₀ hpos]
    linarith only [hb, hs.width_pos, mul_le_mul_of_nonneg_right hc.axis_distance.1
      (abs_nonneg (first s d 13))]
  · simp only [weight, ite_eq_right hi]; linarith only [unit_slope hs hc i]

private theorem ordinary_pair {i j : Fin 14} (h : i ≠ 13 ∨ j ≠ 13)
    (hs : Chamber s) (hc : Cap s) {x : ℝ} (hx : deviation s * |x| ≤ 8) :
    width s * |x| ≤ 256 * weight s i * weight s j := by
  have hp := hs.width_pos
  have h₁ : width s ≤ down s 13 := (hc.down_bounds 12).2
  have h₂ := hp.trans_le h₁
  have ha : down s 13 * |x| ≤ 256 := by
    linarith only [hx, mul_le_mul_of_nonneg_right hc.axis_distance.1 (abs_nonneg x)]
  have he : width s * |x| ≤ 256 * (width s / down s 13) := by
    rw [← mul_div_assoc, le_div_iff₀ h₂]
    linarith only [mul_le_mul_of_nonneg_left ha hp.le]
  unfold weight
  split <;> split
  · tauto
  · rwa [mul_one]
  · rwa [mul_one]
  · rw [mul_one, mul_one]
    exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg x)).trans ha

theorem quotient_bound (hs : Chamber s) (hc : Cap s) (i j : Fin 14) :
    width s * |minus s d i j| ≤ 256 * weight s i * weight s j := by
  by_cases h : i = j
  · subst j
    simp only [minus, sub_self, zero_div, abs_zero, mul_zero]
    have := (weight_bounds hs hc i).1
    positivity
  have hv := deviation_pos hs hc
  apply ordinary_pair (by omega) hs hc
  rw [← abs_of_pos hv, ← abs_mul, d_minus hs hv h]; norm_num

theorem hessian_bound (hs : Chamber s) (hc : Cap s) (i j : Fin 14) :
    width s * |second s d i j| ≤ 256 * weight s i * weight s j := by
  have hv := deviation_pos hs hc
  rcases em (i ≠ 13 ∨ j ≠ 13) with h|h
  · have hb (a : Fin 14) : |first s d a - 1/14| ≤ 2 := by
      have ha := abs_le.mp (unit_slope hs hc a)
      rw [abs_le]; constructor <;> linarith only [ha.1,ha.2]
    have he := mul_le_mul (hb i) (hb j) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    rw [← abs_mul] at he
    apply ordinary_pair h hs hc
    rw [← abs_of_pos hv, ← abs_mul, d_second hv, abs_le]
    split <;> constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2]
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  have he : deviation s * second s d 13 13 = first s d 13 * (1/7 - first s d 13) := by
    rw [d_second hv, ite_eq_left rfl]; ring
  have hm : |1/7 - first s d 13| ≤ 2 := by
    have ha := abs_le.mp (unit_slope hs hc 13)
    rw [abs_le]; constructor <;> linarith only [ha.1,ha.2]
  have hh := mul_le_mul (slope_bound hs hc 13) hm (abs_nonneg _)
    (by have := (weight_bounds hs hc 13).1; positivity)
  rw [← abs_mul, ← he, abs_mul, abs_of_pos hv] at hh
  have hw := (weight_bounds hs hc 13).1
  have h₁ : down s 13 * |second s d 13 13| ≤ 256 * weight s 13 := by
    linarith only [hh, hw, mul_le_mul_of_nonneg_right hc.axis_distance.1 (abs_nonneg (second s d 13 13))]
  have h₂ : width s = down s 13 * weight s 13 := by
    have hp : 0 < down s 13 := hs.width_pos.trans_le (hc.down_bounds 12).2
    simp [weight, mul_div_cancel₀ _ hp.ne']
  rw [h₂]
  linarith only [mul_le_mul_of_nonneg_right h₁ hw.le]

end CasseseChecks.Seed
