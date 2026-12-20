module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two indefinite quadratic expressions used in lifting the seed. -/

@[expose] public section

namespace CasseseChecks

private theorem split_pair (x y a b C B : ℝ) (h : x*y = a*b) (hc : 0 ≤ C) (hb : B ≤ C) :
    4 * (B * max x 0 * max y 0 + B * max (-x) 0 * max (-y) 0) ≤
      4 * (B*x*y) + C*(a-b)^2 := by
  have h₀ := mul_nonneg hc (sq_nonneg (a-b))
  have h₁ (hxy : x*y ≤ 0) : 0 ≤ 4 * (B*x*y) + C*(a-b)^2 := by
    have hm := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) hxy
    linarith only [hm, mul_nonneg hc (sq_nonneg (a+b)), congrArg (fun w => C*w) h]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx)]
    linarith
  · rw [max_eq_right hy, max_eq_right (neg_nonpos.mpr hx)]
    simpa using h₁ (mul_nonpos_of_nonneg_of_nonpos hx hy)
  · rw [max_eq_right hx, max_eq_right (neg_nonpos.mpr hy)]
    simpa using h₁ (mul_nonpos_of_nonpos_of_nonneg hx hy)
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), max_eq_left (neg_nonneg.mpr hy)]
    linarith

/-- A quadratic form nonnegative on the positive orthant may lose curvature
on the diagonal of a rank-one matrix, but only at the expense of its skew part.
Use a different bound for each ordered pair; some coefficients can diverge. -/
theorem skew_loss {ι : Type*} [Fintype ι] (B : ι → ι → ℝ) (u v : ι → ℝ)
    (hpos : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → 0 ≤ ∑ i, ∑ j, B i j * w i * w j) :
    0 ≤ 4 * (∑ i, ∑ j, B i j * (u i*v i) * (u j*v j)) +
      ∑ i, ∑ j, max (B i j) 0 * (u i*v j - u j*v i)^2 := by
  have hp := hpos (fun i => max (u i*v i) 0) (fun i => le_max_right _ _)
  have hn := hpos (fun i => max (-(u i*v i)) 0) (fun i => le_max_right _ _)
  apply le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (add_nonneg hp hn))
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    split_pair _ _ _ _ _ _ (by ring) (le_max_right _ _) (le_max_left _ _)

/-- One summand of the second variation of the exterior branch, before the
positive minor-norm term. Here `s = sᵢ`, `d = Dᵢ`, so the determinant is `s*d`. -/
noncomputable def mixed (P Q s d x y : ℝ) :=
  ((P-Q*(s*d))*(x^2+y^2) + 2*(P*s-Q*d)*x*y) / (1-s^2)

private theorem mixed_bound (P Q s d x y M : ℝ) (hs : |s| < 1)
    (h₁ : 0 ≤ P-Q*d + M*(1-s)) (h₂ : 0 ≤ P+Q*d + M*(1+s)) :
    -M*(x^2+y^2) ≤ mixed P Q s d x y := by
  have ha : 0 < 1-s := sub_pos.mpr (abs_lt.mp hs).2
  have hb : 0 < 1+s := by linarith [(abs_lt.mp hs).1]
  have hden : 0 < 1-s^2 := by linarith only [mul_pos ha hb]
  apply (le_div_iff₀ hden).mpr
  linarith only [mul_nonneg (mul_nonneg h₁ hb.le) (sq_nonneg (x+y)),
    mul_nonneg (mul_nonneg h₂ ha.le) (sq_nonneg (x-y))]

theorem outer_mixed_nonneg (P Q s d x y : ℝ) (hs : |s| < 1) (hq : 0 ≤ Q)
    (h : Q*|d| ≤ P) : 0 ≤ mixed P Q s d x y := by
  have hd : |Q*d| ≤ P := by rwa [abs_mul, abs_of_nonneg hq]
  simpa using mixed_bound P Q s d x y 0 hs (by linarith [(abs_le.mp hd).2])
    (by linarith [(abs_le.mp hd).1])

/-- At negative determinant the possible loss stays bounded even as `|s| → 1`.
The sign of `s*d` places the small denominator in the nonnegative square. -/
theorem outer_mixed_near_reflection (P Q s d x y : ℝ) (hs : |s| < 1) (hd : |d| ≤ 1)
    (hp : 0 ≤ P) (hq : P ≤ Q) (h : s*d ≤ 0) :
    -(Q-P)*(x^2+y^2) ≤ mixed P Q s d x y := by
  have ha := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (abs_lt.mp hs).2.le)
  have hb := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 1+s by linarith [(abs_lt.mp hs).1])
  have hq₀ := hp.trans hq
  have hd₁ := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hq₀
  have hd₂ := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hq₀
  apply mixed_bound _ _ _ _ _ _ _ hs <;> rcases mul_nonpos_iff.mp h with h' | h'
  · linarith [mul_nonpos_of_nonneg_of_nonpos hq₀ h'.2]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) h'.1]
  · linarith [mul_nonneg (sub_nonneg.mpr hq) h'.1]
  · linarith [mul_nonneg hq₀ h'.2]

end CasseseChecks
