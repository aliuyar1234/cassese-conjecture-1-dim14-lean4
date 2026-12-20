module

public import Checks.Rotations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Moment matching on at most three points. The same proof applies when
two values coincide. A single signed correction of weight `m` accounts
for a missing polar direction at the two ends of the angular interval. -/

public section

open Finset

namespace CasseseChecks.Cartan

private theorem two_points (f : ℝ → ℝ) (x y : ℝ) :
    ∃ a b : ℝ, ∀ t, (t-x)*(t-y) = 0 → f t = a + b*t := by
  let b := (f y - f x)/(y-x)
  refine ⟨f x-b*x,b, fun t h => ?_⟩
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h]; ring
  rw [sub_eq_zero.mp h]
  by_cases he : y = x
  · rw [he]; ring
  linarith only [show b*(y-x) = f y-f x from div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

private theorem three_points (f : ℝ → ℝ) (x y z : ℝ) :
    ∃ a b c : ℝ, ∀ t, (t-x)*(t-y)*(t-z) = 0 → f t = a + b*t + c*t^2 := by
  obtain ⟨u,v,h⟩ := two_points (fun t => (f t-f x)/(t-x)) y z
  refine ⟨f x-u*x, u-v*x, v, fun t ht => ?_⟩
  rw [mul_assoc] at ht
  by_cases he : t-x = 0
  · rw [sub_eq_zero.mp he]; ring
  linarith only [(div_eq_iff he).mp (h t ((mul_eq_zero.mp ht).resolve_left he))]

theorem polar_sum (z w : Spectrum) (A B K D m : ℝ) (hD : D^2 = ((A-B)/2)^2+K^2)
    (hm : m ≠ 0 → K = 0)
    (hz : ∀ i, w i ≠ 0 → (z i-A)*(z i-B) = K^2)
    (h₀ : (∑ i, w i) + m = 2) (h₁ : (∑ i, w i * z i) + m*B = A+B) (f : ℝ → ℝ) :
    (∑ i, w i * f (z i)) + m*f B = f ((A+B)/2+D) + f ((A+B)/2-D) := by
  let x := (A+B)/2+D
  let y := (A+B)/2-D
  obtain ⟨a,b,h⟩ := two_points f x y
  have h' (t : ℝ) (ht : (t-A)*(t-B) = K^2) : f t = a+b*t := by
    apply h
    unfold x y
    linarith only [ht,hD]
  have he (i : Fin 14) : w i * f (z i) = a*w i + b*(w i*z i) := by
    by_cases hn : w i = 0
    · simp [hn]
    rw [h' _ (hz i hn)]; ring
  have he' : m * f B = a*m + b*(m*B) := by
    by_cases hn : m = 0
    · simp [hn]
    rw [h' B (by rw [hm hn]; ring)]; ring
  change _ = f x + f y
  simp_rw [he, he', h x (by simp), h y (by simp)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold x y
  linear_combination a*h₀ + b*h₁

theorem transverse_sum (d w : Spectrum) (C v r m : ℝ) (hv : C = 4*v^3 - 3*v)
    (hr : r^2 = 27*(1-v^2)) (hm : m ≠ 0 → C^2 = 1)
    (hd : ∀ i, w i ≠ 0 → 4*(d i)^3 - 3*d i + C = 0)
    (h₀ : (∑ i, w i) - m = 12) (h₁ : (∑ i, w i*d i) - m*(-C) = 0)
    (h₂ : (∑ i, w i*d i^2) - m*(-C)^2 = 6) (f : ℝ → ℝ) :
    (∑ i, w i * f (d i)) - m*f (-C) =
      4*f (v/2+r/6) + 4*f (v/2-r/6) + 4*f (-v) := by
  let x := v/2+r/6
  let y := v/2-r/6
  let z := -v
  obtain ⟨a,b,c,h⟩ := three_points f x y z
  have h' (t : ℝ) (ht : 4*t^3 - 3*t + C = 0) : f t = a+b*t+c*t^2 := by
    apply h
    unfold x y z
    linear_combination ht/4 - hv/4 - (t+v)*hr/36
  have he (i : Fin 14) : w i * f (d i) = a*w i + b*(w i*d i) + c*(w i*d i^2) := by
    by_cases hn : w i = 0
    · simp [hn]
    rw [h' _ (hd i hn)]; ring
  have he' : m * f (-C) = a*m + b*(m*(-C)) + c*(m*(-C)^2) := by
    by_cases hn : m = 0
    · simp [hn]
    rw [h' (-C) (by linear_combination -4*C*(hm hn))]; ring
  change _ = 4*f x + 4*f y + 4*f z
  simp_rw [he, he', h x (by simp), h y (by simp), h z (by simp)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  unfold x y z
  linear_combination a*h₀ + b*h₁ + c*h₂ - 2*c*hr/9

end CasseseChecks.Cartan
