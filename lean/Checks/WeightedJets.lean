module

public import Checks.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact symmetric conditions used from the manuscript, before
multiplication by the power of `d`. In the notation of the manuscript
`A` may be a sufficiently small fixed multiple of `r^(k-2) z^ℓ`.
No hypothesis about the full-matrix variation or `p` occurs in `Control`. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed

open Jet

structure Control (s : Spectrum) (C A : ℝ) (g : Spectrum → ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 g s
  size : 0 ≤ A ∧ A ≤ (width s)^2
  value : |g s| ≤ C*A*(width s)^2
  slope : ∀ i, |first s g i| ≤ C*A*width s*weight s i
  mixed : ∀ i j, i ≠ j → second s g i j ≤ C*A
  quotient : ∀ i j, i ≠ j → -(C*A) ≤ minus s g i j
  curvature : ∀ w : Spectrum, (∀ i, 0 ≤ w i) →
    A*(∑ i, weight s i * w i)^2 ≤ ∑ i, ∑ j, coeff s g i j * w i * w j

namespace Control

variable {s : Spectrum} {C K A : ℝ} {f g : Spectrum → ℝ}

private theorem remainders (hs : Chamber s) (hc : Cap s) (hg : Control s C A g)
    (hf : Multiplier s K f) (i j : Fin 14) :
    let F := fun y => f y * g y
    let B := K*C*A*width s*weight s i*weight s j
    |second s F i j - f s * second s g i j| ≤ 3*B ∧
    |minus s F i j - f s * minus s g i j| ≤ B := by
  have hw := hs.width_pos
  have hv := hg.value
  have hwi := (weight_bounds hs hc i).1
  have hwj := (weight_bounds hs hc j).1
  have hk := zero_lt_one.trans_le (hf.value.1.trans hf.value.2)
  let B := K*C*A*width s*weight s i*weight s j
  have h₀ (x : ℝ) (h : width s * |x| ≤ K * weight s i * weight s j) : |g s * x| ≤ B := by
    have h₁ := mul_le_mul hv h (by positivity) ((abs_nonneg _).trans hv)
    rw [abs_mul]
    apply le_of_mul_le_mul_left _ hw
    unfold B; linarith only [h₁]
  have h₁ : |first s f i * first s g j| ≤ B := by
    rw [abs_mul]
    unfold B; linarith only [mul_le_mul (hf.slope i) (hg.slope j) (abs_nonneg _) (by positivity)]
  have h₂ : |first s f j * first s g i| ≤ B := by
    rw [abs_mul]
    unfold B; linarith only [mul_le_mul (hf.slope j) (hg.slope i) (abs_nonneg _) (by positivity)]
  dsimp only
  rw [Jet.second_mul hf.smooth hg.smooth, minus_mul (hf.smooth.differentiableAt (by decide))
    (hg.smooth.differentiableAt (by decide)), add_sub_cancel_left]
  refine ⟨?_,h₀ _ (hf.quotient i j)⟩
  have ha := abs_le.mp (h₀ _ (hf.mixed i j))
  rw [abs_le]
  unfold B at ha h₁ h₂
  constructor <;> linarith only [ha.1,ha.2,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem product_sign (hs : Chamber s) (hc : Cap s) (hg : Control s C A g)
    (hf : Multiplier s K f) (hw : 4*K*C*width s ≤ 1) :
    Copositive s (fun y => f y * g y) := by
  intro w h
  have hA := hg.size.1
  have hv := hf.value.1
  have h₀ : A*(∑ i, weight s i * w i)^2 ≤ f s * (∑ i, ∑ j, coeff s g i j * w i * w j) :=
    (hg.curvature w h).trans (le_mul_of_one_le_left
      (le_trans (by positivity) (hg.curvature w h)) hv)
  apply le_trans (sub_nonneg.mpr h₀)
  rw [sq, Fintype.sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hi := (weight_bounds hs hc i).1
  have hj := (weight_bounds hs hc j).1
  obtain ⟨h₁,h₂⟩ := remainders hs hc hg hf i j
  have h₃ : f s * coeff s g i j - A * weight s i * weight s j ≤
      coeff s (fun y => f y*g y) i j := by
    unfold coeff
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,
      mul_le_mul_of_nonneg_right hw (show 0 ≤ A*weight s i*weight s j by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (h i)) (h j)]

private theorem scale_down (hs : Chamber s) (hc : Cap s) (hg : Control s C A g)
    (hC : 0 < C) (i : Fin 14) : |g s| ≤ C*A ∧ |first s g i| ≤ C*A := by
  have hA := hg.size.1
  have hw := hs.width_pos
  have hw' := hc.width_bounds.2
  exact ⟨hg.value.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hw.le hw')),
    (hg.slope i).trans ((mul_le_of_le_one_right (by positivity) (weight_bounds hs hc i).2).trans
      (mul_le_of_le_one_right (by positivity) hw'))⟩

theorem product_size (hs : Chamber s) (hc : Cap s) (hg : Control s C A g)
    (hf : Multiplier s K f) (hC : 0 < C) :
    let F := fun y => f y * g y
    let B := 4*K*C*(width s)^2
    |F s| ≤ B ∧ (∀ i, -B ≤ first s F i) ∧ (∀ i j, i ≠ j → second s F i j ≤ B) ∧
      (∀ i j, i ≠ j → -B ≤ minus s F i j) := by
  have hv := zero_lt_one.trans_le hf.value.1
  have hK := hv.trans_le hf.value.2
  have hA := hg.size.1
  have hw := hs.width_pos
  have hb := mul_le_mul_of_nonneg_left hg.size.2 (show 0 ≤ K*C by positivity)
  have ha := mul_le_mul hf.value.2 le_rfl (show 0 ≤ C*A by positivity) hK.le
  have h₀ : |f s| ≤ K := by rw [abs_of_pos hv]; exact hf.value.2
  have hup := scale_down hs hc hg hC
  have ht (i j : Fin 14) : K*C*A*width s*weight s i*weight s j ≤ K*C*A := by
    have hi := weight_bounds hs hc i
    have hj := weight_bounds hs hc j
    have h₁ := mul_le_of_le_one_right (show 0 ≤ K*C*A by positivity) hc.width_bounds.2
    exact (mul_le_of_le_one_right (by have := hi.1; positivity) hj.2).trans
      ((mul_le_of_le_one_right (by positivity) hi.2).trans h₁)
  have hm (x y : ℝ) (hx : |x| ≤ K) (hy : |y| ≤ C*A) : -(K*(C*A)) ≤ x*y := by
    exact (abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul hx hy (abs_nonneg _) hK.le))).1
  dsimp only
  refine ⟨?_,fun i => ?_,fun i j hij => ?_,fun i j hij => ?_⟩
  · rw [abs_mul]
    linarith only [hb, mul_le_mul h₀ (hup 0).1 (abs_nonneg _) hK.le,
      show 0 ≤ K*C*A by positivity]
  · rw [first_mul (hf.smooth.differentiableAt (by decide)) (hg.smooth.differentiableAt (by decide))]
    have hi := (hf.slope i).trans (mul_le_of_le_one_right hK.le (weight_bounds hs hc i).2)
    linarith only [hb, hm _ _ h₀ (hup i).2, hm _ _ hi (hup i).1, show 0 ≤ K*C*A by positivity]
  · linarith only [hb, ha, ht i j, (abs_le.mp (remainders hs hc hg hf i j).1).2,
      mul_le_mul_of_nonneg_left (hg.mixed i j hij) hv.le]
  · linarith only [hb, ha, ht i j, (abs_le.mp (remainders hs hc hg hf i j).2).1,
      mul_le_mul_of_nonneg_left (hg.quotient i j hij) hv.le,show 0 ≤ K*C*A by positivity]

end Control
end CasseseChecks.Seed
