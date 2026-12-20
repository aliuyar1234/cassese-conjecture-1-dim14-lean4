module

public import Checks.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the null set of the block penalty, absorb the entire mixed
derivative, including the lower bound for the last divided differences. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Core

open LiftData

def Unblocked (w : Spectrum) : Prop := ∀ i, ¬ Free i → w i = 0
noncomputable def N (w : Spectrum) := ∑ i ∈ B, w i ^ 2

variable {p : Node} {w : Spectrum} {l : ℕ}

theorem unblocked_means (h : Unblocked w) : high w = 0 ∧ low w = 0 := by
  have hu : ∑ i ∈ topBlock, w i = 0 := sum_eq_zero fun i hi =>
    h i (by revert i; decide)
  have hb : ∑ i ∈ botBlock, w i = 0 := sum_eq_zero fun i hi =>
    h i (by revert i; decide)
  rw [top_sum] at hu
  rw [bot_sum] at hb
  constructor <;> linarith

theorem N_nn (w : Spectrum) : 0 ≤ N w := sum_nonneg fun _ _ => sq_nonneg _

theorem N_pos (hw : Simplex w) (h : Unblocked w) : 0 < N w ∨ 0 < w 13 ^ 2 := by
  by_contra! hn
  have he (i) : w i = 0 := by
    by_cases hi : Free i
    · rcases hi with hi|rfl
      · exact sq_eq_zero_iff.mp (le_antisymm
          ((single_le_sum (f := fun i => w i ^ 2) (fun _ _ => sq_nonneg _) hi).trans hn.1)
          (sq_nonneg _))
      · exact sq_eq_zero_iff.mp (le_antisymm hn.2 (sq_nonneg _))
    · exact h i hi
  simpa [he] using hw.2

theorem block_sum_le (w : Spectrum) : ∑ i ∈ B, w i ≤ Real.sqrt 6 * Real.sqrt (N w) := by
  have hs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,show B.card = 6 by decide,Nat.cast_ofNat,
    mul_one] at hs
  have he := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6)] at he
  exact (le_abs_self _).trans he

theorem absorb (hl : 4 ≤ l) (ht : 0 ≤ t p) (hw : Simplex w) :
    4/1000 * ((l:ℝ)+1) * t p^(l-1)*(∑ i ∈ B, w i)*w 13 ≤
    1/1000*t p^l*N w + l*((l:ℝ)-1)*t p^(l-2)*(w 13)^2/2 := by
  have ha := free_absorption (l-2) (by omega) (t p) (Real.sqrt (N w)) (w 13) ht
    (Real.sqrt_nonneg _) (hw.1 _)
  rw [show l-2+1 = l-1 by omega,show l-2+2 = l by omega,Real.sq_sqrt (N_nn w),
    Nat.cast_sub (by omega : 2 ≤ l),Nat.cast_ofNat] at ha
  have hy := hw.1 13
  have he := mul_le_mul_of_nonneg_left (block_sum_le w)
    (show 0 ≤ 4/1000 * ((l:ℝ)+1) * t p^(l-1)*w 13 by positivity)
  linarith only [ha,he]

theorem diagonal_bounds (hp : Box p) (hw : Simplex w) (hu : high w = 0) (hb : low w = 0) :
    N w / 200 ≤ F p.2 w ∧ C w = N w / 1000 ∧ slopeC p.2 w ≤ 2/1000 * ∑ i ∈ B, w i := by
  have hr : spread w = 0 := by change (high _-low _)/2 = _; rw [hu,hb]; norm_num
  have hm : mid w = 0 := by rw [mid,hu,hb]; norm_num
  simp only [F,C,Q,hr,hm,L,slopeC,N,sub_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [sum_div]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_nonneg (α_bound p.2 hi).1 (sq_nonneg (w i))]
  · rw [← mul_sum]; ring
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (cube hp hi)).2 (hw.1 i)]

theorem residual (hp : Box p) (hl : 4 ≤ l) (hw : Simplex w) (h : Unblocked w) :
    0 < (p.1^l/100 + t p^l/1000)*N w +
      (2*p.1^(l-2) + l*((l:ℝ)-1)*t p^(l-2)/2)*(w 13)^2 := by
  have hx : (4:ℝ) ≤ l := by exact_mod_cast hl
  have hn := N_nn w
  have h₁ : 0 < p.1^l/100 + t p^l/1000 := by
    linarith only [sum_pos_pow hp l,pow_nonneg hp.left l]
  have h₂ : 0 < 2*p.1^(l-2) + l*((l:ℝ)-1)*t p^(l-2)/2 := by
    have he : 2 ≤ (l:ℝ)*((l:ℝ)-1) := by nlinarith only [hx]
    linarith only [sum_pos_pow hp (l-2),pow_nonneg hp.left (l-2),
      mul_le_mul_of_nonneg_right he (pow_nonneg (t_nonneg hp) (l-2))]
  rcases N_pos hw h with h'|h' <;> positivity

theorem free_strict (hp : Box p) (hl : 4 ≤ l) (hw : Simplex w) (h : Unblocked w) :
    0 < bil p.2 (base l p) w w + 2*(-0.002*t p^(l-1))*(∑ i ∈ B, w i)*w 13 := by
  obtain ⟨hu,hb⟩ := unblocked_means h
  obtain ⟨hF,hC,hS⟩ := diagonal_bounds hp hw hu hb
  have ht := t_nonneg hp
  have hy := hw.1 13
  have hx : (4:ℝ) ≤ l := by exact_mod_cast hl
  have hx' : 0 ≤ (l:ℝ)-1 := by linarith
  rw [base_free hp (by omega) hu hb,hC]
  linarith only [residual hp hl hw h,absorb hl ht hw,mul_le_mul_of_nonneg_left hF (pow_nonneg hp.left l),
    mul_le_mul_of_nonneg_left (C_bounds hp).1
      (show 0 ≤ l*((l:ℝ)-1)*t p^(l-2)*(w 13)^2 by positivity),
    mul_le_mul_of_nonneg_left hS (show 0 ≤ (l:ℝ)*t p^(l-1)*w 13 by positivity)]

end CasseseChecks.Seed.Core
