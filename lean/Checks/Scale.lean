module

public import Checks.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scale `d` and the competing branch's offset `Z`. We center the
entries at the largest one first: the sum of squared deviations is then
`∑ tᵢ² - (∑ tᵢ)²/14`, where `tᵢ = λ₁ - λᵢ`. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed

open LiftData

noncomputable def down (s : Spectrum) (i : Fin 14) := s 0 - s i
noncomputable def total (s : Spectrum) := ∑ i, down s i
noncomputable def deviation (s : Spectrum) :=
  Real.sqrt (((∑ i, down s i ^ 2) - (total s)^2/14) / 182)
noncomputable def d (s : Spectrum) := s 0 - total s / 14 + deviation s
noncomputable def offset (l : ℕ) (s : Spectrum) := ∑ i, (13 * max (s i - d s) 0)^(14*l)

theorem d_cont : Continuous d := by unfold d deviation total down; fun_prop

theorem d_one : d 1 = 1 := by simp [d, deviation, total, down]

theorem offset_cont (l : ℕ) : Continuous (offset l) := by
  have hd := d_cont
  unfold offset
  fun_prop

theorem d_shift (a : ℝ) (s : Spectrum) : d (fun i => a + s i) = a + d s := by
  have ht : down (fun i => a + s i) = down s := by ext; simp [down]
  simp only [d, deviation, total, ht]
  ring

theorem offset_shift (l : ℕ) (a : ℝ) (s : Spectrum) : offset l (fun i => a+s i) = offset l s := by
  simp only [offset, d_shift, add_sub_add_left_eq_sub]

theorem d_scale (t : ℝ) (ht : 0 ≤ t) (s : Spectrum) : d (t • s) = t * d s := by
  have ht' (i) : down (t • s) i = t * down s i := by simp [down, mul_sub]
  have he : total (t • s) = t * total s := by simp only [total, ht', mul_sum]
  have hv : deviation (t • s) = t * deviation s := by
    simp only [deviation, he, ht', mul_pow, ← mul_sum]
    rw [show (t^2 * (∑ i, down s i ^ 2) - t^2 * total s ^ 2 / 14) / 182 =
      t^2 * (((∑ i, down s i ^ 2) - total s ^ 2 / 14) / 182) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  simp only [d, he, hv, Pi.smul_apply, smul_eq_mul]
  ring

theorem offset_scale (l : ℕ) (t : ℝ) (ht : 0 ≤ t) (s : Spectrum) :
    offset l (t • s) = t^(14*l) * offset l s := by
  simp only [offset, d_scale t ht, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he := mul_max_of_nonneg (s i - d s) 0 ht
  rw [mul_zero] at he
  rw [← mul_sub, ← he, mul_left_comm, mul_pow]

theorem offset_nonneg (l : ℕ) (s : Spectrum) : 0 ≤ offset l s := by
  apply sum_nonneg
  intro i _
  exact pow_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) _

/-- One term of `Z` already pays at least `r^k`, independently of slot 14. -/
theorem offset_bound (l : ℕ) (s : Spectrum) (hs : Antitone s) :
    spread s ^ (14*l) ≤ offset l s := by
  have hr : 0 ≤ spread s := by
    unfold spread
    linarith only [hs (show (0 : Fin 14) ≤ 3 by decide), hs (show (1 : Fin 14) ≤ 3 by decide),
      hs (show (2 : Fin 14) ≤ 3 by decide), hs (show (3 : Fin 14) ≤ 10 by decide),
      hs (show (10 : Fin 14) ≤ 11 by decide), hs (show (10 : Fin 14) ≤ 12 by decide)]
  have ht (i : Fin 14) : 0 ≤ down s i := sub_nonneg.mpr (hs (Fin.zero_le _))
  have hlow : 2*spread s ≤ down s 12 := by
    unfold spread down
    linarith only [hs (show (0 : Fin 14) ≤ 1 by decide), hs (show (0 : Fin 14) ≤ 2 by decide),
      hs (show (0 : Fin 14) ≤ 3 by decide), hs (show (10 : Fin 14) ≤ 12 by decide),
      hs (show (11 : Fin 14) ≤ 12 by decide)]
  have hpair : down s 12 + down s 13 ≤ total s := by
    have h := sum_le_sum_of_subset_of_nonneg (f := down s)
      (subset_univ ({12,13} : Finset (Fin 14))) (fun i _ _ => ht i)
    simpa [total] using h
  have hmain : spread s ≤ 13 * max (s 0 - d s) 0 := by
    rcases hr.eq_or_lt with hr' | hr'
    · rw [← hr']; exact mul_nonneg (by norm_num) (le_max_right _ _)
    have hT : 0 < total s := by linarith [ht 13]
    have hsq : ∑ i, (down s i)^2 ≤ down s 13 * total s := by
      rw [total, mul_sum]
      apply sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hs (show i ≤ 13 by omega)) _) (ht i)
    have hv : deviation s ≤ total s/14 - spread s/13 := by
      have h := mul_le_mul_of_nonneg_left (show down s 13 ≤ total s - 2*spread s by linarith) hT.le
      exact Real.sqrt_le_iff.mpr ⟨by linarith [ht 13], by linarith only [h, hsq, sq_nonneg (spread s)]⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 13))
    unfold d
    linarith only [hv]
  refine (pow_le_pow_left₀ hr hmain (14*l)).trans ?_
  exact single_le_sum (f := fun i => (13 * max (s i - d s) 0)^(14*l))
    (fun i _ => pow_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) _) (mem_univ 0)

end CasseseChecks.Seed
