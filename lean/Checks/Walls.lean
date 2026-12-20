module

public import Checks.Rotations
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Determinant penalties for gaps 1, 2, 3, 11 and 12 (one-based). We
parametrize the gap by `[0,1]`, which includes gaps of zero length. -/

@[expose] public section

open Set

namespace CasseseChecks.Seed

def Tied (s : Spectrum) : Prop :=
  s 0 = s 1 ∧ s 1 = s 2 ∧ s 2 = s 3 ∧ s 10 = s 11 ∧ s 11 = s 12

noncomputable def atGap (j : Fin 13) (s : Spectrum) (x : ℝ) :=
  |∏ i, (s j.succ + x * (s j.castSucc - s j.succ) - s i)|

noncomputable def gap (j : Fin 13) (s : Spectrum) := sSup (atGap j s '' Icc 0 1)

noncomputable def walls (l : ℕ) (s : Spectrum) :=
  ∑ j ∈ ({0, 1, 2, 10, 11} : Finset (Fin 13)), (gap j s)^l

theorem walls_cont (l : ℕ) : Continuous (walls l) := by
  have he (j : Fin 13) : Continuous (gap j) :=
    isCompact_Icc.continuous_sSup (f := atGap j) (by
      change Continuous (fun z : Spectrum × ℝ => atGap j z.1 z.2)
      unfold atGap; fun_prop)
  exact continuous_finsetSum _ (fun j _ => (he j).pow l)

theorem walls_shift (l : ℕ) (a : ℝ) (s : Spectrum) : walls l (fun i => a+s i) = walls l s := by
  have he (j : Fin 13) : atGap j (fun i => a+s i) = atGap j s := by
    funext x
    simp only [atGap, add_sub_add_left_eq_sub, add_assoc]
  simp only [walls, gap, he]

private theorem gap_scale (j : Fin 13) (t : ℝ) (ht : 0 ≤ t) (s : Spectrum) :
    gap j (t • s) = t^14 * gap j s := by
  have he (x : ℝ) : atGap j (t • s) x = t^14 * atGap j s x := by
    have hid (i : Fin 14) : (t • s) j.succ + x * ((t • s) j.castSucc - (t • s) j.succ) -
        (t • s) i = t * (s j.succ + x * (s j.castSucc - s j.succ) - s i) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [atGap, hid, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg ht 14)]
  have best (v : Spectrum) := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (f := atGap j v) (by unfold atGap; fun_prop)
  obtain ⟨x,hx,h₁,h₂⟩ := best (t • s)
  obtain ⟨y,hy,h₃,h₄⟩ := best s
  rw [gap, h₁, gap, h₃, ← he]
  exact le_antisymm (by rw [he, he]; exact mul_le_mul_of_nonneg_left (h₄ x hx) (pow_nonneg ht _))
    (h₂ y hy)

theorem walls_scale (l : ℕ) (t : ℝ) (ht : 0 ≤ t) (s : Spectrum) :
    walls l (t • s) = t^(14*l) * walls l s := by
  simp only [walls, gap_scale _ t ht, mul_pow, pow_mul, Finset.mul_sum]

private theorem gap_zero (j : Fin 13) (s : Spectrum) (hj : s j.castSucc = s j.succ) :
    gap j s = 0 := by
  have he (x : ℝ) : atGap j s x = 0 := by
    simp only [atGap, hj, sub_self, mul_zero, add_zero, abs_eq_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j.succ) (sub_self _)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_sSup_image_eq
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (f := atGap j s) (by unfold atGap; fun_prop)
  exact hx.trans (he x)

theorem walls_zero {l : ℕ} (hl : 0 < l) (s : Spectrum) (h : Tied s) : walls l s = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [gap_zero j s ?_, zero_pow hl.ne']
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

end CasseseChecks.Seed
