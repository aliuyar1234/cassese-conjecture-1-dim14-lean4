module

public import Checks.FreeSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuous lower form. The only constant not fixed yet is a bound
`-K` on the cross-block quotients. This constant does not affect the
free directions, and the within-block coefficient stays exactly `2D`. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Core

variable {p : Node} {w : Spectrum} {l : ℕ} {i j : Fin 14}

noncomputable def inside (i j : Fin 14) : ℝ := if i ≠ j ∧ Together i j then 2 else 0
noncomputable def outside (K : ℝ) (i j : Fin 14) := if Cross i j then -K else 0
noncomputable def row (z : ℝ) (i j : Fin 14) := if j = 13 then (if i ∈ B then z else 0) else 0
noncomputable def grid (l : ℕ) (K : ℝ) (p : Node) (i j : Fin 14) :=
  row (-0.002*t p^(l-1)) i j + row (-0.002*t p^(l-1)) j i + outside K i j
noncomputable def table (l : ℕ) (K D : ℝ) (p : Node) (i j : Fin 14) :=
  grid l K p i j + D * inside i j
noncomputable def weight (w : Spectrum) := 2*scatter w + form inside w
noncomputable def body (l : ℕ) (K : ℝ) (p : Node) (w : Spectrum) :=
  bil p.2 (base l p) w w + form (grid l K p) w
noncomputable def lowerForm (l : ℕ) (K D : ℝ) (p : Node) (w : Spectrum) :=
  bil p.2 (branch l D p) w w + form (table l K D p) w

theorem inside_nn (hw : Simplex w) (i j : Fin 14) : 0 ≤ inside i j * w i * w j := by
  have := hw.1 i
  have := hw.1 j
  unfold inside; split <;> positivity

theorem weight_nn (hw : Simplex w) : 0 ≤ weight w := by
  exact add_nonneg (by unfold scatter; positivity)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => inside_nn hw i j)

theorem unblocked (hw : Simplex w) (h : weight w = 0) : Unblocked w := by
  have hi (i) : 0 ≤ ∑ j, inside i j * w i * w j := sum_nonneg fun j _ => inside_nn hw i j
  have hs : 0 ≤ scatter w := by unfold scatter; positivity
  obtain ⟨he,hf⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (by norm_num) hs)
    (sum_nonneg fun i _ => hi i)).mp h
  have he' : scatter w = 0 := by linarith only [he]
  obtain ⟨hu,hb⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp
    (show (∑ i ∈ topBlock, (w i-high w)^2) + ∑ i ∈ botBlock, (w i-low w)^2 = 0 from he')
  have ht (i) (hi : i ∈ topBlock) : w i = high w := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hu i hi))
  have hl (i) (hi : i ∈ botBlock) : w i = low w := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hb i hi))
  have hz (i j) := (sum_eq_zero_iff_of_nonneg (fun j _ => inside_nn hw i j)).mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => hi i)).mp hf i (mem_univ _)) j (mem_univ _)
  have hh := hz 0 1
  have hk := hz 10 11
  rw [show inside 0 1 = 2 by rw [inside,ite_eq_left (by decide)],ht 0 (by decide),ht 1 (by decide)] at hh
  rw [show inside 10 11 = 2 by rw [inside,ite_eq_left (by decide)],hl 10 (by decide),hl 11 (by decide)] at hk
  intro i hn
  rcases blocks i with h₁|h₁|h₁|h₁
  · rw [ht i h₁]; nlinarith only [hh]
  · exact False.elim (hn (.inl h₁))
  · rw [hl i h₁]; nlinarith only [hk]
  · exact False.elim (hn (.inr h₁))

theorem row_form (z : ℝ) (w : Spectrum) : form (row z) w = z * (∑ i ∈ B, w i)*w 13 := by
  have he : univ.filter (fun i => i ∈ B) = B := by ext; simp
  simp only [form,row,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [← sum_filter,he,mul_sum,sum_mul]

theorem grid_free (h : Unblocked w) (l : ℕ) (K : ℝ) (p : Node) :
    form (grid l K p) w = 2*(-0.002*t p^(l-1))*(∑ i ∈ B, w i)*w 13 := by
  have hz : form (outside K) w = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : Free i
    · by_cases hj : Free j
      · have hn : ¬ Cross i j := fun hh => hh.2 ⟨hi,hj⟩
        simp [outside,hn]
      · rw [h j hj,mul_zero]
    · rw [h i hi,mul_zero,zero_mul]
  have he (z) : form (fun i j => row z j i) w = form (row z) w := by
    unfold form; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold grid; rw [form_add,form_add,hz,he,row_form]; ring

theorem body_strict (hp : Box p) (hl : 4 ≤ l) (hw : Simplex w) (h : weight w = 0) (K : ℝ) :
    0 < body l K p w := by
  have hu := unblocked hw h
  rw [body,grid_free hu]; exact free_strict hp hl hw hu

theorem lower_tied (hp : Box p) (hx : Tied p.2) (l : ℕ) (K D : ℝ) (w : Spectrum) :
    lowerForm l K D p w = body l K p w + D * weight w := by
  unfold lowerForm table body weight
  rw [branch_bil hp hx,form_add,form_scale]; ring

theorem table_symm (l : ℕ) (K D : ℝ) (p : Node) (i j : Fin 14) :
    table l K D p i j = table l K D p j i := by
  have he : Together i j ↔ Together j i := or_congr and_comm and_comm
  have hf : Cross i j ↔ Cross j i := and_congr (not_congr he) (not_congr and_comm)
  simp only [table,grid,inside,outside,he,hf,show i ≠ j ↔ j ≠ i from ne_comm]
  ring

theorem table_diag (l : ℕ) (K D : ℝ) (p : Node) (i : Fin 14) : table l K D p i i = 0 := by
  have h : ¬ Cross i i := by revert i; decide
  have hr (z) : row z i i = 0 := by
    by_cases hi : i = 13 <;> simp [row,hi,show (13:Fin 14) ∉ B by decide]
  simp [table,grid,inside,outside,hr,h]

theorem table_inside (h : i < j) (ht : Together i j) (l : ℕ) (K D : ℝ) (p : Node) :
    table l K D p i j = 2*D := by
  have hn : ¬ Cross i j := fun hc => hc.1 ht
  have hi : i ≠ 13 := by omega
  have hj : j ≠ 13 := by revert i j; decide
  simp [table,grid,row,inside,outside,hi,hj,hn,h.ne,ht,mul_comm]

theorem table_cross (hc : Cross i j) (l : ℕ) (K D : ℝ) (p : Node) : table l K D p i j = -K := by
  have hr (i j) (h : ¬ (Free i ∧ Free j)) (z) : row z i j = 0 := by
    unfold row; split
    · rename_i hj
      exact ite_eq_right (fun hi => h ⟨.inl hi,.inr hj⟩)
    · rfl
  simp [table,grid,inside,outside,hc,hr i j hc.2,hr j i (fun h => hc.2 h.symm)]

theorem table_middle (hi : i ∈ B) (hj : j ∈ B) (l : ℕ) (K D : ℝ) (p : Node) :
    table l K D p i j = 0 := by
  have ht : ¬ Together i j := by revert i j; decide
  have hc : ¬ Cross i j := fun h => h.2 ⟨.inl hi,.inl hj⟩
  simp [table,grid,inside,outside,row,(B_info hi).2.2,(B_info hj).2.2,ht,hc]

theorem table_last (hi : i ∈ B) (l : ℕ) (K D : ℝ) (p : Node) :
    table l K D p i 13 = -0.002*t p^(l-1) := by
  have ht : ¬ Together i 13 := by revert i; decide
  have hc : ¬ Cross i 13 := fun h => h.2 ⟨.inl hi,.inr rfl⟩
  simp [table,grid,inside,outside,row,(B_info hi).2.2,hi,ht,hc]

end CasseseChecks.Seed.Core
