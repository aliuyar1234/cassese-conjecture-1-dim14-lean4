module

public import Checks.Neighborhood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with the actual divided differences at simple sites. -/

@[expose] public section

namespace CasseseChecks.Seed.Core

open Wall

variable {l : ℕ} {K D : ℝ} {p : Node} {i j : Fin 14}

theorem inside_jump (hp : Box p) (hl : 2 ≤ l) (ht : Together i j) (D : ℝ) :
    jump p (branch l D p) i j = 2*D*sep p i j := by
  have he : jump p (base l p) i j = 0 := by
    rcases ht with ⟨hi,hj⟩|⟨hi,hj⟩
    · simp [jump,factor,(top_info hi).2.2,(top_info hj).2.2,base_upper hp hl hi,base_upper hp hl hj]
    · simp [jump,factor,(bot_info hi).2.2,(bot_info hj).2.2,base_lower hp hl hi,base_lower hp hl hj]
  rw [branch_jump,he,penalty_inside hp l ht]; ring

theorem middle_jump (hp : Box p) (hl : 2 ≤ l) (h : i < j) (hi : i ∈ B) (hj : j ∈ B) (D : ℝ) :
    0 ≤ jump p (branch l D p) i j := by
  rw [branch_jump]
  simp [jump,factor,(B_info hi).2.2,(B_info hj).2.2,base_middle hp hl hi,base_middle hp hl hj,
    penalty_middle hp l hi,penalty_middle hp l hj]
  exact m_mono hp l (hp.ordered h.le (B_info hj).2.2)

theorem last_jump (hp : Box p) (hl : 100 ≤ l) (hi : i ∈ B) (hD : 0 ≤ D) :
    -0.002*t p^(l-1) * sep p i 13 ≤ jump p (branch l D p) i 13 := by
  have hl' : 2 ≤ l := by omega
  rw [branch_jump]
  simp only [jump,factor,(B_info hi).2.2,ite_false,ite_true,base_middle hp hl' hi,base_last hp hl',
    penalty_middle hp l hi,penalty_last hp l,mul_neg,sub_neg_eq_add,one_mul,zero_add]
  have := hp.left
  have : 0 ≤ scatter p.2 := by unfold scatter; positivity
  exact le_add_of_le_of_nonneg (m_last hp hl hi) (by positivity)

theorem ordered_bound (hp : Box p) (hl : 100 ≤ l) (hD : 0 ≤ D) (hK : Jumps l K D p)
    (h : i < j) (hs : 0 < sep p i j) : table l K D p i j ≤ quot p (branch l D p) i j := by
  rw [quot,le_div_iff₀ hs]
  by_cases ht : Together i j
  · rw [table_inside h ht,inside_jump hp (by omega) ht]
  by_cases hf : Free i ∧ Free j
  · have hi : i ∈ B := hf.1.resolve_right (by omega)
    rcases hf.2 with hj|rfl
    · rw [table_middle hi hj,zero_mul]; exact middle_jump hp (by omega) h hi hj D
    · rw [table_last hi]; exact last_jump hp hl hi hD
  have hc : Cross i j := ⟨ht,hf⟩
  rw [table_cross hc]; linarith only [hK i j h hc]

theorem table_bound {s : Spectrum} (hs : Site s) (hl : 100 ≤ l) (hD : 0 ≤ D)
    (hK : Jumps l K D (node s)) (i j : Fin 14) :
    table l K D (node s) i j ≤ quot (node s) (branch l D (node s)) i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact ordered_bound hs.box hl hD hK h (hs.strict h)
  · rw [table_diag,quot_diag]
  · rw [table_symm,quot_symm]; exact ordered_bound hs.box hl hD hK h (hs.strict h)

theorem model (hl : 100 ≤ l) : ∃ D > (0:ℝ), ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∃ a > (0:ℝ),
    ∀ s, Site s → |raw l D s| ≤ unitSize l s * B ∧
      (totalPeak l (node s) ≤ δ → Model l s B a (raw l D)) := by
  obtain ⟨K,hK⟩ := cross_bound hl
  obtain ⟨D,hD,δ,hδ,a,ha,h₁⟩ := lower_near (show 4 ≤ l by omega) K
  obtain ⟨ε,hε,h₂⟩ := jumps_near hK D
  obtain ⟨A,hA,h₃⟩ := family_limits compact_box continuous_id (branch_diff l D)
  obtain ⟨B,hB,h₄⟩ := uniform_bound compact_box
    (f := fun ij : Fin 14 × Fin 14 => fun p => table l K D p ij.1 ij.2)
    (fun _ => table_cont ..)
  refine ⟨D,hD,min δ ε,lt_min hδ hε,A+B,by positivity,a,ha,fun s hs => ?_⟩
  have hc := contact hs (show 2 ≤ l by omega) D
  have hb := (h₃ (node s) hs.box).raise (le_add_of_nonneg_right hB.le)
  refine ⟨?_,fun ht => ⟨_,⟨hb,?_,?_⟩,hc⟩⟩
  · rw [← hc.value,abs_mul,abs_of_pos (hs.size_pos _)]
    exact mul_le_mul_of_nonneg_left hb.val (hs.size_pos _).le
  · intro i j
    have hu := (abs_le.mp (h₄ (node s) hs.box (i,j))).1
    exact (neg_le_neg (le_add_of_nonneg_left hA.le)).trans (hu.trans
      (table_bound hs hl hD.le (h₂ _ hs.box (ht.trans (min_le_right ..))) i j))
  · intro w hw
    exact (h₁ _ hs.box (ht.trans (min_le_left ..)) w hw).trans
      (add_le_add_right (form_mono hw.1
        (table_bound hs hl hD.le (h₂ _ hs.box (ht.trans (min_le_right ..))))) _)

end CasseseChecks.Seed.Core
