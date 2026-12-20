module

public import Checks.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Jumps at ties between the blocks. All projections in this calculation
are labelled; no derivatives of sorted coordinates are taken at a tie. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Core

open LiftData Jet

abbrev Free (i : Fin 14) := i ∈ B ∨ i = 13
abbrev Together (i j : Fin 14) := i ∈ topBlock ∧ j ∈ topBlock ∨ i ∈ botBlock ∧ j ∈ botBlock
abbrev Cross (i j : Fin 14) := ¬ Together i j ∧ ¬ (Free i ∧ Free j)

variable {x : Spectrum} {p : Node} {l : ℕ} {i j : Fin 14}

theorem top_info (hi : i ∈ topBlock) : i ∉ botBlock ∧ i ∉ B ∧ i ≠ 13 := by revert i; decide
theorem bot_info (hi : i ∈ botBlock) : i ∉ topBlock ∧ i ∉ B ∧ i ≠ 13 := by revert i; decide
theorem B_info (hi : i ∈ B) : i ∉ topBlock ∧ i ∉ botBlock ∧ i ≠ 13 := by revert i; decide

theorem cross_cases (h : i < j) (hc : Cross i j) :
    (i ∈ topBlock ∧ Free j) ∨ (i ∈ topBlock ∧ j ∈ botBlock) ∨
    (i ∈ B ∧ j ∈ botBlock) ∨ (i ∈ botBlock ∧ j = 13) := by
  revert i j; decide

theorem top_sum (w : Spectrum) : ∑ i ∈ topBlock, w i = 4*high w := by
  norm_num [topBlock,high]; ring

theorem bot_sum (w : Spectrum) : ∑ i ∈ botBlock, w i = 3*low w := by
  norm_num [botBlock,low]; ring

theorem high_basis (i : Fin 14) : 4 * high (basis i) = if i ∈ topBlock then 1 else 0 := by
  rw [← top_sum]; simp [basis,Pi.single_apply]

theorem low_basis (i : Fin 14) : 3 * low (basis i) = if i ∈ botBlock then 1 else 0 := by
  rw [← bot_sum]; simp [basis,Pi.single_apply]

theorem base_slots (hp : Box p) (hl : 2 ≤ l) (i : Fin 14) :
    first p.2 (base l p) i = upper l p * (if i ∈ topBlock then 1 else 0) +
      lower l p * (if i ∈ botBlock then 1 else 0) + (if i ∈ B then m l p i else 0) -
      H l p * basis i 13 := by
  let w := basis i
  have he : ∑ j ∈ B, m l p j * w j = if i ∈ B then m l p i else 0 := by
    simp [w,basis,Pi.single_apply,mul_ite]
  change lin p.2 (base l p) w = _
  rw [base_first hp hl,← he,← high_basis,← low_basis]
  have hs : ∑ j ∈ B, m l p j * L p.2 w j = (∑ j ∈ B, m l p j * w j) -
      (∑ j ∈ B, (1+p.2 j)*m l p j)*high w/2 + (∑ j ∈ B, (p.2 j-1)*m l p j)*low w/2 := by
    rw [sum_mul,sum_div,sum_mul,sum_div,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    unfold L mid; change _ * (_ - _ - _ * ((high w-low w)/2)) = _; ring
  rw [hs,upper,lower,T,show spread w = (high w-low w)/2 from rfl]
  unfold w; ring

theorem base_upper (hp : Box p) (hl : 2 ≤ l) (hi : i ∈ topBlock) :
    first p.2 (base l p) i = upper l p := by
  obtain ⟨h₁,h₂,h₃⟩ := top_info hi
  simp [base_slots hp hl,hi,h₁,h₂,basis,Ne.symm h₃]

theorem base_lower (hp : Box p) (hl : 2 ≤ l) (hi : i ∈ botBlock) :
    first p.2 (base l p) i = lower l p := by
  obtain ⟨h₁,h₂,h₃⟩ := bot_info hi
  simp [base_slots hp hl,hi,h₁,h₂,basis,Ne.symm h₃]

theorem base_middle (hp : Box p) (hl : 2 ≤ l) (hi : i ∈ B) :
    first p.2 (base l p) i = m l p i := by
  obtain ⟨h₁,h₂,h₃⟩ := B_info hi
  simp [base_slots hp hl,hi,h₁,h₂,basis,Ne.symm h₃]

theorem base_last (hp : Box p) (hl : 2 ≤ l) : first p.2 (base l p) 13 = -H l p := by
  norm_num [base_slots hp hl,topBlock,botBlock,B,basis]

theorem tied_top (hx : Tied x) (hi : i ∈ topBlock) : x i = high x := by
  rcases hx with ⟨h₁,h₂,h₃,_,_⟩
  simp only [topBlock,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> unfold high <;> linarith

theorem tied_bot (hx : Tied x) (hi : i ∈ botBlock) : x i = low x := by
  rcases hx with ⟨_,_,_,h₁,h₂⟩
  simp only [botBlock,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> unfold low <;> linarith

theorem collision (hp : Box p) (hx : Tied p.2) (hl : 100 ≤ l) (h : i < j)
    (hc : Cross i j) (he : sep p i j = 0) : 0 < jump p (base l p) i j := by
  have hl' : 2 ≤ l := by omega
  have hu (i) (hi : i ∈ topBlock) := (tied_top hx hi).trans hp.top
  have hb (i) (hi : i ∈ botBlock) := (tied_bot hx hi).trans hp.bot
  unfold jump
  rcases cross_cases h hc with ⟨hi,hj|rfl⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,rfl⟩
  · simp [sep,factor,(top_info hi).2.2,(B_info hj).2.2,hu i hi] at he
    have he' : |p.2 j| = 1 := by rw [show p.2 j = 1 by linarith,abs_one]
    simpa [factor,(top_info hi).2.2,(B_info hj).2.2,base_upper hp hl' hi,base_middle hp hl' hj]
      using sub_pos.mpr (at_edge hp hl hj he').2
  · simp [sep,factor,(top_info hi).2.2,hu i hi,hp.last] at he
    linarith only [he,hp.left]
  · norm_num [sep,factor,(top_info hi).2.2,(bot_info hj).2.2,hu i hi,hb j hj] at he
  · simp [sep,factor,(B_info hi).2.2,(bot_info hj).2.2,hb j hj] at he
    have he' : |p.2 i| = 1 := by rw [show p.2 i = -1 by linarith,abs_neg,abs_one]
    simpa [factor,(B_info hi).2.2,(bot_info hj).2.2,base_middle hp hl' hi,base_lower hp hl' hj]
      using sub_pos.mpr (at_edge hp hl hi he').1
  · simp [sep,factor,(bot_info hi).2.2,hb i hi,hp.last] at he
    have hw : p.1 = 1 := by linarith only [he]
    simpa [factor,(bot_info hi).2.2,base_lower hp hl' hi,base_last hp hl'] using
      sub_pos.mpr (at_last hp hl hw)

end CasseseChecks.Seed.Core
