module

public import Checks.Activity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower bounds for the two weighted squares at each active choice of
products. The signed last index needs an estimate linear in `s i + s j`. -/

@[expose] public section

open Finset

namespace CasseseChecks.Shape

noncomputable def margin (s : Spectrum) := width s / 524288

def Small (s : Spectrum) (a : ℝ) : Prop :=
  2048*(slots.card:ℝ)^2*|a| ≤ width s / 65536

noncomputable def weighted (s : Spectrum) (μ : Indices → ℝ) (i j : Fin 14) (I : Indices) :=
  (μ I + μ (exchange i j I)) * (mass s I + mass s (exchange i j I))

structure Reserve (s : Spectrum) (μ : Indices → ℝ) : Prop where
  first : ∀ I J, 0 ≤ (μ I - μ J)*(mass s I - mass s J)
  second : ∀ i j, i ≠ j → 4*margin s*(s i+s j) ≤ ∑ I ∈ across i j, weighted s μ i j I

variable {s : Spectrum} {p : ℝ} {μ : Indices → ℝ}

private theorem margin_le (hc : Cap s) (i j : Fin 14) :
    4*margin s*(s i+s j) ≤ width s / 65536 := by
  unfold margin
  linarith only [mul_le_mul_of_nonneg_left (show s i+s j ≤ 2 by linarith [hc.le i, hc.le j])
    hc.width_bounds.1]

private theorem all_large (hs : Chamber s) (hc : Cap s) {i j : Fin 14} (h : i ≠ j)
    (hb : ∀ I ∈ across i j, 4*margin s*(s i+s j) ≤ weighted s μ i j I) :
    4*margin s*(s i+s j) ≤ ∑ I ∈ across i j, weighted s μ i j I := by
  obtain ⟨I,hi⟩ := across_nonempty h
  have hn : 0 ≤ 4*margin s*(s i+s j) := mul_nonneg
    (mul_nonneg (by norm_num) (div_nonneg hc.width_bounds.1 (by norm_num))) (hs.sum_pos h).le
  exact (hb I hi).trans (single_le_sum (fun J hj => hn.trans (hb J hj)) hi)

private theorem positive_mass (ht : Tube s) (hz : 0 ≤ s 13) {I : Indices} (hi : I ∈ slots) :
    1/2 ≤ mass s I := by
  rw [← mass_choice s (without_choice I)]
  apply (positive_part ht hi).le.trans
  exact le_add_of_nonneg_right (prod_nonneg fun i _ => by
    by_cases h : i = 13
    · exact h.symm ▸ hz
    · exact ht.sign i h)

theorem positive_reserve (hs : Chamber s) (ht : Tube s) (hz : 0 ≤ s 13)
    (ha : 1 < alpha p) (ha' : alpha p ≤ 5/4) : Reserve s (slopes p s (takeLarger s)) := by
  have h₁ (I : Indices) (hi : I ∈ slots) : 1/512 ≤ slopes p s (takeLarger s) I := by
    let x := part s (takeLarger s I)
    let y := part s (takeLarger s I)ᶜ
    have hpos : 0 ≤ x := prod_nonneg fun i _ => by
      by_cases h : i = 13
      · exact h.symm ▸ hz
      · exact ht.sign i h
    have hy : |y| ≤ |x| := (chosen hs I).2
    have hxy : 1/2 ≤ x+y := (positive_mass ht hz hi).trans_eq
      (mass_choice _ (takeLarger_choice s I)).symm
    rw [abs_of_nonneg hpos] at hy
    exact (sigma_bounds _ x ha ha' (by linarith [le_abs_self y])
      ((le_abs_self _).trans (ht.part_le _))).1
  refine ⟨fun I J => (selected_squares hs ha (by linarith) I J).1, fun i j h => ?_⟩
  refine all_large hs ht.toCap h (fun I hi => ?_)
  have hI := (mem_filter.mp hi).1
  have hJ := (mem_filter.mp (exchange_mem _ _ _ hi)).1
  have hw := add_le_add (h₁ _ hI) (h₁ _ hJ)
  have hz' := add_le_add (positive_mass ht hz hI) (positive_mass ht hz hJ)
  apply (margin_le ht.toCap i j).trans
  exact le_trans (by linarith [ht.width_bounds.2]) (mul_le_mul hw hz' (by norm_num) (by linarith))

private theorem last_pair (hs : Chamber s) (ht : Tube s) {i j : Fin 14} (h : i ≠ j)
    (hlast : i = 13 ∨ j = 13) (hw : ∀ I ∈ slots, 1/512 ≤ μ I ∧ μ I ≤ 1) :
    4*margin s*(s i+s j) ≤ ∑ I ∈ across i j, weighted s μ i j I := by
  refine all_large hs ht.toCap h (fun I hi => ?_)
  obtain ⟨hI,hiI,hjI⟩ := mem_filter.mp hi
  have hJ := (mem_filter.mp (exchange_mem i j I hi)).1
  have h₁ : 13 ∉ I.erase i := by
    rcases hlast with rfl|rfl
    · exact notMem_erase _ _
    · exact fun hj => mem_compl.mp hjI (mem_of_mem_erase hj)
  have h₂ : 13 ∉ Iᶜ.erase j := by
    rcases hlast with rfl|rfl
    · exact fun hj => mem_compl.mp (mem_of_mem_erase hj) hiI
    · exact notMem_erase _ _
  have hx := ht.no_last h₁ (card_erase_le.trans (mem_slots.mp hI).le)
  have hy := ht.no_last h₂ (card_erase_le.trans (mem_slots.mp (complement_mem _ hI)).le)
  have hw' := add_le_add (hw I hI).1 (hw _ hJ).1
  rw [weighted, pair_mass s hi, mul_left_comm, mul_comm (4*margin s)]
  apply mul_le_mul_of_nonneg_left _ (hs.sum_pos h).le
  unfold margin
  exact le_trans (by linarith [ht.width_bounds.2])
    (mul_le_mul hw' (add_le_add hx.le hy.le) (by norm_num) (by linarith))

private theorem two_positive_slots (hs : Chamber s) (ht : Tube s) (hz : s 13 ≤ 0)
    {i j : Fin 14} (h : i ≠ j) (hi : i ≠ 13) (hj : j ≠ 13)
    (hw : ∀ I ∈ slots, 1/512 ≤ μ I ∧ μ I ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hsmall : 4*(slots.card:ℝ)*R ≤ width s / 65536)
    (hξ : ∀ I ∈ slots, -R ≤ mass s I) :
    4*margin s*(s i+s j) ≤ ∑ I ∈ across i j, weighted s μ i j I := by
  let f := fun I => weighted s μ i j I + 4*R
  have low (I) (hI : I ∈ across i j) : (mass s I+R)/256 ≤ f I := by
    have h₁ := (mem_filter.mp hI).1
    have h₂ := (mem_filter.mp (exchange_mem i j I hI)).1
    have hl := add_le_add (hw _ h₁).1 (hw _ h₂).1
    have hu := add_le_add (hw _ h₁).2 (hw _ h₂).2
    have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ mass s I + mass s (exchange i j I) + 2*R by
      linarith [hξ _ h₁, hξ _ h₂])
    unfold f weighted
    linarith only [hm, hξ _ h₂, mul_le_mul_of_nonneg_right hu hR]
  have hn (I) (hI : I ∈ across i j) : 0 ≤ f I := by
    linarith only [low I hI, hξ _ (mem_filter.mp hI).1]
  obtain ⟨A,hA,hgain⟩ := large_mass hs ht hz hξ h hi hj
  have hsum := (low A hA).trans (single_le_sum hn hA)
  unfold f at hsum
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hle : ((across i j).card:ℝ) ≤ slots.card := by exact_mod_cast card_filter_le _ _
  apply (margin_le ht.toCap i j).trans
  linarith only [hgain, hsum, hsmall, mul_le_mul_of_nonneg_right hle hR]

theorem continued_reserve (hs : Chamber s) (ht : Tube s) (hz : s 13 ≤ 0)
    (ha : 1 < alpha p) (ha' : alpha p ≤ 5/4) {a : ℝ} (hsmall : Small s a)
    (hactive : background p s ≤ frozen p withoutLast s + a) :
    Reserve s (slopes p s withoutLast) := by
  have hw (I) (hi : I ∈ slots) :
      1/512 ≤ slopes p s withoutLast I ∧ slopes p s withoutLast I ≤ 1 :=
    sigma_bounds _ _ ha ha' (by linarith [positive_part ht hi]) ((le_abs_self _).trans (ht.part_le _))
  constructor
  · intro I J
    rw [← mass_choice s (without_choice I), ← mass_choice s (without_choice J)]
    exact continuation_first_square _ _ _ _ _ ha (by linarith)
      ((prod_mul_prod_compl _ s).trans (prod_mul_prod_compl _ s).symm)
      (without_pos hs I) (without_pos hs J) (other_nonpos hs hz I) (other_nonpos hs hz J)
  intro i j hij
  by_cases h : i = 13 ∨ j = 13
  · exact last_pair hs ht hij h hw
  have hξ := active_mass hs ht hz ha ha' hactive
  exact two_positive_slots hs ht hz hij (not_or.mp h).1 (not_or.mp h).2 hw (by positivity)
    (by unfold Small at hsmall; linarith only [hsmall]) hξ

end CasseseChecks.Shape
