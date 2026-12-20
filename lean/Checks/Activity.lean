module

public import Checks.Cap
public import Checks.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An active continuation can have negative complementary sums, but on
the scale of the perturbation only. All sums here include both complements. -/

@[expose] public section

open Finset

namespace CasseseChecks.Shape

variable {s : Spectrum} {p : ℝ}

theorem positive_part (ht : Tube s) {I : Indices} (hi : I ∈ slots) :
    1/2 < part s (withoutLast I) :=
  ht.no_last (omit_last I) (mem_slots.mp (choice_mem hi (without_choice I))).le

theorem without_pos (hs : Chamber s) (I : Indices) : 0 < part s (withoutLast I) :=
  prod_pos fun i hi => hs.2 i (fun e => omit_last I (e ▸ hi))

theorem other_nonpos (hs : Chamber s) (hz : s 13 ≤ 0) (I : Indices) :
    part s (withoutLast I)ᶜ ≤ 0 := by
  rw [part, ← mul_prod_erase _ _ (mem_compl.mpr (omit_last I))]
  exact mul_nonpos_of_nonpos_of_nonneg hz (prod_nonneg fun i hi => (hs.2 i (mem_erase.mp hi).1).le)

theorem continued_eq (ht : Tube s) (p : ℝ) : continued p s = frozen p withoutLast s := by
  refine congrArg (_ * ·) (sum_congr rfl fun I hI => ?_)
  rw [max_eq_right (show 1/128 ≤ part s (withoutLast I) by linarith [positive_part ht hI])]

theorem paired_choice (p : ℝ) (s : Spectrum) (I : Indices) :
    paired p (part s I) (part s Iᶜ) = paired p (part s (withoutLast I)) (part s (withoutLast I)ᶜ) := by
  unfold withoutLast
  split
  · rw [compl_compl, paired_comm]
  · rfl

theorem frozen_le (s : Spectrum) (ha : alpha p ≤ 2) : frozen p withoutLast s ≤ background p s := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum (fun I _ => ?_)) (by positivity)
  rw [paired_choice p s I]
  exact branch_le _ _ _ ha

theorem frozen_strip (ht : Tube s) (h : |s 13| ≤ 1/2) (p : ℝ) :
    frozen p withoutLast s = background p s := by
  refine congrArg (_ * ·) (sum_congr rfl fun I hi => ?_)
  have hx := positive_part ht hi
  have hy := ht.part_index (mem_compl.mpr (omit_last I))
  rw [paired_choice p s I, paired_branch _ _ _ (by linarith : part s (withoutLast I) ≠ 0)]
  exact hy.trans (h.trans (hx.le.trans (le_abs_self _)))

theorem active_mass (hs : Chamber s) (ht : Tube s) (hz : s 13 ≤ 0)
    (ha : 1 < alpha p) (ha' : alpha p ≤ 5/4) {a : ℝ}
    (hactive : background p s ≤ frozen p withoutLast s + a) (I : Indices) (hi : I ∈ slots) :
    -(512*((slots.card:ℝ)*|a|)) ≤ mass s I := by
  let x := fun J => part s (withoutLast J)
  let y := fun J => part s (withoutLast J)ᶜ
  let b := fun J => paired p (part s J) (part s Jᶜ) - signedBranch (alpha p) (x J) (y J)
  have hb (J) (_ : J ∈ slots) : 0 ≤ b J := by
    unfold b; rw [paired_choice p s J]
    exact sub_nonneg.mpr (branch_le _ _ _ (by linarith))
  have hsum : (slots.card:ℝ)⁻¹ * (∑ J ∈ slots, b J) ≤ |a| := by
    unfold b
    rw [sum_sub_distrib, mul_sub]
    exact (sub_le_iff_le_add'.mpr hactive).trans (le_abs_self _)
  have hi' := (single_le_sum hb hi).trans ((inv_mul_le_iff₀ slots_pos).mp hsum)
  have hx : 0 < x I := without_pos hs I
  have h₁ : 1/128 ≤ x I := (show (1:ℝ)/128 ≤ 1/2 by norm_num).trans (positive_part ht hi).le
  have h₂ : x I ≤ 1 := (le_abs_self _).trans (ht.part_le _)
  have h : b I = excess (alpha p) (x I) (y I) := by
    rw [excess]; split
    · rename_i he
      unfold b
      rw [paired_choice p s I, paired_branch p (x I) (y I) hx.ne'
        (by rwa [abs_of_pos hx]), sub_self]
    · rename_i he
      have hy : 0 < |y I| := hx.trans (lt_of_not_ge he)
      unfold b
      rw [paired_choice p s I, paired_comm, paired_branch p (y I) (x I) (abs_pos.mp hy)
        (by rw [abs_of_pos hx]; exact (lt_of_not_ge he).le)]
  rw [h] at hi'
  have hlow := (excess_bound _ _ _ ha ha' h₁ h₂ (other_nonpos hs hz I)).2
  have he : x I + y I = mass s I := mass_choice _ (without_choice I)
  linarith only [hi', hlow, he]

private def embed (A : Finset (Fin 13)) : Indices := A.map Fin.castSuccEmb

private theorem embedded_mass (s : Spectrum) (A : Finset (Fin 13)) :
    mass s (embed A) = xi (fun i => s i.castSucc) (s 13) A := by
  have hout (B : Finset (Fin 13)) : 13 ∉ embed B := by
    rintro h
    obtain ⟨i,_,he⟩ := mem_map.mp h
    exact Fin.castSucc_ne_last i he
  have he : (embed A)ᶜ = insert 13 (embed Aᶜ) := by
    ext i
    by_cases hi : i = 13
    · simp [hi, hout]
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    have hm (B : Finset (Fin 13)) : j.castSucc ∈ embed B ↔ j ∈ B := mem_map' Fin.castSuccEmb
    simp [hm, hi]
  rw [mass, he, part, part, prod_insert (hout _)]
  simp only [embed, prod_map, xi]
  rfl

/-- One term which is large, before weighting. The set returned separates
the distinguished indices in the specified order, even if the thirteen-slot
exchange produced the opposite order. -/
theorem large_mass (hs : Chamber s) (ht : Tube s) (hz : s 13 ≤ 0)
    {R : ℝ} (hξ : ∀ I ∈ slots, -R ≤ mass s I)
    {i j : Fin 14} (hij : i ≠ j) (hi : i ≠ 13) (hj : j ≠ 13) :
    ∃ I ∈ across i j, width s / 128 - R ≤ mass s I := by
  obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
  obtain ⟨l,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
  have hm (A : Finset (Fin 13)) (hA : A.card = 7) : embed A ∈ slots :=
    mem_slots.mpr ((card_map _).trans hA)
  obtain ⟨A,hA,hsep,hgain⟩ := separated_product (fun i => s i.castSucc) (s 13) R
    (fun i => by linarith [ht.low (i := i.castSucc) (Fin.castSucc_ne_last i)]) hz
    (fun A hA => (hξ _ (hm A hA)).trans_eq (embedded_mass s A))
    0 12 k l (hs.sorted (show (0:Fin 14) < 12 by decide)) (fun h => hij (h ▸ rfl))
  have he (b : Fin 13) : b.castSucc ∈ embed A ↔ b ∈ A := mem_map' Fin.castSuccEmb
  rw [← embedded_mass] at hgain
  rcases hsep with h|h
  · exact ⟨embed A, mem_filter.mpr ⟨hm A hA, (he k).mpr h.1,
      mem_compl.mpr (mt (he l).mp h.2)⟩, hgain⟩
  · refine ⟨(embed A)ᶜ, mem_filter.mpr ⟨complement_mem _ (hm A hA),
      mem_compl.mpr (mt (he k).mp h.2), by rw [compl_compl]; exact (he l).mpr h.1⟩, ?_⟩
    rw [mass, compl_compl, add_comm]
    exact hgain

end CasseseChecks.Shape
