module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! A quantitative, finite version of the exchange estimate in the negative
    orientation. `z` is the signed fourteenth entry. -/

@[expose] public section

namespace CasseseChecks

open Finset

noncomputable def xi (s : Fin 13 → ℝ) (z : ℝ) (A : Finset (Fin 13)) :=
  (∏ i ∈ A, s i) + z * (∏ i ∈ Aᶜ, s i)

private theorem exchange_gain (s : Fin 13 → ℝ) (z ε : ℝ)
    (hs : ∀ i, 1/2 ≤ s i) (hz : z ≤ 0)
    (hξ : ∀ A : Finset (Fin 13), A.card = 7 → -ε ≤ xi s z A)
    (A : Finset (Fin 13)) (hA : A.card = 7) (i j : Fin 13)
    (hi : i ∈ A) (hj : j ∉ A) (hij : s j ≤ s i) :
    (s i - s j)/64 - ε ≤ xi s z A := by
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  have hcard : (A.erase i).card = 6 := by rw [card_erase_of_mem hi, hA]
  have hj' : j ∉ A.erase i := fun h => hj (mem_of_mem_erase h)
  have hswap := hξ (insert j (A.erase i)) (by rw [card_insert_of_notMem hj', hcard])
  have hcomp : (insert j (A.erase i))ᶜ = insert i (Aᶜ.erase j) := by
    ext k
    by_cases hki : k = i
    · simp [hki, hne]
    by_cases hkj : k = j
    · simp [hkj, hne.symm]
    simp [hki, hkj]
  have hi' : i ∉ Aᶜ.erase j := fun h => mem_compl.mp (mem_of_mem_erase h) hi
  have hprod : 1/64 ≤ ∏ k ∈ A.erase i, s k := by
    have hp := prod_le_prod₀ (s := A.erase i) (f := fun _ => (1:ℝ)/2) (g := s)
      (fun _ _ => by norm_num) (fun k _ => hs k)
    rw [prod_const, hcard] at hp
    linarith
  have hout : 0 ≤ ∏ k ∈ Aᶜ.erase j, s k := prod_nonneg fun k _ => by linarith [hs k]
  have gain := mul_le_mul_of_nonneg_left
    (show 1/64 ≤ (∏ k ∈ A.erase i, s k) - z*(∏ k ∈ Aᶜ.erase j, s k) by
      linarith [mul_nonpos_of_nonpos_of_nonneg hz hout]) (sub_nonneg.mpr hij)
  unfold xi at hswap ⊢
  rw [hcomp, prod_insert hj', prod_insert hi'] at hswap
  rw [← mul_prod_erase A s hi, ← mul_prod_erase Aᶜ s (mem_compl.mpr hj)]
  linarith only [hswap, gain]

/-- For every distinguished pair, a seven-subset separating it has complementary
sum at least the spectral spread divided by 128, less the allowed negative error.
No monotonicity, multiplicities or asymptotic expansion of the products is needed. -/
theorem separated_product (s : Fin 13 → ℝ) (z ε : ℝ)
    (hs : ∀ i, 1/2 ≤ s i) (hz : z ≤ 0)
    (hξ : ∀ A : Finset (Fin 13), A.card = 7 → -ε ≤ xi s z A)
    (a b i j : Fin 13) (hab : s b < s a) (hij : i ≠ j) :
    ∃ A : Finset (Fin 13), A.card = 7 ∧ ((i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) ∧
      (s a - s b)/128 - ε ≤ xi s z A := by
  by_cases hi : s a + s b ≤ 2*s i
  · have hib : i ≠ b := by intro h; rw [h] at hi; linarith
    have hsub : ({i} : Finset (Fin 13)) ⊆ ({j,b} : Finset (Fin 13))ᶜ := by
      simp [hij, hib]
    have hsize : 7 ≤ (({j,b} : Finset (Fin 13))ᶜ).card := by
      rw [card_compl, Fintype.card_fin]
      have h := card_insert_le j ({b} : Finset (Fin 13))
      rw [card_singleton] at h
      omega
    obtain ⟨A, hl, hr, hc⟩ := exists_subsuperset_card_eq hsub (by simp) hsize
    have hin : i ∈ A := hl (mem_singleton_self i)
    have hjout : j ∉ A := fun h => mem_compl.mp (hr h) (by simp)
    have hbout : b ∉ A := fun h => mem_compl.mp (hr h) (by simp)
    refine ⟨A, hc, .inl ⟨hin, hjout⟩, ?_⟩
    linarith [exchange_gain s z ε hs hz hξ A hc i b hin hbout (by linarith)]
  · have hai : a ≠ i := by intro h; rw [h] at hab hi; linarith
    have hsub : ({a,j} : Finset (Fin 13)) ⊆ ({i} : Finset (Fin 13))ᶜ := by
      simp [hai.symm, hij]
    have hsize : ({a,j} : Finset (Fin 13)).card ≤ 7 := by
      have h := card_insert_le a ({j} : Finset (Fin 13))
      rw [card_singleton] at h
      omega
    have hroom : 7 ≤ (({i} : Finset (Fin 13))ᶜ).card := by
      rw [card_compl, Fintype.card_fin, card_singleton]
      decide
    obtain ⟨A, hl, hr, hc⟩ := exists_subsuperset_card_eq hsub hsize hroom
    have hjin : j ∈ A := hl (by simp)
    have hain : a ∈ A := hl (by simp)
    have hiout : i ∉ A := fun h => mem_compl.mp (hr h) (by simp)
    refine ⟨A, hc, .inr ⟨hjin, hiout⟩, ?_⟩
    linarith [exchange_gain s z ε hs hz hξ A hc a i hain hiout (by linarith)]

end CasseseChecks
