module

public import Checks.ProductJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regroup the second derivatives of complementary sums. The involution
replaces `i` by `j` in a seven-set. This proves the two-square identity for
arbitrary weights, including the weights of the continued branch. -/

@[expose] public section

open Finset

namespace CasseseChecks.Shape

open SVD

abbrev Indices := Finset (Fin 14)

noncomputable def across (i j : Fin 14) := slots.filter (fun I => i ∈ I ∧ j ∈ Iᶜ)
def exchange (i j : Fin 14) (I : Indices) := I.map (Equiv.swap i j).toEmbedding

theorem exchange_mem (i j : Fin 14) (I : Indices) (hI : I ∈ across i j) :
    exchange i j I ∈ across j i := by
  simp only [across, mem_filter, mem_slots, mem_compl] at hI ⊢
  simp [exchange, mem_map_equiv, hI.1, hI.2.1, hI.2.2]

theorem exchange_twice (i j : Fin 14) (I : Indices) : exchange j i (exchange i j I) = I := by
  ext k
  rw [exchange, exchange, Equiv.swap_comm j i]
  simp [mem_map_equiv]

theorem exchange_erase (i j : Fin 14) (I : Indices) (hj : j ∉ I) :
    (exchange i j I).erase j = I.erase i := by
  ext k
  by_cases hi : k = i
  · simp [exchange, mem_map_equiv, hi, hj]
  by_cases hk : k = j
  · simp [hk, hj]
  simp [exchange, mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hi hk, hi, hk]

theorem exchange_compl (i j : Fin 14) (I : Indices) : (exchange i j I)ᶜ = exchange j i Iᶜ := by
  ext k
  rw [exchange, exchange, Equiv.swap_comm j i]
  simp only [mem_map_equiv, mem_compl]

theorem across_sum (f : Indices → Fin 14 → Fin 14 → ℝ) :
    (∑ I ∈ slots, ∑ i ∈ I, ∑ j ∈ Iᶜ, f I i j) = ∑ i, ∑ j, ∑ I ∈ across i j, f I i j := by
  have h (I : Indices) : (∑ i ∈ I, ∑ j ∈ Iᶜ, f I i j) =
      ∑ i, ∑ j, if i ∈ I ∧ j ∈ Iᶜ then f I i j else 0 := by
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  simp_rw [h, across, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

noncomputable def mass (s : Spectrum) (I : Indices) := part s I + part s Iᶜ

noncomputable def edge (s u v : Spectrum) (I : Indices) (i j : Fin 14) :=
  part s (I.erase i)*pairAccel s u v i j + part s (Iᶜ.erase j)*pairAccel s u v j i

theorem mass_second {s : Spectrum} (hs : Chamber s) (u v : Spectrum) (I : Indices) :
    deriv (deriv fun t => mass (ray s u v t) I) 0 = ∑ i ∈ I, ∑ j ∈ Iᶜ, edge s u v I i j := by
  have h := (sum_second (part_twice hs u v I) (part_twice hs u v Iᶜ)).deriv
  rw [part_second hs, part_second hs, compl_compl, sum_comm (s := Iᶜ)] at h
  simp only [edge, sum_add_distrib]
  exact h

noncomputable def squares (s u v : Spectrum) (μ : Indices → ℝ) (I : Indices) (i j : Fin 14) :=
  let J := exchange i j I
  (μ I - μ J)*(mass s I - mass s J)*((u i*v j+u j*v i)/(s i-s j))^2 +
  (μ I + μ J)*(mass s I + mass s J)*((u i*v j-u j*v i)/(s i+s j))^2

private theorem edge_eq {s : Spectrum} (hs : Chamber s) (u v : Spectrum) (μ : Indices → ℝ)
    (i j : Fin 14) (I : Indices) (hI : I ∈ across i j) :
    2*(μ I*edge s u v I i j + μ (exchange i j I)*edge s u v (exchange i j I) j i) =
      squares s u v μ I i j := by
  obtain ⟨hi,hj⟩ := (mem_filter.mp hI).2
  obtain ⟨hi',hj'⟩ := (mem_filter.mp (exchange_mem _ _ _ hI)).2
  have hij : i ≠ j := fun e => mem_compl.mp hj (e ▸ hi)
  have hd := hs.sq_ne hij
  have hm : s i-s j ≠ 0 := sub_ne_zero.mpr fun h => hd (by rw [h])
  have hp : s i+s j ≠ 0 := fun h => hd (by rw [eq_neg_of_add_eq_zero_right h, neg_sq])
  have he (I : Indices) (i j) (ha : i ∈ I) (hb : j ∈ Iᶜ) : mass s I =
      s i*part s (I.erase i) + s j*part s (Iᶜ.erase j) := by
    simp only [mass, part, mul_prod_erase _ _ ha, mul_prod_erase _ _ hb]
  have h₁ := exchange_erase i j I (mem_compl.mp hj)
  have h₂ : (exchange i j I)ᶜ.erase i = Iᶜ.erase j := by
    rw [exchange_compl, exchange_erase j i Iᶜ (by simpa)]
  simp only [squares, edge, he I i j hi hj, he _ j i hi' hj', h₁, h₂, pairAccel]
  rw [← neg_sub (s i) (s j), add_comm (s j) (s i)]
  field_simp
  ring

/-- Four times the weighted sum of the second derivatives of all `ξ`.
The factor four accounts for the ordered pairs and the half in the jet. -/
theorem pairing_identity {s : Spectrum} (hs : Chamber s) (u v : Spectrum) (μ : Indices → ℝ) :
    4 * (∑ I ∈ slots, μ I * deriv (deriv fun t => mass (ray s u v t) I) 0) =
      ∑ i, ∑ j, ∑ I ∈ across i j, squares s u v μ I i j := by
  let f := fun i j => ∑ I ∈ across i j, μ I * edge s u v I i j
  have h₁ : (∑ I ∈ slots, μ I * deriv (deriv fun t => mass (ray s u v t) I) 0) =
      ∑ i, ∑ j, f i j := by
    simp only [mass_second hs, mul_sum]
    exact across_sum (fun I i j => μ I * edge s u v I i j)
  have h₂ (i j) : (∑ I ∈ across i j, squares s u v μ I i j) = 2*(f i j + f j i) := by
    have he : (∑ I ∈ across i j, μ (exchange i j I)*edge s u v (exchange i j I) j i) = f j i :=
      sum_bij' (fun I _ => exchange i j I) (fun I _ => exchange j i I)
        (exchange_mem i j) (exchange_mem j i) (fun I _ => exchange_twice i j I)
        (fun I _ => exchange_twice j i I) (fun _ _ => rfl)
    rw [← sum_congr rfl (edge_eq hs u v μ i j), ← mul_sum, sum_add_distrib, he]
  simp_rw [h₁, h₂, ← mul_sum, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  ring

end CasseseChecks.Shape
