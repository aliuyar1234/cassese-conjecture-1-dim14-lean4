module

public import Checks.Background
public import Checks.Exchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The negative orientation. Index each complementary pair by its unique
seven-set of positive slots; the signed last value is `z ≤ 0`. The error
budget `R` bounds the sum of branch differences, counted once per pair. -/

@[expose] public section

open Finset

namespace CasseseChecks

noncomputable def excess (a x y : ℝ) : ℝ :=
  if |y| ≤ x then 0 else signedBranch a y x - signedBranch a x y

private theorem power_bound (a x : ℝ) (ha : a ≤ 5/4) (hx : 1/128 ≤ x) (hx' : x ≤ 1) :
    1/128 ≤ x^(a-1) := by
  have h := Real.rpow_le_rpow_of_exponent_ge (show 0 < x by linarith) hx'
    (show a-1 ≤ 1 by linarith)
  exact hx.trans (by rwa [Real.rpow_one] at h)

/-- Even for degrees arbitrarily close to seven there is a fixed price for
continuing through a switch at `x = -y`. -/
theorem excess_bound (a x y : ℝ) (ha : 1 < a) (ha' : a ≤ 5/4)
    (hx : 1/128 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 0) :
    0 ≤ excess a x y ∧ -(512 * excess a x y) ≤ x + y := by
  have hxp : 0 < x := by linarith
  rw [excess, abs_of_nonpos hy]
  split
  · constructor <;> linarith
  rename_i h
  have hxy := lt_of_not_ge h
  have hyp := hxp.trans hxy
  have hpow : (-y-x)/128 ≤ (-y)^a - x^a := by
    have h₁ := mul_le_mul_of_nonneg_right (power_bound a x ha' hx hx') (sub_nonneg.mpr hxy.le)
    have h₂ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hxp.le hxy.le (sub_nonneg.mpr ha.le)) hyp.le
    have he (x : ℝ) (hp : 0 < x) : x^(a-1)*x = x^a := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [he _ hyp] at h₂
    linarith only [h₁, h₂, he _ hxp]
  have ha₀ : 0 < a := by linarith
  have h₃ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hxp hxy.le (show a-2 ≤ 0 by linarith))
    (show 0 ≤ a/2*x*(-y) by positivity)
  have h₄ := mul_le_mul (show 3/8 ≤ 1-a/2 by linarith) hpow
    (show 0 ≤ (-y-x)/128 by linarith) (show 0 ≤ 1-a/2 by linarith)
  rw [signedBranch, signedBranch, abs_of_pos hxp, abs_of_nonpos hy]
  constructor <;> linarith only [h₃, h₄, hxy]

theorem sigma_bounds (a x : ℝ) (ha : 1 < a) (ha' : a ≤ 5/4)
    (hx : 1/128 ≤ x) (hx' : x ≤ 1) : 1/512 ≤ sigma a x ∧ sigma a x ≤ 1 := by
  have hp : 0 < x := by linarith
  rw [sigma_pos_branch a x ha hp]
  have hl : 3/8 ≤ a/2*(2-a) := by nlinarith
  have hu : a/2*(2-a) ≤ 1 := by nlinarith
  constructor
  · linarith only [mul_le_mul hl (power_bound a x ha' hx hx') (by norm_num) (by linarith)]
  · simpa using mul_le_mul hu (Real.rpow_le_one hp.le hx' (sub_nonneg.mpr ha.le))
      (Real.rpow_nonneg hp.le _) zero_le_one

private theorem product_bounds (s : Fin 13 → ℝ) (hs : ∀ i, 1/2 ≤ s i) (hs' : ∀ i, s i ≤ 1)
    (S : Finset (Fin 13)) (hS : S.card = 7) :
    1/128 ≤ ∏ i ∈ S, s i ∧ (∏ i ∈ S, s i) ≤ 1 := by
  have h := prod_le_prod₀ (s := S) (f := fun _ => (1:ℝ)/2) (g := s)
    (fun _ _ => by norm_num) (fun i _ => hs i)
  rw [prod_const, hS] at h
  refine ⟨by linarith, ?_⟩
  simpa using prod_le_prod₀ (s := S) (f := s) (g := fun _ => (1:ℝ))
    (fun i _ => by linarith [hs i]) (fun i _ => hs' i)

def separating (i j : Fin 13) : Finset (Finset (Fin 13)) :=
  (univ.powersetCard 7).filter fun S => (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S)

noncomputable def pairWeight (a : ℝ) (s : Fin 13 → ℝ) (i j : Fin 13) (S : Finset (Fin 13)) :=
  sigma a (∏ b ∈ S, s b) + sigma a (∏ b ∈ S.map (Equiv.swap i j).toEmbedding, s b)

/-- Weighted frame coefficient for two positive slots. Summing also over the
complementary sets doubles the right hand side. Only the *total* excess is
assumed small, as follows from activity in the local maximum. -/
theorem active_weighted_sum (a z R : ℝ) (s : Fin 13 → ℝ) (ha : 1 < a) (ha' : a ≤ 5/4)
    (hz : z ≤ 0) (hs : ∀ i, 1/2 ≤ s i) (hs' : ∀ i, s i ≤ 1)
    (hactive : (∑ S ∈ univ.powersetCard 7,
      excess a (∏ b ∈ S, s b) (z * ∏ b ∈ Sᶜ, s b)) ≤ R)
    (k l i j : Fin 13) (hkl : s l < s k) (hij : i ≠ j) :
    (s k - s l)/32768 - (separating i j).card * (1024*R) ≤
      ∑ S ∈ separating i j, pairWeight a s i j S * xi s z S := by
  let e := fun S : Finset (Fin 13) => excess a (∏ b ∈ S, s b) (z * ∏ b ∈ Sᶜ, s b)
  have he (S : Finset (Fin 13)) (hS : S.card = 7) : 0 ≤ e S ∧ -(512 * e S) ≤ xi s z S := by
    obtain ⟨hx,hx'⟩ := product_bounds s hs hs' S hS
    exact excess_bound a _ _ ha ha' hx hx'
      (mul_nonpos_of_nonpos_of_nonneg hz (prod_nonneg fun b _ => by linarith [hs b]))
  have he' : ∀ S ∈ univ.powersetCard 7, 0 ≤ e S :=
    fun S hS => (he S (mem_powersetCard_univ.mp hS)).1
  have hR := (sum_nonneg he').trans hactive
  have hξ (S : Finset (Fin 13)) (hS : S.card = 7) : -(512*R) ≤ xi s z S := by
    have hue := (single_le_sum he' (mem_powersetCard_univ.mpr hS)).trans hactive
    linarith only [hue, (he S hS).2]
  have hw (S : Finset (Fin 13)) (hS : S.card = 7) :
      1/256 ≤ pairWeight a s i j S ∧ pairWeight a s i j S ≤ 2 := by
    have h₁ (A : Finset (Fin 13)) (hA : A.card = 7) := sigma_bounds a _ ha ha'
      (product_bounds s hs hs' A hA).1 (product_bounds s hs hs' A hA).2
    have h₂ := h₁ (S.map (Equiv.swap i j).toEmbedding) (by rw [card_map, hS])
    unfold pairWeight
    constructor <;> linarith only [h₁ S hS, h₂]
  let f := fun S => pairWeight a s i j S * xi s z S + 1024*R
  have hlow (S : Finset (Fin 13)) (hS : S.card = 7) : (xi s z S + 512*R)/256 ≤ f S := by
    have hm := mul_le_mul_of_nonneg_right (hw S hS).1 (show 0 ≤ xi s z S + 512*R by
      linarith only [hξ S hS])
    unfold f
    linarith only [hm, mul_le_mul_of_nonneg_right (hw S hS).2 hR]
  have hf (S : Finset (Fin 13)) (hS : S ∈ separating i j) : 0 ≤ f S := by
    have hcard := mem_powersetCard_univ.mp (mem_filter.mp hS).1
    linarith only [hlow _ hcard, hξ _ hcard]
  obtain ⟨A,hA,hsep,hgain⟩ := separated_product s z (512*R) hs hz hξ k l i j hkl hij
  have hsum := single_le_sum hf (show A ∈ separating i j from
    mem_filter.mpr ⟨mem_powersetCard_univ.mpr hA,hsep⟩)
  have hl := (hlow A hA).trans hsum
  unfold f at hl
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hl
  linarith only [hl, hgain]

/-- For a pair involving the signed last slot the frame denominator loses
exactly one power. Here `x,y` are the complementary sixfold products. -/
theorem last_weighted_square (a u z x y e : ℝ) (ha : 1 < a) (ha' : a ≤ 5/4)
    (hu : 1/2 ≤ u) (hu' : u ≤ 1) (hz : 0 < u+z)
    (hx : 1/64 ≤ x) (hx' : x ≤ 1) (hy : 1/64 ≤ y) (hy' : y ≤ 1) :
    e^2/(8192*(u+z)) ≤ (sigma a (u*x) + sigma a (u*y)) *
      ((u*x+z*y) + (u*y+z*x)) * (e/(u+z))^2 := by
  have hb (t : ℝ) (ht : 1/64 ≤ t) (ht' : t ≤ 1) : 1/512 ≤ sigma a (u*t) :=
    (sigma_bounds a _ ha ha' (by nlinarith) (by nlinarith)).1
  have hw : 1/256 ≤ sigma a (u*x) + sigma a (u*y) := by linarith [hb x hx hx', hb y hy hy']
  have h := mul_le_mul hw (show 1/32 ≤ x+y by linarith) (by norm_num) (by linarith)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hz.le (sq_nonneg e))]

end CasseseChecks
