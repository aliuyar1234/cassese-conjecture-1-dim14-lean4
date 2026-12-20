module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real inequalities for the two-dimensional Cartan block and the free spectral slots.
    These do not assume any convexity or quasiconvexity theorem. -/

public section

namespace CasseseChecks

private theorem quadratic_nonneg (a b c x y : ℝ) (hc : 0 < c) (hd : 0 ≤ a*c - b^2) :
    0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  apply nonneg_of_mul_nonneg_left _ hc
  nlinarith only [sq_nonneg (b*x + c*y), mul_nonneg hd (sq_nonneg x)]

/-- The shifted polar block minus the least angular scalar is positive semidefinite,
including both endpoints. Here `v = cos θ`, `s = sin (3θ)`. -/
theorem cartan_lower (v s γ x y : ℝ) (hv : 1/2 ≤ v) (hv' : v ≤ 1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hs : s^2 + (4*v^3 - 3*v)^2 = 1) :
    let c := 4*v^3 - 3*v
    let a := -6*v - 3*c
    0 ≤ (-γ*(2-γ)*c-a)*x^2 + 2*(-3*(1-γ)*s)*x*y + (-9*c-a)*y^2 := by
  dsimp only
  rcases hv'.eq_or_lt with h | h
  · subst v
    have hs0 : s = 0 := by nlinarith
    rw [hs0]
    nlinarith only [mul_nonneg (show 0 ≤ 9 - γ*(2-γ) by nlinarith) (sq_nonneg x)]
  have hv0 : 0 < v := by linarith
  have h1 : 0 < 1 - v^2 := by nlinarith
  apply quadratic_nonneg
  · nlinarith only [mul_pos hv0 h1]
  have h2 : 0 ≤ 4*v^2 - 1 := by nlinarith
  have h3 : 0 ≤ 2-γ := by linarith
  have h4 : 0 ≤ 9*(4*v^2-1)*(4*v^2+1) + γ*(2-γ)*(48*v^4+9) := by positivity
  nlinarith only [mul_nonneg h1.le h4, congrArg (fun t : ℝ => 9*(1-γ)^2*t) hs]

/-- Upper bound for `F₀` on the six-dimensional cube. -/
theorem cube_upper (x : Fin 6 → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    (3⁻¹^12 + ∑ i, (x i)^24 : ℝ) ^ ((12:ℝ)⁻¹) - 3/5 + (∑ i, (x i)^2)/200 ≤ 0.65 := by
  have sumBound (j : ℕ) : ∑ i, (x i)^(2*j) ≤ 6 := by
    calc
      _ ≤ ∑ _i : Fin 6, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        rw [pow_mul]
        apply pow_le_one₀ (sq_nonneg _)
        simpa using (sq_le_sq.mpr (show |x i| ≤ |(1:ℝ)| by simpa using hx i))
      _ = 6 := by norm_num
  have h24 : ∑ i, (x i)^24 ≤ 6 := sumBound 12
  have h2 : ∑ i, (x i)^2 ≤ 6 := sumBound 1
  have h0 : 0 ≤ (3⁻¹^12 + ∑ i, (x i)^24 : ℝ) := by positivity
  have hr := Real.rpow_inv_natCast_pow (n := 12) h0 (by decide)
  rw [Nat.cast_ofNat] at hr
  by_contra! h
  have bad := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.2)
    (show 1.2 ≤ (3⁻¹^12 + ∑ i, (x i)^24 : ℝ) ^ ((12:ℝ)⁻¹) by linarith) 12
  rw [hr] at bad
  norm_num at bad
  linarith

theorem cube_edge (x : Fin 6 → ℝ) (i : Fin 6) (hi : |x i| = 1) :
    0.4 ≤ (3⁻¹^12 + ∑ j, (x j)^24 : ℝ) ^ ((12:ℝ)⁻¹) - 3/5 + (∑ j, (x j)^2)/200 := by
  have h : (x i)^24 = 1 := by
    rw [← Even.pow_abs (by decide : Even 24), hi, one_pow]
  have hsum : 1 ≤ ∑ j, (x j)^24 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => (x j)^24) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have hroot := Real.one_le_rpow (show 1 ≤ (3⁻¹^12 + ∑ j, (x j)^24 : ℝ) by linarith)
    (by norm_num : (0:ℝ) ≤ (12:ℝ)⁻¹)
  linarith [show 0 ≤ ∑ j, (x j)^2 by positivity]

/-- At the maximizing angle there are four zero slots and two opposite slots,
each of square `u`. This is a strict margin independent of the exponent. -/
theorem cartan_center (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/3) :
    ((1/3)^12 + 2*u^12) ^ ((12:ℝ)⁻¹) - 3/5 + 2*u/200 < -(1/5) := by
  have hp := pow_le_pow_left₀ hu hu' 12
  have hn : 0 ≤ (1/3)^12 + 2*u^12 := by positivity
  have hr := Real.rpow_inv_natCast_pow (n := 12) hn (by decide)
  rw [Nat.cast_ofNat] at hr
  by_contra! h
  have bad := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.39)
    (show 0.39 ≤ ((1/3)^12 + 2*u^12) ^ ((12:ℝ)⁻¹) by linarith) 12
  rw [hr] at bad
  linarith

/-- Absorb all mixed terms in the free-slot curvature estimate. The natural number
`j` is `ℓ - 2`. -/
theorem free_absorption (j : ℕ) (hj : 2 ≤ j) (t X Y : ℝ) (ht : 0 ≤ t)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    4/1000 * ((j:ℝ)+3) * Real.sqrt 6 * t^(j+1)*X*Y ≤
    1/1000 * t^(j+2)*X^2 + ((j:ℝ)+2)*((j:ℝ)+1)*t^j*Y^2/2 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h6 : Real.sqrt 6 ≤ 5/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have hcoeff : 0 ≤ ((j:ℝ)+2)*(j+1)/2 - (j+3)^2/40 := by nlinarith
  have hs := mul_nonneg (sub_nonneg.mpr h6)
    (show 0 ≤ ((j:ℝ)+3)*t*X*Y by positivity)
  have hbase : 4/1000 * ((j:ℝ)+3) * Real.sqrt 6 * t*X*Y ≤
      1/1000 * t^2*X^2 + ((j:ℝ)+2)*(j+1)*Y^2/2 := by
    nlinarith only [hs, sq_nonneg (t*X - 5*((j:ℝ)+3)*Y), mul_nonneg hcoeff (sq_nonneg Y)]
  rw [pow_add, pow_add]
  linarith only [mul_le_mul_of_nonneg_left hbase (pow_nonneg ht j)]

/-- A single bound suffices for both upper-slot and lower-slot collisions:
`T = t^ℓ`, `U = t^(ℓ-1)` and `C = 1 + ∑ uᵢ² / 1000`.
The factor 20 covers twelve weighted derivatives and eight boundary derivatives. -/
theorem collision_margin (l t T U C f : ℝ) (hl : 100 ≤ l) (ht : 0 ≤ t)
    (hT : 0 ≤ T) (hU : U ≤ 1+T) (htu : t*U = T)
    (hc : 1 ≤ C) (hc' : C ≤ 1.006) (hf : 0.4 ≤ f) :
    let k := 14*l
    let F := f + k*t/10 + t^2 + T*C
    let Ft := k/10 + 2*t + l*U*C
    20*(2.01 + 0.002*T) < k*F - (t+2)*Ft := by
  dsimp only
  have hl0 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ C := by linarith
  have hm := mul_le_mul_of_nonneg_right hU (mul_nonneg hl0 hc0)
  have hc1 := mul_le_mul_of_nonneg_left hc' hl0
  have hc2 := mul_le_mul_of_nonneg_right hc (mul_nonneg hl0 hT)
  have ht1 := mul_nonneg (show 0 ≤ (14*l-1)*14*l/10-4 by nlinarith) ht
  have ht2 := mul_nonneg (show 0 ≤ 14*l-2 by linarith) (sq_nonneg t)
  linarith only [hm, hc1, hc2, ht1, ht2, hl, hT,
    mul_le_mul_of_nonneg_left hf hl0, mul_le_mul_of_nonneg_right hl hT,
    congrArg (fun w : ℝ => l*w*C) htu]

theorem last_collision_margin (l f : ℝ) (hl : 100 ≤ l) (hf : f ≤ 0.65) :
    12 * 2.01 < (14*l)*(0.8-f) := by
  nlinarith

end CasseseChecks
