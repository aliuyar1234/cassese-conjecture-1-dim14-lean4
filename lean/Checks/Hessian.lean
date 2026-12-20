module

public import Checks.Eikonal
public import Checks.Rotations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Differentiating the eikonal identity gives a cubic equation for the
eigenvalues off the polar plane. We also compute the Fréchet derivative of
the gradient of the radial power times the Cartan cubic. -/

@[expose] public section

open Filter Topology
open scoped Gradient RealInnerProductSpace

namespace CasseseChecks.Cartan

private theorem square_deriv (x : Space) : HasFDerivAt square ((2:ℝ) • T x) x := by
  have h := T.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => (self y).symm)).congr_fderiv ?_
  ext1 z
  change T x z + T z x = (2:ℝ) • T x z
  rw [swap, two_smul]

private theorem norm_deriv (x : Space) :
    HasFDerivAt (fun y => ⟪y,y⟫) ((2:ℝ) • innerSL ℝ x) x := by
  simp_rw [real_inner_self_eq_norm_sq]
  simpa [two_smul] using (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq

theorem power (x : Space) : T x (square x) = ⟪x,x⟫ • x := by
  have h := ((square_deriv x).inner ℝ (square_deriv x)).unique
    (((norm_deriv x).pow 2).congr_of_eventuallyEq (Eventually.of_forall eikonal))
  apply ext_inner_left ℝ
  intro z
  have he := DFunLike.congr_fun h z
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    smul_apply, real_inner_smul_left, real_inner_smul_right,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    real_inner_comm (T x z) (square x), symmetry] at he
  rw [real_inner_smul_right, real_inner_comm x z]
  linarith only [he]

theorem power_deriv (x z : Space) :
    T (square x) z = ⟪x,x⟫ • z + (2*⟪x,z⟫) • x - (2:ℝ) • T x (T x z) := by
  have h := (T.hasFDerivAt.clm_apply (square_deriv x)).unique
    (((norm_deriv x).smul (hasFDerivAt_id x)).congr_of_eventuallyEq (Eventually.of_forall power))
  have he := DFunLike.congr_fun h z
  change T x ((2:ℝ) • T x z) + T z (square x) = ⟪x,x⟫ • z + (2*⟪x,z⟫) • x at he
  rw [map_smul, swap z] at he
  rw [← he, add_sub_cancel_left]

theorem trace_sq (x : Space) (hx : ⟪x,x⟫ = 1) (e : OrthonormalBasis (Fin 14) ℝ Space) :
    (∑ i, ⟪T x (e i), T x (e i)⟫) = 8 := by
  have h (i : Fin 14) : ⟪T (square x) (e i), e i⟫ =
      1 + 2*⟪x,e i⟫^2 - 2*⟪T x (e i),T x (e i)⟫ := by
    rw [power_deriv, hx, one_smul, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one, symmetry x (T x (e i))]
    ring
  have ht := trace_zero (square x) e
  simp_rw [h] at ht
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    e.sum_sq_inner_left, ← real_inner_self_eq_norm_sq, hx, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at ht
  linarith only [ht]

/-- The orthogonal complement of `x, square x` has only three possible
eigenvalues for `T x`, including at the exceptional angles. -/
theorem off_cubic (x z : Space) (d : ℝ) (hx : ⟪x,x⟫ = 1) (hz : z ≠ 0)
    (ho : ⟪x,z⟫ = 0) (hp : ⟪square x,z⟫ = 0) (he : T x z = d • z) :
    4*d^3 - 3*d + cubic x = 0 := by
  let y := square x
  have hy : T x y = x := by rw [show T x y = _ from power x, hx, one_smul]
  have hq : square (x+y) = square x + (2:ℝ) • x + square y := by
    rw [← self, map_add T, add_apply, map_add, map_add, self, self, swap y x, hy]
    module
  have hpol : T x z + T x (T y z) + T y (T x z) = cubic x • z := by
    have h := power_deriv (x+y) z
    rw [hq] at h
    simp only [map_add, map_smul, add_apply, smul_apply,
      inner_add_left, inner_add_right, ho, show ⟪y,z⟫ = 0 from hp, real_inner_comm y x,
      show ⟪y,x⟫ = cubic x from (cubic_inner x).symm, power_deriv x z, power_deriv y z] at h
    linear_combination (norm := module) (1/2:ℝ) • h
  have hyz : T y z = (1-2*d^2) • z := by
    rw [show T y z = _ from power_deriv x z, hx, ho, he, map_smul, he]
    module
  have h : (4*d^3 - 3*d + cubic x) • z = 0 := by
    rw [hyz, he, map_smul, map_smul, he, hyz] at hpol
    linear_combination (norm := module) -hpol
  exact (smul_eq_zero.mp h).resolve_right hz

private theorem cubic_deriv (x : Space) :
    HasFDerivAt cubic ((3:ℝ) • innerSL ℝ (square x)) x := by
  have h := (square_deriv x).inner ℝ (hasFDerivAt_id x)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall cubic_inner)).congr_fderiv ?_
  ext z
  change ⟪square x,z⟫ + ⟪(2:ℝ) • T x z,x⟫ = 3*⟪square x,z⟫
  rw [real_inner_smul_left, symmetry, self, real_inner_comm (square x) z]
  ring

private theorem radial (x : Space) (hx : x ≠ 0) (a : ℝ) :
    HasFDerivAt (fun y => ⟪y,y⟫^a) ((2*a*⟪x,x⟫^(a-1)) • innerSL ℝ x) x := by
  refine ((norm_deriv x).rpow_const (.inl (inner_self_ne_zero.mpr hx))).congr_fderiv ?_
  rw [smul_smul]
  congr 1
  ring

private theorem gradient_formula (l : ℕ) (a : ℝ) (ha : 2*a = -1-(l:ℝ)⁻¹)
    (x : Space) (hx : x ≠ 0) :
    ∇ (potential l) x = (3*⟪x,x⟫^a) • square x + (2*a*⟪x,x⟫^(a-1)*cubic x) • x := by
  have he : potential l = (fun y => ⟪y,y⟫^a) * cubic := by
    funext y
    rw [potential, Pi.mul_apply, real_inner_self_eq_norm_sq, ← Real.rpow_two,
      ← Real.rpow_mul (norm_nonneg _), ha]
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left, he, ((radial x hx a).mul (cubic_deriv x)).fderiv, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The Hessian at a unit vector: a multiple of `T x`, a scalar matrix
and a correction with range contained in the polar plane. -/
theorem hessian (l : ℕ) (x : Space) (hx : ⟪x,x⟫ = 1) (z : Space) :
    let a := -1-(l:ℝ)⁻¹
    fderiv ℝ (∇ (potential l)) x z = (6:ℝ) • T x z + (a*cubic x) • z +
      (3*a*⟪x,z⟫) • square x +
      (3*a*⟪square x,z⟫ + a*(a-2)*cubic x*⟪x,z⟫) • x := by
  let a := (-1-(l:ℝ)⁻¹)/2
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have h₁ := ((radial x hn a).const_smul (3:ℝ)).smul (square_deriv x)
  have h₂ := (((radial x hn (a-1)).const_smul (2*a)).mul (cubic_deriv x)).smul
    (hasFDerivAt_id x)
  have he := (h₁.add h₂).congr_of_eventuallyEq (f₁ := ∇ (potential l)) (by
    filter_upwards [eventually_ne_nhds hn] with y hy
    exact gradient_formula l a (by unfold a; ring) y hy)
  rw [he.fderiv]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, id_eq, hx, Real.one_rpow,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
  unfold a
  module

theorem hessian_symm (l : ℕ) (x : Space) (hx : ⟪x,x⟫ = 1) :
    (fderiv ℝ (∇ (potential l)) x).toLinearMap.IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, hessian l x hx, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, symmetry, real_inner_comm x u,
    real_inner_comm (square x) u]
  ring

end CasseseChecks.Cartan
