module

public import Checks.Cubic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A coordinate check of the Cartan algebra without a quaternionic spectral
theorem. `square` is one third of the gradient of the cubic. Its polarization
gives a commutative product `T x y` with symmetric multiplication operators. -/

@[expose] public section

open Real
open scoped RealInnerProductSpace

namespace CasseseChecks.Cartan

/-- In quaternionic coordinates the three off-diagonal blocks contain
`√3` times the conjugates of `vw, wu, uv` respectively. -/
noncomputable def square (x : Space) : Space :=
  WithLp.toLp 2 ![
    x 0^2 - x 1^2 - (x 2^2 + x 3^2 + x 4^2 + x 5^2) +
      (x 6^2 + x 7^2 + x 8^2 + x 9^2 + x 10^2 + x 11^2 + x 12^2 + x 13^2)/2,
    -2*x 0*x 1 + √3/2 * ((x 10^2 + x 11^2 + x 12^2 + x 13^2) -
      (x 6^2 + x 7^2 + x 8^2 + x 9^2)),
    -2*x 0*x 2 + √3*(x 6*x 10 - x 7*x 11 - x 8*x 12 - x 9*x 13),
    -2*x 0*x 3 - √3*(x 6*x 11 + x 7*x 10 + x 8*x 13 - x 9*x 12),
    -2*x 0*x 4 - √3*(x 6*x 12 - x 7*x 13 + x 8*x 10 + x 9*x 11),
    -2*x 0*x 5 - √3*(x 6*x 13 + x 7*x 12 - x 8*x 11 + x 9*x 10),
    (x 0-√3*x 1)*x 6 + √3*(x 10*x 2 - x 11*x 3 - x 12*x 4 - x 13*x 5),
    (x 0-√3*x 1)*x 7 - √3*(x 10*x 3 + x 11*x 2 + x 12*x 5 - x 13*x 4),
    (x 0-√3*x 1)*x 8 - √3*(x 10*x 4 - x 11*x 5 + x 12*x 2 + x 13*x 3),
    (x 0-√3*x 1)*x 9 - √3*(x 10*x 5 + x 11*x 4 - x 12*x 3 + x 13*x 2),
    (x 0+√3*x 1)*x 10 + √3*(x 2*x 6 - x 3*x 7 - x 4*x 8 - x 5*x 9),
    (x 0+√3*x 1)*x 11 - √3*(x 2*x 7 + x 3*x 6 + x 4*x 9 - x 5*x 8),
    (x 0+√3*x 1)*x 12 - √3*(x 2*x 8 - x 3*x 9 + x 4*x 6 + x 5*x 7),
    (x 0+√3*x 1)*x 13 - √3*(x 2*x 9 + x 3*x 8 - x 4*x 7 + x 5*x 6)]

private theorem dot (x y : Space) :
    ⟪x, y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 + x 4*y 4 + x 5*y 5 + x 6*y 6 +
      x 7*y 7 + x 8*y 8 + x 9*y 9 + x 10*y 10 + x 11*y 11 + x 12*y 12 + x 13*y 13 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem cubic_inner (x : Space) : cubic x = ⟪square x, x⟫ := by
  rw [dot]
  simp [square, cubic, xyz]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem eikonal (x : Space) : ⟪square x, square x⟫ = ⟪x,x⟫^2 := by
  rw [dot, dot]
  simp [square]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

noncomputable def pol (x y : Space) := (2:ℝ)⁻¹ • (square (x+y) - square x - square y)

private theorem comm (x y : Space) : pol x y = pol y x := by
  rw [pol, pol, add_comm x, sub_right_comm]

set_option maxHeartbeats 5000000 in
private theorem assoc (x y z : Space) : ⟪pol x y, z⟫ = ⟪y, pol x z⟫ := by
  rw [pol, pol, real_inner_smul_left, real_inner_smul_right, real_inner_comm _ y]
  simp only [inner_sub_left, dot]
  simp [square]
  ring

noncomputable def leftMul (x : Space) : Endomorphism :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := pol x
    map_add' := by
      intro y z
      apply ext_inner_right ℝ
      intro w
      rw [assoc, inner_add_left, inner_add_left, assoc, assoc]
    map_smul' := by
      intro a y
      apply ext_inner_right ℝ
      intro w
      rw [assoc, real_inner_smul_left, RingHom.id_apply, real_inner_smul_left, assoc] }

noncomputable def T : Space →L[ℝ] Endomorphism :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := leftMul
    map_add' := by
      intro x y
      ext1 z
      change pol (x+y) z = pol x z + pol y z
      rw [comm, comm x z, comm y z]
      exact map_add (leftMul z) x y
    map_smul' := by
      intro a x
      ext1 z
      change pol (a • x) z = a • pol x z
      rw [comm, comm x z]
      exact map_smul (leftMul z) a x }

theorem swap (x y : Space) : T x y = T y x := comm x y

theorem symmetry (x y z : Space) : ⟪T x y, z⟫ = ⟪y, T x z⟫ := assoc x y z

set_option maxHeartbeats 2000000 in
theorem self (x : Space) : T x x = square x := by
  change pol x x = square x
  ext i
  fin_cases i <;> simp [pol, square] <;> ring

set_option maxHeartbeats 6000000 in
private theorem harmonic : (∑ i, square (EuclideanSpace.basisFun (Fin 14) ℝ i)) = 0 := by
  ext i
  fin_cases i <;> norm_num [Fin.sum_univ_succ, square, PiLp.single_apply]
  ring

theorem trace_zero (x : Space) (e : OrthonormalBasis (Fin 14) ℝ Space) :
    (∑ i, ⟪T x (e i), e i⟫) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 14) ℝ
  have he (u : OrthonormalBasis (Fin 14) ℝ Space) :
      LinearMap.trace ℝ Space (T x).toLinearMap = ∑ i, ⟪T x (u i), u i⟫ := by
    rw [LinearMap.trace_eq_sum_inner _ u]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  rw [← he, he b]
  have h (i : Fin 14) : ⟪T x (b i), b i⟫ = ⟪x, square (b i)⟫ := by
    rw [swap, symmetry, self]
  simp_rw [h]
  rw [← inner_sum, show ∑ i, square (b i) = 0 from harmonic, inner_zero_right]

end CasseseChecks.Cartan
