module

public import Checks.Rotations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith

/-! Principal minors from the ordered signed spectrum on the positive cone. -/

@[expose] public section

open scoped RealInnerProductSpace

namespace CasseseChecks

local notation "Id₁₄" => ContinuousLinearMap.id ℝ Space
local notation "b₁₄" => PiLp.basisFun 2 ℝ (Fin 14)

/-- Use the cardinality predicate so kernel replay need not evaluate a
concrete list of all 3432 subsets when comparing spectral formulas. -/
noncomputable def slots : Finset (Finset (Fin 14)) :=
  ({S : Finset (Fin 14) | S.card = 7} : Set _).toFinite.toFinset

theorem mem_slots {S : Finset (Fin 14)} : S ∈ slots ↔ S.card = 7 :=
  Set.Finite.mem_toFinset _

theorem slots_eq : slots = Finset.univ.powersetCard 7 := by
  ext S
  rw [mem_slots, Finset.mem_powersetCard_univ]

/-- The normalized elementary symmetric function of order seven, minus its
value at the all-ones vector. -/
noncomputable def deltaSeven (s : Spectrum) : ℝ :=
  (slots.card : ℝ)⁻¹ * ∑ S ∈ slots, ((∏ i ∈ S, s i) - 1)

noncomputable def project (S : Finset (Fin 14)) : Endomorphism :=
  (Matrix.toLin b₁₄ b₁₄ (Matrix.diagonal fun i => if i ∈ S then (1:ℝ) else 0)).toContinuousLinearMap

private theorem projected_det (B : Endomorphism) (S : Finset (Fin 14)) :
    (Id₁₄ + (project S).comp B).det =
      ((LinearMap.toMatrix b₁₄ b₁₄ (Id₁₄+B).toLinearMap).submatrix
        (Subtype.val : S → Fin 14) Subtype.val).det := by
  let D := Matrix.diagonal fun i => if i ∈ S then (1:ℝ) else 0
  have he : LinearMap.toMatrix b₁₄ b₁₄ (project S).toLinearMap = D :=
    LinearMap.toMatrix_toLin b₁₄ b₁₄ D
  rw [← Matrix.det_piecewise_one_eq_submatrix_det, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix b₁₄, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    map_add, map_add, LinearMap.toMatrix_comp b₁₄ b₁₄ b₁₄, he,
    show (Id₁₄).toLinearMap = LinearMap.id from rfl, LinearMap.toMatrix_id]
  congr 1
  ext i j
  by_cases hi : i ∈ S <;> simp [D, Matrix.diagonal_mul, Matrix.row, Finset.piecewise, hi]

private theorem diagonal_minor (s : Spectrum) (S : Finset (Fin 14)) :
    ((Matrix.diagonal s).submatrix (Subtype.val : S → Fin 14) Subtype.val).det = ∏ i ∈ S, s i := by
  have he : (Matrix.diagonal s).submatrix (Subtype.val : S → Fin 14) Subtype.val =
      Matrix.diagonal fun i : S => s i := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Subtype.ext_iff]
  rw [he, Matrix.det_diagonal, Finset.prod_coe_sort]

theorem seven_sum (s : Spectrum) (M : Matrix (Fin 14) (Fin 14) ℝ)
    (he : (Matrix.diagonal s).charpoly = M.charpoly) :
    (∑ S ∈ slots, ∏ i ∈ S, s i) =
      ∑ S ∈ slots, (M.submatrix (Subtype.val : S → Fin 14) Subtype.val).det := by
  have hc := congrArg (fun p => p.coeff (Fintype.card (Fin 14) - 7)) he
  have h7 : 7 ≤ Fintype.card (Fin 14) := by simp
  rw [Matrix.charpoly_coeff_eq_sum_minors _ _ h7,
    Matrix.charpoly_coeff_eq_sum_minors _ _ h7] at hc
  have h := mul_left_cancel₀ (show (-1:ℝ)^7 ≠ 0 by norm_num) hc
  simpa only [diagonal_minor, slots_eq] using h

theorem near_identity (B : Endomorphism) (hs : B.toLinearMap.IsSymmetric)
    (hb : ‖B‖ ≤ 1) : (Id₁₄+B).toLinearMap.IsPositive := by
  refine ⟨LinearMap.IsSymmetric.id.add hs, fun x => ?_⟩
  change 0 ≤ ⟪x + B x, x⟫
  rw [inner_add_left, real_inner_self_eq_norm_sq]
  have h := (B.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hb)
  have h' := (abs_real_inner_le_norm (B x) x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  linarith only [(abs_le.mp h').1]

/-- At `I+B`, the seven-product average minus one equals a fixed average of
Jacobian differences. This does not assume the matrix is diagonal. -/
theorem seven_identity (B : Endomorphism) (hs : B.toLinearMap.IsSymmetric) (hb : ‖B‖ ≤ 1) :
    deltaSeven (signed (Id₁₄+B)) =
      ∑ S : slots, (slots.card : ℝ)⁻¹ * ((Id₁₄ + (project S).comp B).det - 1) := by
  let A := Id₁₄+B
  let M := LinearMap.toMatrix b₁₄ b₁₄ A.toLinearMap
  have he : (Matrix.diagonal (signed A)).charpoly = M.charpoly :=
    (charpoly_signed_of_positive A (near_identity B hs hb)).symm.trans
      (LinearMap.charpoly_toMatrix _ b₁₄).symm
  rw [deltaSeven, Finset.sum_coe_sort slots (fun S =>
    (slots.card : ℝ)⁻¹ * ((Id₁₄ + (project S).comp B).det - 1)), ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp_rw [projected_det]
  exact congrArg (fun x : ℝ => (slots.card : ℝ)⁻¹ * (x - ∑ _S ∈ slots, (1:ℝ))) (seven_sum _ _ he)

end CasseseChecks
