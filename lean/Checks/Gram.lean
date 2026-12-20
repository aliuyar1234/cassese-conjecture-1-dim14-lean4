module

public import Checks.Minors
public import Checks.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square of `Ψ` along a rank-one line. The proof uses Gram determinants
instead of differentiating frames, so singular matrices and collisions are allowed. -/

@[expose] public section

open Equiv Finset Matrix

namespace CasseseChecks.Exterior

open Shape

/-- Cauchy–Binet with ordered row selections. The selections with repetitions
contribute zero and each set of distinct rows occurs once per permutation. -/
theorem gram_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (B : Matrix κ ι ℝ) :
    (Fintype.card (Perm ι) : ℝ) * (Bᵀ * B).det = ∑ p : ι → κ, (B.submatrix p id).det^2 := by
  let d := fun p : ι → κ => (B.submatrix p id).det
  have h : (Bᵀ * B).det = ∑ p, d p * ∏ i, B (p i) i := by
    rw [det_apply']
    simp only [Matrix.mul_apply, transpose_apply, Fintype.prod_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    unfold d
    rw [← det_transpose, det_apply', sum_mul]
    simp only [transpose_apply, submatrix_apply, id_eq, prod_mul_distrib, mul_assoc]
  have hp (σ : Perm ι) : (Bᵀ * B).det =
      ∑ p, d p * (↑(↑(Perm.sign σ) : ℤ) * ∏ i, B (p (σ i)) i) := by
    rw [h, ← (σ.symm.arrowCongr (Equiv.refl κ)).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    change ((B.submatrix p id).submatrix σ id).det * (∏ i, B (p (σ i)) i) = _
    rw [det_permute, mul_comm _ (d p), mul_assoc]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine (sum_congr rfl (fun σ _ => hp σ)).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, sq]
  exact congrArg (d p * ·) (det_apply' (B.submatrix p id)).symm

abbrev Mat := Matrix (Fin 14) (Fin 14) ℝ

local notation "b₁₄" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 14) ℝ)

noncomputable def asMap (A : Mat) : Endomorphism :=
  (Matrix.toLin b₁₄ b₁₄ A).toContinuousLinearMap

private theorem gram_char (A : Mat) :
    (diagonal fun i => signed (asMap A) i ^ 2).charpoly = (Aᵀ * A).charpoly := by
  let T := (asMap A).toLinearMap
  have he : LinearMap.toMatrix b₁₄ b₁₄ T = A := LinearMap.toMatrix_toLin b₁₄ b₁₄ A
  have h : LinearMap.toMatrix b₁₄ b₁₄ (LinearMap.adjoint T ∘ₗ T) = Aᵀ * A := by
    rw [LinearMap.toMatrix_comp b₁₄ b₁₄ b₁₄, LinearMap.toMatrix_adjoint,
      he, conjTranspose_eq_transpose_of_trivial]
  have hs (i : Fin 14) : signed (asMap A) i ^ 2 =
      T.isSymmetric_adjoint_comp_self.eigenvalues dim i := by
    unfold signed
    split <;> simpa only [neg_sq] using T.sq_singularValues_fin dim i
  simp_rw [hs]
  rw [← h, LinearMap.charpoly_toMatrix, T.isSymmetric_adjoint_comp_self.charpoly_eq dim,
    charpoly_diagonal]
  rfl

theorem signed_product (A : Mat) : (∏ i, signed (asMap A) i) = A.det := by
  let T := (asMap A).toLinearMap
  have hd : (asMap A).det = A.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b₁₄]
    exact congrArg det (LinearMap.toMatrix_toLin b₁₄ b₁₄ A)
  have hsq : (diagonal fun i => signed (asMap A) i ^ 2).det = (Aᵀ * A).det := by
    rw [det_eq_sign_charpoly_coeff, gram_char, ← det_eq_sign_charpoly_coeff]
  rw [det_diagonal, det_mul, det_transpose, ← sq] at hsq
  have hs (i : Fin 14) : signed (asMap A) i ^ 2 = T.singularValues i ^ 2 := by
    unfold signed
    split <;> simp only [neg_sq] <;> rfl
  simp_rw [hs] at hsq
  rw [prod_pow] at hsq
  have hm := (sq_eq_sq₀ (prod_nonneg (fun i _ => T.singularValues_nonneg (i : Fin 14)))
    (abs_nonneg A.det)).mp (hsq.trans (sq_abs _).symm)
  by_cases h : A.det < 0
  · have hf (i : Fin 14) : signed (asMap A) i =
        (if i = 13 then (-1:ℝ) else 1) * T.singularValues i := by
      simp [signed, hd, h, T, ite_mul]
    simp_rw [hf, prod_mul_distrib, hm, abs_of_neg h]
    simp
  · simpa only [signed, hd, h, and_false, ↓reduceIte, abs_of_nonneg (not_lt.mp h)] using hm

noncomputable def psi (A : Mat) := minorNorm (signed (asMap A))

noncomputable def entry (A : Mat) (S : Finset (Fin 14)) (p : S → Fin 14) :=
  (A.submatrix p Subtype.val).det

private theorem gram_slot (A : Mat) (S : Finset (Fin 14)) :
    ((Aᵀ * A).submatrix (Subtype.val : S → Fin 14) Subtype.val).det =
      (∑ p, (entry A S p)^2) / (Fintype.card (Perm S) : ℝ) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact gram_sum (A.submatrix id (Subtype.val : S → Fin 14))

/-- Exact signed-spectrum identity, including the sign of the determinant. -/
theorem psi_square (A : Mat) : (psi A)^2 = A.det/2 + (2*(slots.card : ℝ))⁻¹ *
    (∑ S ∈ slots, (∑ p, (entry A S p)^2) / (Fintype.card (Perm S) : ℝ)) := by
  let s := signed (asMap A)
  have he (S : Finset (Fin 14)) : ((part s S + part s Sᶜ)/2)^2 =
      A.det/2 + ((part s S)^2 + (part s Sᶜ)^2)/4 := by
    have h : part s S * part s Sᶜ = A.det := (prod_mul_prod_compl S s).trans (signed_product A)
    linarith only [h]
  have hs : (∑ S ∈ slots, (part s S)^2) =
      ∑ S ∈ slots, (∑ p, (entry A S p)^2) / (Fintype.card (Perm S) : ℝ) := by
    have h := seven_sum _ _ (gram_char A)
    simp_rw [gram_slot, prod_pow] at h
    exact h
  rw [psi, minorNorm, Real.sq_sqrt (by positivity)]
  rw [sum_congr rfl (fun S _ => he S), sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div,
    sum_add_distrib, complement_sum (fun S => (part s S)^2), hs]
  have hn := slots_pos
  field_simp
  ring

noncomputable def leading (A H : Mat) := (2*(slots.card : ℝ))⁻¹ *
  ∑ S ∈ slots, (∑ p, (entry (A+H) S p - entry A S p)^2) / (Fintype.card (Perm S) : ℝ)

theorem leading_nonneg (A H : Mat) : 0 ≤ leading A H := by
  unfold leading
  positivity

/-- All minors are affine and the determinant has no quadratic part. -/
theorem psi_line (A : Mat) (u v : Spectrum) :
    ∃ b : ℝ, ∀ t : ℝ, psi (A + t • vecMulVec u v)^2 =
      psi A ^ 2 + t*b + t^2 * leading A (vecMulVec u v) := by
  let H := vecMulVec u v
  let d := fun (S : Finset (Fin 14)) (p : S → Fin 14) => entry (A+H) S p - entry A S p
  have hm (t : ℝ) (S : Finset (Fin 14)) (p : S → Fin 14) :
      entry (A+t • H) S p ^ 2 = entry A S p ^ 2 + t*(2*entry A S p*d S p) + t^2*(d S p)^2 := by
    obtain ⟨b,hb⟩ := minor_affine A u v p (Subtype.val : S → Fin 14)
    have h₁ := hb 1
    rw [one_smul, one_mul] at h₁
    unfold d entry H
    rw [hb, h₁]
    ring
  let lin := fun S : Finset (Fin 14) => (∑ p, 2*entry A S p*d S p) / (Fintype.card (Perm S) : ℝ)
  have hs (t : ℝ) (S : Finset (Fin 14)) :
      (∑ p, entry (A+t • H) S p ^ 2) / (Fintype.card (Perm S) : ℝ) =
        (∑ p, entry A S p ^ 2) / (Fintype.card (Perm S) : ℝ) + t*lin S +
          t^2*((∑ p, d S p ^ 2) / (Fintype.card (Perm S) : ℝ)) := by
    simp_rw [hm t S, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc, lin]
  obtain ⟨b,hb⟩ : ∃ b : ℝ, ∀ t : ℝ, (A+t • H).det = A.det + t*b := minor_affine A u v id id
  refine ⟨b/2 + (2*(slots.card : ℝ))⁻¹ * ∑ S ∈ slots, lin S, fun t => ?_⟩
  rw [psi_square, psi_square, hb, sum_congr rfl (fun S _ => hs t S), sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold leading d H
  ring

end CasseseChecks.Exterior
