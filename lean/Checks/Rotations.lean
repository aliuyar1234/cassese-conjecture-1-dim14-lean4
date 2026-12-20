module

public import Checks.Boundary
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.Positivity

/-! Ordered signed singular values on Euclidean fourteen-space. Left and
right isometries are independent. Only rotations preserve the orientation
individually. The sign of a scalar disappears because the dimension is even. -/

@[expose] public section

open Module

namespace CasseseChecks

abbrev Spectrum := Fin 14 → ℝ

noncomputable def signed (A : Endomorphism) (i : Fin 14) : ℝ :=
  let s := A.toLinearMap.singularValues i
  if i = 13 ∧ A.det < 0 then -s else s

theorem dim : finrank ℝ Space = 14 := by simp [Space]

private theorem rotations (U V : Space ≃ₗᵢ[ℝ] Space) (A : Space →ₗ[ℝ] Space) (i : Fin 14) :
    (U.toLinearMap ∘ₗ A ∘ₗ V.toLinearMap).singularValues i = A.singularValues i := by
  let B := U.toLinearMap ∘ₗ A ∘ₗ V.toLinearMap
  have hg : LinearMap.adjoint B ∘ₗ B =
      V.symm.toLinearEquiv.conj (LinearMap.adjoint A ∘ₗ A) := by
    unfold B
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, U.adjoint_toLinearMap_eq_symm,
      V.adjoint_toLinearMap_eq_symm, LinearEquiv.conj_apply]
    ext x
    simp
  have he := (B.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff dim
    A.isSymmetric_adjoint_comp_self dim).mpr (by rw [hg, LinearEquiv.charpoly_conj])
  rw [B.singularValues_fin dim, A.singularValues_fin dim, he]

theorem signed_frames (U V : Space ≃ₗᵢ[ℝ] Space)
    (h : LinearMap.det U.toLinearMap * LinearMap.det V.toLinearMap = 1) (A : Endomorphism) :
    signed ((U : Endomorphism).comp (A.comp (V : Endomorphism))) = signed A := by
  funext i
  have hd : ((U : Endomorphism).comp (A.comp (V : Endomorphism))).det = A.det := by
    change LinearMap.det (U.toLinearMap ∘ₗ A.toLinearMap ∘ₗ V.toLinearMap) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, h, mul_one]
  unfold signed
  rw [hd, show ((U : Endomorphism).comp (A.comp (V : Endomorphism))).toLinearMap =
    U.toLinearMap ∘ₗ A.toLinearMap ∘ₗ V.toLinearMap from rfl, rotations]

/-- No relation between `U` and `V` other than the two special orthogonal
membership conditions. This includes singular matrices. -/
theorem signed_rotations (U V : Space ≃ₗᵢ[ℝ] Space)
    (hU : LinearMap.det U.toLinearMap = 1) (hV : LinearMap.det V.toLinearMap = 1)
    (A : Endomorphism) :
    signed ((U : Endomorphism).comp (A.comp (V : Endomorphism))) = signed A :=
  signed_frames U V (by rw [hU, hV, one_mul]) A

theorem sorted_diagonal (T : Space →ₗ[ℝ] Space) (hT : T.IsSymmetric)
    (d : Spectrum) (hd : Antitone d) (hchar : T.charpoly = (Matrix.diagonal d).charpoly) :
    hT.eigenvalues dim = d := by
  have hr : T.charpoly.roots = Multiset.map (RCLike.ofReal (K := ℝ) ∘ d) Finset.univ.val := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  rw [← List.ofFn_inj, ← hT.sort_roots_charpoly_eq_eigenvalues]
  simp_rw [hr, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    Function.comp_def, RCLike.ofReal_re, Multiset.coe_sort]
  convert List.mergeSort_of_pairwise ?_
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hd.sortedGE_ofFn

section Continuity

open Filter Topology

private theorem eigen_bound (A : Endomorphism) (h : A.toLinearMap.IsSymmetric) :
    ‖h.eigenvalues dim‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  let v := h.eigenvectorBasis dim i
  have hv : ‖v‖ = 1 := OrthonormalBasis.norm_eq_one _ i
  have he : A v = h.eigenvalues dim i • v := h.apply_eigenvectorBasis dim i
  simpa only [he, norm_smul, hv, mul_one] using A.le_opNorm v

private theorem diagonal_eval (d : Spectrum) (r : ℝ) :
    Polynomial.eval r (Matrix.diagonal d).charpoly = ∏ i, (r - d i) := by
  simp [Matrix.charpoly_diagonal, Polynomial.eval_prod]

private theorem eigen_cont (g : Endomorphism → Endomorphism) (hg : Continuous g)
    (hs : ∀ A, (g A).toLinearMap.IsSymmetric) : Continuous (fun A => (hs A).eigenvalues dim) := by
  apply continuous_iff_seqContinuous.mpr
  intro f A hf
  apply (isCompact_closedBall (0 : Spectrum) (‖g A‖ + 1)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [((hg.tendsto A).comp hf).norm.eventually
      (gt_mem_nhds (lt_add_one ‖g A‖))] with j hj
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (eigen_bound _ (hs (f j))).trans hj.le
  intro d _ hd
  obtain ⟨φ,hφ,hlim⟩ := hd.tendsto_subseq
  symm
  apply sorted_diagonal _ (hs A)
  · intro i j hij
    exact le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp hlim j) (tendsto_pi_nhds.mp hlim i)
      (fun t => (hs (f (φ t))).eigenvalues_antitone dim hij)
  apply Polynomial.funext
  intro r
  let p := fun B : Endomorphism => (r • ContinuousLinearMap.id ℝ Space - g B).det
  have hp : Continuous p := ContinuousLinearMap.continuous_det.comp (continuous_const.sub hg)
  have hq : Continuous (fun x : Spectrum => ∏ i, (r-x i)) := by fun_prop
  have he (B : Endomorphism) : Polynomial.eval r (g B).toLinearMap.charpoly = p B := by
    rw [LinearMap.eval_charpoly]; rfl
  rw [he, diagonal_eval]
  apply tendsto_nhds_unique_of_eventuallyEq ((hp.tendsto A).comp (hf.comp hφ.tendsto_atTop))
    ((hq.tendsto d).comp hlim)
  filter_upwards with j
  change p (f (φ j)) = ∏ i, (r - (hs (f (φ j))).eigenvalues dim i)
  rw [← he, ← diagonal_eval, (hs _).charpoly_eq dim, Matrix.charpoly_diagonal]
  rfl

private noncomputable def gram (A : Endomorphism) := (ContinuousLinearMap.adjoint A).comp A

private theorem gram_symm (A : Endomorphism) : (gram A).toLinearMap.IsSymmetric := by
  simpa only [gram, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.adjoint_toLinearMap]
    using A.toLinearMap.isSymmetric_adjoint_comp_self

/-- Continuity through all collisions and across determinant zero. The sorted
Gram spectrum has unique subsequential limits by its characteristic polynomial. -/
theorem signed_continuous : Continuous signed := by
  apply continuous_pi
  intro i
  have hv : Continuous (fun A : Endomorphism => A.toLinearMap.singularValues (i : ℕ)) := by
    have he (A : Endomorphism) : A.toLinearMap.singularValues (i : ℕ) =
        √((gram_symm A).eigenvalues dim i) := by
      rw [LinearMap.singularValues_fin _ dim]
      simp only [gram, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.adjoint_toLinearMap]
    simp_rw [he]
    have hg : Continuous gram := ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id
    exact ((continuous_apply i).comp (eigen_cont gram hg gram_symm)).sqrt
  by_cases hi : i = 13
  · subst i
    have hdet : Continuous (fun A : Endomorphism => A.det) := ContinuousLinearMap.continuous_det
    have hboundary (A : Endomorphism) (hA : (0:ℝ) = A.det) :
        A.toLinearMap.singularValues 13 = -A.toLinearMap.singularValues 13 := by
      have h : A.toLinearMap.singularValues 13 = 0 := by
        by_contra hn
        apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hA.symm
        apply LinearMap.ker_eq_bot.mpr
        rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, dim]
        intro j hj
        exact ((A.toLinearMap.singularValues_pos_iff_ne_zero 13).mpr hn).trans_le
          (A.toLinearMap.singularValues_antitone (by omega : j ≤ 13))
      rw [h, neg_zero]
    simpa only [signed, true_and, ite_not, ← not_le, Pi.neg_apply] using
      (hv.if_le hv.neg continuous_const hdet hboundary)
  · simpa only [signed, hi, false_and, ↓reduceIte] using hv

end Continuity

private theorem signed_of_positive (A : Endomorphism) (hp : A.toLinearMap.IsPositive) :
    signed A = hp.isSymmetric.eigenvalues dim := by
  let T := A.toLinearMap
  have h := hp.isSymmetric
  let d := h.eigenvalues dim
  let b := (h.eigenvectorBasis dim).toBasis
  have hm : LinearMap.toMatrix b b T = Matrix.diagonal d := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h.toMatrix_eigenvectorBasis dim
  have he : T.isSymmetric_adjoint_comp_self.eigenvalues dim = fun i => d i * d i := by
    apply sorted_diagonal
    · intro i j hij
      have hij' := h.eigenvalues_antitone dim hij
      exact mul_le_mul hij' hij' (hp.nonneg_eigenvalues dim j) (hp.nonneg_eigenvalues dim i)
    rw [← LinearMap.charpoly_toMatrix _ b, show LinearMap.adjoint T = T from hp.adjoint_eq,
      LinearMap.toMatrix_comp b b b, hm, Matrix.diagonal_mul_diagonal]
  have hd : 0 ≤ A.det := by
    rw [ContinuousLinearMap.det, h.det_eq_prod_eigenvalues dim]
    exact Finset.prod_nonneg fun i _ => hp.nonneg_eigenvalues dim i
  funext i
  simp only [signed, not_lt.mpr hd, and_false, ↓reduceIte]
  rw [T.singularValues_fin dim, he]
  change √(d i * d i) = d i
  rw [← sq, Real.sqrt_sq (show 0 ≤ d i from hp.nonneg_eigenvalues dim i)]

/-- On the positive semidefinite cone the signed singular values give the
ordinary characteristic polynomial, including multiplicities. -/
theorem charpoly_signed_of_positive (A : Endomorphism) (hp : A.toLinearMap.IsPositive) :
    A.toLinearMap.charpoly = (Matrix.diagonal (signed A)).charpoly := by
  rw [signed_of_positive A hp, hp.isSymmetric.charpoly_eq dim, Matrix.charpoly_diagonal]
  rfl

noncomputable def sym (A : Endomorphism) := (2:ℝ)⁻¹ • (A + ContinuousLinearMap.adjoint A)

theorem sym_symm (A : Endomorphism) : (sym A).toLinearMap.IsSymmetric := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mp
  unfold sym
  rw [map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm A]
  simp

/-- Ordinary decreasing eigenvalues of the symmetric part, for the Hessian test. -/
noncomputable def ordinary (A : Endomorphism) := (sym_symm A).eigenvalues dim

theorem ordinary_continuous : Continuous ordinary :=
  eigen_cont sym (by unfold sym; fun_prop) sym_symm

theorem ordinary_smul (t : ℝ) (ht : 0 ≤ t) (A : Endomorphism) :
    ordinary (t • A) = t • ordinary A := by
  have he : sym (t • A) = t • sym A := by
    unfold sym
    rw [map_smulₛₗ, smul_comm t, smul_add t]
    simp
  apply sorted_diagonal _ (sym_symm _)
  · exact fun _ _ hij => mul_le_mul_of_nonneg_left ((sym_symm A).eigenvalues_antitone dim hij) ht
  rw [he, ContinuousLinearMap.toLinearMap_smul,
    ← LinearMap.charpoly_toMatrix _ ((sym_symm A).eigenvectorBasis dim).toBasis,
    map_smul, (sym_symm A).toMatrix_eigenvectorBasis, RCLike.ofReal_real_eq_id, Function.id_comp,
    Matrix.diagonal_smul]
  rfl

theorem signed_add_identity (A : Endomorphism) (hs : A.toLinearMap.IsSymmetric)
    (hp : (ContinuousLinearMap.id ℝ Space + A).toLinearMap.IsPositive) :
    signed (ContinuousLinearMap.id ℝ Space + A) = fun i => 1 + ordinary A i := by
  have he : sym A = A := by
    rw [sym, hs.clm_adjoint_eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [signed_of_positive _ hp]
  apply sorted_diagonal
  · exact fun _ _ hij => add_le_add_right ((sym_symm A).eigenvalues_antitone dim hij) _
  have h : A.toLinearMap = (sym A).toLinearMap := by rw [he]
  rw [ContinuousLinearMap.toLinearMap_add, h,
    ← LinearMap.charpoly_toMatrix _ ((sym_symm A).eigenvectorBasis dim).toBasis,
    map_add, show (ContinuousLinearMap.id ℝ Space).toLinearMap = LinearMap.id from rfl,
    LinearMap.toMatrix_id, (sym_symm A).toMatrix_eigenvectorBasis,
    RCLike.ofReal_real_eq_id, Function.id_comp, ← Matrix.diagonal_one, Matrix.diagonal_add]
  rfl

private theorem scaled (t : ℝ) (A : Space →ₗ[ℝ] Space) (i : Fin 14) :
    (t • A).singularValues i = |t| * A.singularValues i := by
  have h := A.isSymmetric_adjoint_comp_self
  have hg : LinearMap.adjoint (t • A) ∘ₗ (t • A) = t^2 • (LinearMap.adjoint A ∘ₗ A) := by
    rw [map_smulₛₗ, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, sq]
    simp
  have he : (t • A).isSymmetric_adjoint_comp_self.eigenvalues dim = t^2 • h.eigenvalues dim := by
    apply sorted_diagonal
    · exact fun _ _ hij => mul_le_mul_of_nonneg_left (h.eigenvalues_antitone dim hij) (sq_nonneg t)
    rw [hg, ← LinearMap.charpoly_toMatrix _ (h.eigenvectorBasis dim).toBasis,
      map_smul, h.toMatrix_eigenvectorBasis, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.diagonal_smul]
  rw [LinearMap.singularValues_fin _ dim, LinearMap.singularValues_fin _ dim, he,
    Pi.smul_apply, smul_eq_mul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem signed_smul (t : ℝ) (A : Endomorphism) : signed (t • A) = |t| • signed A := by
  funext i
  by_cases ht : t = 0
  · subst t
    simp [signed, zero_smul ℝ (A := Endomorphism)]
  have hd : (t • A).det < 0 ↔ A.det < 0 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, dim]
    simpa only [mul_zero] using mul_lt_mul_iff_right₀ (b := A.det) (c := 0)
      (Even.pow_pos (by decide : Even 14) ht)
  simp only [signed, Pi.smul_apply, smul_eq_mul, hd, ContinuousLinearMap.toLinearMap_smul, scaled]
  split <;> simp

private theorem unit_singular (U : Space ≃ₗᵢ[ℝ] Space) (i : Fin 14) :
    U.toLinearMap.singularValues i = 1 := by
  have hg : LinearMap.adjoint U.toLinearMap ∘ₗ U.toLinearMap = LinearMap.id := by
    rw [U.adjoint_toLinearMap_eq_symm]
    ext x
    simp
  have h := U.toLinearMap.isSymmetric_adjoint_comp_self
  have he : h.eigenvalues dim = fun _ => 1 := by
    apply sorted_diagonal _ _ _ antitone_const
    rw [hg, ← LinearMap.charpoly_toMatrix _ (h.eigenvectorBasis dim).toBasis, LinearMap.toMatrix_id]
    rfl
  rw [LinearMap.singularValues_fin _ dim, he, Real.sqrt_one]

theorem signed_identity : signed (ContinuousLinearMap.id ℝ Space) = fun _ => 1 := by
  have hd : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  funext i
  simp only [signed, hd, not_lt.mpr zero_le_one, and_false, ↓reduceIte]
  exact unit_singular (LinearIsometryEquiv.refl ℝ Space) i

theorem signed_mirror (x : Space) (hx : x ≠ 0) :
    signed (mirror x) = fun i => if i = 13 then -1 else 1 := by
  have hd : (mirror x).det = -1 := by
    change LinearMap.det (ℝ ∙ x)ᗮ.reflection.toLinearMap = _
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hx, pow_one]
  funext i
  have hu : (mirror x).toLinearMap.singularValues i = 1 := unit_singular (ℝ ∙ x)ᗮ.reflection i
  simp [signed, hd, hu]

end CasseseChecks
