module

public import Checks.Question
public import Checks.Generic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Signed diagonal reduction, including the rank-thirteen stratum. The
left isometry is extended from the range of the diagonal, then oriented
by a reflection fixing that range if the last singular value vanishes. -/

@[expose] public section

open Filter Topology Matrix Finset
open scoped RealInnerProductSpace

namespace CasseseChecks

open Exterior

def Chamber (s : Spectrum) : Prop :=
  StrictAnti (fun i => |s i|) ∧ ∀ i, i ≠ 13 → 0 < s i

theorem Chamber.near {s : Spectrum} (hs : Chamber s) : ∀ᶠ v in 𝓝 s, Chamber v := by
  have ht (i : Fin 14) : Tendsto (fun v : Spectrum => v i) (𝓝 s) (𝓝 (s i)) :=
    (continuous_apply i).tendsto _
  unfold Chamber StrictAnti
  apply Eventually.and
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
    exact (ht j).abs.eventually_lt (ht i).abs (hs.1 hij)
  · exact eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      (ht i).eventually (lt_mem_nhds (hs.2 i hi))

theorem Chamber.sq_ne {s : Spectrum} (hs : Chamber s) {i j : Fin 14} (h : i ≠ j) :
    s i ^ 2 ≠ s j ^ 2 := fun e => hs.1.injective.ne h
      ((sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs]))

theorem Simple.chamber {A : Endomorphism} (ha : Simple A) : Chamber (signed A) := by
  have habs (i : Fin 14) : |signed A i| = A.toLinearMap.singularValues i := by
    unfold signed
    split <;> simp only [abs_neg, abs_of_nonneg (A.toLinearMap.singularValues_nonneg _)]
  have hmono : StrictAnti (fun i => |signed A i|) := by
    intro i j hij
    simp only [habs]
    exact lt_of_le_of_ne (A.toLinearMap.singularValues_antitone hij.le) (ha.ne hij.ne')
  refine ⟨hmono, fun i hi => ?_⟩
  have h : (13 : Fin 14) > i := by omega
  have hp : 0 < |signed A i| := (abs_nonneg _).trans_lt (hmono h)
  rwa [habs, ← show signed A i = A.toLinearMap.singularValues i by simp [signed, hi]] at hp

namespace SVD

private noncomputable abbrev e₀ := EuclideanSpace.basisFun (Fin 14) ℝ
private noncomputable abbrev b₀ := e₀.toBasis

private theorem signed_mul (A : Endomorphism) : (∏ i, signed A i) = A.det := by
  let M := LinearMap.toMatrix b₀ b₀ A.toLinearMap
  have hm : asMap M = A := by
    unfold M; rw [asMap, Matrix.toLin_toMatrix]; rfl
  have h := signed_product M
  rw [hm] at h
  unfold M at h
  rw [LinearMap.det_toMatrix] at h
  exact h

theorem signed_diagonal {s : Spectrum} (hs : Chamber s) :
    signed (asMap (diagonal s)) = s := by
  let D := asMap (diagonal s)
  let T := D.toLinearMap
  have hgram : T.isSymmetric_adjoint_comp_self.eigenvalues dim = fun i => s i ^ 2 := by
    apply sorted_diagonal
    · intro i j hij
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs.1.antitone hij) 2
    have he : LinearMap.toMatrix b₀ b₀ T = diagonal s := LinearMap.toMatrix_toLin b₀ b₀ _
    rw [← LinearMap.charpoly_toMatrix _ b₀, LinearMap.toMatrix_comp b₀ b₀ b₀,
      LinearMap.toMatrix_adjoint, he, conjTranspose_eq_transpose_of_trivial,
      diagonal_transpose, diagonal_mul_diagonal]
    simp only [sq]
  have h₁ (i : Fin 14) (hi : i ≠ 13) : signed D i = s i := by
    simp only [signed, hi, false_and, ↓reduceIte]
    exact (sq_eq_sq₀ (T.singularValues_nonneg i) (hs.2 i hi).le).mp
      ((T.sq_singularValues_fin dim i).trans (congrFun hgram i))
  funext i
  by_cases hi : i = 13
  · subst i
    have h := signed_product (diagonal s)
    change (∏ j, signed D j) = _ at h
    rw [det_diagonal, ← prod_erase_mul _ _ (mem_univ 13),
      ← prod_erase_mul _ s (mem_univ 13), prod_congr (s₂ := univ.erase 13) rfl
      (fun j hj => h₁ j (mem_erase.mp hj).1)] at h
    exact mul_left_cancel₀ (prod_ne_zero_iff.mpr fun j hj => (hs.2 j (mem_erase.mp hj).1).ne') h
  exact h₁ _ hi

private theorem extend (D T : Space →ₗ[ℝ] Space)
    (h : ∀ x y, ⟪D x, D y⟫ = ⟪T x, T y⟫) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, U (T x) = D x := by
  obtain ⟨p,hp⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict
    (LinearMap.range_eq_top.mpr D.surjective_rangeRestrict)
  have he (x : LinearMap.range D) : D (p x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hp x)
  have hi (x y : LinearMap.range D) : ⟪(T ∘ₗ p) x, (T ∘ₗ p) y⟫ = ⟪x, y⟫ := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h, he, he]; rfl
  let L := (T ∘ₗ p).isometryOfInner hi
  let U := L.extend.toLinearIsometryEquiv rfl
  refine ⟨U.symm, fun x => U.symm_apply_eq.mpr ?_⟩
  change T x = L.extend (D.rangeRestrict x : LinearMap.range D).val
  rw [L.extend_apply]
  change T x = T (p (D.rangeRestrict x))
  rw [← sub_eq_zero, ← map_sub, ← inner_self_eq_zero (𝕜 := ℝ), ← h, map_sub, he]
  simp

private theorem det_sq (U : Space ≃ₗᵢ[ℝ] Space) : LinearMap.det U.toLinearMap ^ 2 = 1 := by
  let M := LinearMap.toMatrix b₀ b₀ U.toLinearMap
  have h : M ∈ orthogonalGroup (Fin 14) ℝ := U.toMatrix_mem_unitaryGroup e₀ e₀
  have ht := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).mp h)
  rw [det_mul, det_transpose, ← sq, det_one] at ht
  rwa [← LinearMap.det_toMatrix b₀]

private theorem frames (A : Endomorphism) (ha : Simple A) :
    ∃ U V : Space ≃ₗᵢ[ℝ] Space, LinearMap.det U.toLinearMap * LinearMap.det V.toLinearMap = 1 ∧
      ∀ x, U (A (V x)) = asMap (diagonal (signed A)) x := by
  let D := (asMap (diagonal (signed A))).toLinearMap
  have hd (i) : D (e₀ i) = signed A i • e₀ i := by
    change (toLin b₀ b₀ (diagonal (signed A))) (b₀ i) = _
    rw [toLin_self]; simp [diagonal_apply, ite_smul]
  let h := A.toLinearMap.isSymmetric_adjoint_comp_self
  let q := h.eigenvectorBasis dim
  let V := e₀.equiv q (Equiv.refl _)
  let T := A.toLinearMap ∘ₗ V.toLinearMap
  have hi (i j) : ⟪D (e₀ i), D (e₀ j)⟫ = ⟪T (e₀ i), T (e₀ j)⟫ := by
    have hT (i) : T (e₀ i) = A.toLinearMap (q i) :=
      congrArg A (e₀.equiv_apply_basis q (Equiv.refl _) i)
    have hj : LinearMap.adjoint A.toLinearMap (A.toLinearMap (q j)) =
        h.eigenvalues dim j • q j := h.apply_eigenvectorBasis dim j
    rw [hd, hd, hT, hT, ← LinearMap.adjoint_inner_right, hj, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, e₀.inner_eq_ite, q.inner_eq_ite]
    split
    · subst j
      rw [mul_one, mul_one, ← sq, ← A.toLinearMap.sq_singularValues_fin dim i]
      unfold signed; split <;> simp
    · simp
  have hinner (x y : Space) : ⟪D x, D y⟫ = ⟪T x, T y⟫ := by
    rw [← e₀.sum_repr' x, ← e₀.sum_repr' y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hi]
  obtain ⟨U,hU⟩ := extend D T hinner
  have hsign : LinearMap.det U.toLinearMap * LinearMap.det V.toLinearMap = 1 ∨
      LinearMap.det U.toLinearMap * LinearMap.det V.toLinearMap = -1 :=
    sq_eq_one_iff.mp (by rw [mul_pow, det_sq, det_sq, one_mul])
  rcases hsign with hsign | hsign
  · exact ⟨U,V,hsign,hU⟩
  have hm : U.toLinearMap ∘ₗ A.toLinearMap ∘ₗ V.toLinearMap = D := LinearMap.ext hU
  have hn := congrArg (fun f => LinearMap.det f) hm
  rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, hsign] at hn
  have hdet : LinearMap.det D = ∏ i, signed A i :=
    (LinearMap.det_toLin b₀ (diagonal (signed A))).trans det_diagonal
  have hzero : (∏ i, signed A i) = 0 := by
    rw [hdet, show LinearMap.det A.toLinearMap = _ from (signed_mul A).symm] at hn
    linarith
  obtain ⟨i,_,hz⟩ := prod_eq_zero_iff.mp hzero
  have : i = 13 := Classical.byContradiction fun h' => (ha.chamber.2 i h').ne' hz
  subst i
  let J := (ℝ ∙ e₀ 13)ᗮ.reflection
  have hJ : LinearMap.det J.toLinearMap = -1 := by
    unfold J
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (e₀.orthonormal.ne_zero 13), pow_one]
  refine ⟨U.trans J, V, ?_, fun x => ?_⟩
  · change LinearMap.det (J.toLinearMap ∘ₗ U.toLinearMap) * _ = 1
    rw [LinearMap.det_comp, mul_assoc, hsign, hJ, neg_mul_neg, one_mul]
  change J (U (T x)) = D x
  rw [hU]
  apply (Submodule.reflection_eq_self_iff _).mpr
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← e₀.sum_repr' x]
  simp only [map_sum, map_smul, hd, inner_sum, real_inner_smul_right, e₀.inner_eq_ite]
  apply sum_eq_zero
  intro i _
  split
  · subst i; rw [hz, zero_mul, mul_zero]
  · rw [mul_zero, mul_zero]

/-- In the two frames a rank-one increment is still an outer product.
The same frames work for the entire pencil, including through determinant zero. -/
theorem pencil (A B : Endomorphism) (ha : Simple A)
    (hb : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1) :
    ∃ u v : Spectrum, ∀ t : ℝ, signed (A + t • B) =
      signed (asMap (diagonal (signed A) + t • vecMulVec u v)) := by
  obtain ⟨U,V,hs,h⟩ := frames A ha
  obtain ⟨b,_,hB⟩ := finrank_eq_one_iff'.mp hb
  choose v hv using fun j : Fin 14 => hB ⟨B (V (e₀ j)), _, rfl⟩
  let u : Spectrum := fun i => ⟪e₀ i, U b⟫
  have hvec (x : Space) : U (B (V x)) = asMap (vecMulVec u v) x := by
    have ht : U.toLinearMap ∘ₗ B.toLinearMap ∘ₗ V.toLinearMap =
        (asMap (vecMulVec u v)).toLinearMap := by
      apply b₀.ext
      intro j
      have hj : v j • (b:Space) = B (V (e₀ j)) := congrArg Subtype.val (hv j)
      change U (B (V (e₀ j))) = (toLin b₀ b₀ _) (b₀ j)
      rw [← hj, map_smul, toLin_self, ← e₀.sum_repr' (U b)]
      simp only [smul_sum, smul_smul, u, vecMulVec_apply, mul_comm]
      rfl
    exact LinearMap.congr_fun ht x
  refine ⟨u,v,fun t => ?_⟩
  rw [← signed_frames U V hs]
  apply congrArg signed
  ext1 x
  change U (A (V x) + t • B (V x)) = _
  rw [map_add, map_smul, h, hvec]
  simp only [asMap, map_add, map_smul]; rfl

end SVD
end CasseseChecks
