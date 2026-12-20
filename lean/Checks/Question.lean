module

public import Checks.Gram
public import Checks.Reduction
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Measure

/-! The question in matrix coordinates. Only values of `u` on the closed
cube are used. In particular we do not assume a Lipschitz extension or any
smoothness. The two rotations are unrelated elements of `SO(d)`. -/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace CasseseChecks

local notation:max "𝕍" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "𝕄" d:max => Matrix (Fin d) (Fin d) ℝ
local notation:max "𝔹" d:max => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)

/-- Cassese, arXiv:2608.03488v3, Conjecture 1, at fixed `d,p`. See
`Conjecture` for the quantifiers. The gradient matrix has output rows. -/
def Claim (d : ℕ) (p : ℝ) : Prop :=
  ∀ f : 𝕄 d → ℝ,
    (∀ (A B : 𝕄 d), B.rank = 1 → ConvexOn ℝ univ (fun t : ℝ => f (A + t • B))) →
    (∀ (t : ℝ) (A : 𝕄 d), f (t • A) = |t|^p * f A) →
    (∀ U V : 𝕄 d, U ∈ specialOrthogonalGroup (Fin d) ℝ →
      V ∈ specialOrthogonalGroup (Fin d) ℝ → ∀ A : 𝕄 d, f (U * A * V) = f A) →
    let Q := {x : 𝕍 d | ∀ i, x i ∈ Icc (0:ℝ) 1}
    ∀ (u : 𝕍 d → 𝕍 d) (L : ℝ≥0), LipschitzOnWith L u Q →
      (∀ x ∈ Q, (∃ i, x i = 0 ∨ x i = 1) → u x = 0) →
      0 ≤ ∫ x in Q, f (LinearMap.toMatrix (𝔹 d) (𝔹 d) (fderivWithin ℝ u Q x).toLinearMap)

def Conjecture : Prop := ∀ d : ℕ, 2 ≤ d → ∀ p : ℝ, 1 < p → Claim d p

open Exterior

theorem as_rotation (U : Mat) (h : U ∈ specialOrthogonalGroup (Fin 14) ℝ) :
    ∃ T : Space ≃ₗᵢ[ℝ] Space, LinearMap.det T.toLinearMap = 1 ∧ (T : Endomorphism) = asMap U := by
  obtain ⟨ho,hd⟩ := mem_specialOrthogonalGroup_iff.mp h
  have ht := (mem_orthogonalGroup_iff' _ _).mp ho
  let T := toLin (𝔹 14) (𝔹 14) U
  have hi : LinearMap.adjoint T ∘ₗ T = LinearMap.id := by
    unfold T
    rw [← toLin_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      ← toLin_mul, ht, toLin_one]
  have he (x y : Space) : ⟪T x, T y⟫ = ⟪x, y⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hi, LinearMap.id_apply]
  refine ⟨(T.isometryOfInner he).toLinearIsometryEquiv rfl, ?_, rfl⟩
  exact (LinearMap.det_toLin (𝔹 14) U).trans hd

theorem as_product (A B : Mat) : asMap (A * B) = (asMap A).comp (asMap B) := by
  rw [asMap, toLin_mul (𝔹 14) (𝔹 14) (𝔹 14)]
  rfl

/-- A witness on endomorphisms contradicts the original inequality on matrices.
The cube boundary has measure zero; no equality of derivatives there is needed. -/
theorem Counterexample.not_claim {p : ℝ} {f : Endomorphism → ℝ} (h : Counterexample p f) :
    ¬ Claim 14 p := by
  obtain ⟨⟨_, _, ht, hrot, u, L, hu, hzero, hneg⟩, hline⟩ := h
  let Q := {x : Space | ∀ i, x i ∈ Icc (0:ℝ) 1}
  have hQ : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Icc (𝕜 := ℝ) (0:ℝ) 1) (hx i) (hy i) ha hb hab
  have hae := interior_ae_eq_of_null_frontier (hQ.addHaar_frontier volume)
  have he : (∫ x in Q, (f ∘ asMap) (LinearMap.toMatrix (𝔹 14) (𝔹 14)
      (fderivWithin ℝ u Q x).toLinearMap)) = ∫ x in Q, f (fderiv ℝ u x) := by
    rw [← setIntegral_congr_set hae, ← setIntegral_congr_set (f := fun x => f (fderiv ℝ u x)) hae]
    apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro x hx
    dsimp only [Function.comp_apply, asMap]
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx), toLin_toMatrix]
    rfl
  intro hclaim
  apply hneg.not_ge
  rw [← he]
  refine hclaim (f ∘ asMap) ?_ ?_ ?_ u L hu.lipschitzOnWith ?_
  · intro A B hB
    rw [rank_eq_finrank_range_toLin B (𝔹 14) (𝔹 14)] at hB
    have hm (t : ℝ) : asMap (A + t • B) = asMap A + t • asMap B := by
      simp only [asMap, map_add, map_smul]
    simp_rw [Function.comp_apply, hm]
    exact hline (asMap A) (asMap B) hB
  · intro t A
    simp only [Function.comp_apply, asMap, map_smul, ht]
  · intro U V hU hV A
    obtain ⟨S,hS,heS⟩ := as_rotation U hU
    obtain ⟨T,hT,heT⟩ := as_rotation V hV
    rw [Function.comp_apply, Matrix.mul_assoc, as_product, as_product, ← heS, ← heT]
    exact hrot S T hS hT (asMap A)
  · rintro x _ ⟨i,hi⟩
    apply hzero x
    intro hx
    rcases hi with hi | hi
    · exact (hx i).1.ne hi.symm
    · exact (hx i).2.ne hi

theorem Counterexample.refutes {p : ℝ} {f : Endomorphism → ℝ} (h : Counterexample p f) :
    ¬ Conjecture := fun hc => h.not_claim (hc 14 (by decide) p h.1.1)

end CasseseChecks
