module

public import Checks.Refutation

/-! Standalone statement for reviewers: the type uses only Lean and Mathlib
objects. In particular the integral is finite and strictly negative. -/

public section

open Matrix MeasureTheory Set
open scoped NNReal

namespace CasseseChecks

local notation "𝕍" => EuclideanSpace ℝ (Fin 14)
local notation "𝕄" => Matrix (Fin 14) (Fin 14) ℝ
local notation "𝔹" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 14) ℝ)

theorem matrix_counterexample :
    ∃ ε > (0:ℝ), ∀ p : ℝ, 7 < p → p < 7 + ε →
      ∃ f : 𝕄 → ℝ,
        (∀ A B : 𝕄, B.rank = 1 → ConvexOn ℝ univ (fun t : ℝ => f (A + t • B))) ∧
        (∀ (t : ℝ) (A : 𝕄), f (t • A) = |t|^p * f A) ∧
        (∀ U V : 𝕄, U ∈ specialOrthogonalGroup (Fin 14) ℝ →
          V ∈ specialOrthogonalGroup (Fin 14) ℝ → ∀ A : 𝕄, f (U * A * V) = f A) ∧
        let Q := {x : 𝕍 | ∀ i, x i ∈ Icc (0:ℝ) 1}
        ∃ (u : 𝕍 → 𝕍) (L : ℝ≥0), LipschitzOnWith L u Q ∧
          (∀ x ∈ Q, (∃ i, x i = 0 ∨ x i = 1) → u x = 0) ∧
          let e := fun x => f (LinearMap.toMatrix 𝔹 𝔹 (fderivWithin ℝ u Q x).toLinearMap)
          IntegrableOn e Q ∧ (∫ x in Q, e x) < 0 := by
  obtain ⟨ε,hε,h⟩ := failure_interval
  refine ⟨ε,hε,fun p hp hp' => ?_⟩
  by_contra hn
  apply h p hp hp'
  intro f hline ht hrot Q u L hu hz
  apply le_of_not_gt
  intro hneg
  refine hn ⟨f,hline,ht,hrot,u,L,hu,hz,?_,hneg⟩
  by_contra hbad
  exact hneg.ne (integral_undef hbad)

end CasseseChecks
