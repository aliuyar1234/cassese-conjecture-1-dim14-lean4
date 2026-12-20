module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Affineness of all exterior-power entries on rank-one lines, including at
    singular matrices. -/

public section

open Matrix

namespace CasseseChecks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_affine (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    ∃ b : ℝ, ∀ t : ℝ, (A + t • vecMulVec u v).det = A.det + t*b := by
  by_cases h : ∀ i, u i = 0
  · have hu : vecMulVec u v = 0 := by ext i j; simp [vecMulVec, h]
    exact ⟨0, by simp [hu]⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  let c := fun j => if j = i then (0:ℝ) else -(u j)/(u i)
  let M : Matrix ι ι ℝ := of (fun j k => A j k + c j * A i k)
  have hci : c i = 0 := by simp [c]
  have hM : M.det = A.det := det_eq_of_forall_row_eq_smul_add_const c i hci (by intros; rfl)
  refine ⟨(M.updateRow i (u i • v)).det, fun t => ?_⟩
  have he : (M.updateRow i (M i + t • (u i • v))).det = (A + t • vecMulVec u v).det := by
    apply det_eq_of_forall_row_eq_smul_add_const c i hci
    intro j k
    by_cases hj : j = i
    · subst j
      simp [M, hci, vecMulVec]
    · rw [updateRow_ne hj]
      simp [M, c, hj, vecMulVec]
      field_simp
      ring
  rw [← he, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, hM]

theorem minor_affine {α β : Type*} (A : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ)
    (rows : ι → α) (cols : ι → β) :
    ∃ b : ℝ, ∀ t : ℝ, ((A + t • vecMulVec u v).submatrix rows cols).det =
      (A.submatrix rows cols).det + t*b :=
  det_affine (A.submatrix rows cols) (u ∘ rows) (v ∘ cols)

end CasseseChecks
