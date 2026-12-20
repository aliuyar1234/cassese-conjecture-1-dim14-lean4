module

public import Checks.Diagonal
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Smooth oriented singular frames by the inverse function theorem. At
`diag s` the differential of the chart below is the identity, even when
the signed last coordinate of `s` is zero. -/

@[expose] public section

open Filter Matrix NormedSpace Topology
open scoped Matrix.Norms.Operator

namespace CasseseChecks.SVD

open Exterior

noncomputable def turn (s : Spectrum) : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => Matrix.of fun i j => (s j*X i j + s i*X j i)/(s j^2-s i^2)
    map_add' := by intros; ext; simp only [of_apply, Matrix.add_apply]; ring
    map_smul' := by intros; ext; simp only [of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

noncomputable def other (s : Spectrum) : Mat →L[ℝ] Mat :=
  (turn s).comp (transposeLinearEquiv (Fin 14) (Fin 14) ℝ ℝ).toLinearMap.toContinuousLinearMap

theorem turn_apply (s : Spectrum) (X : Mat) (i j : Fin 14) :
    turn s X i j = (s j*X i j + s i*X j i)/(s j^2-s i^2) := rfl

theorem other_apply (s : Spectrum) (X : Mat) (i j : Fin 14) :
    other s X i j = (s j*X j i + s i*X i j)/(s j^2-s i^2) := rfl

theorem turn_skew (s : Spectrum) (X : Mat) : star (turn s X) = -turn s X := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [transpose_apply, Matrix.neg_apply, turn_apply, turn_apply, add_comm,
    ← neg_sub (s j^2), div_neg]

theorem other_skew (s : Spectrum) (X : Mat) : star (other s X) = -other s X := turn_skew s Xᵀ

theorem rotate_near (T : Mat →L[ℝ] Mat) (ht : ∀ X, star (T X) = -T X) :
    ∀ᶠ X in 𝓝 0, exp (T X) ∈ specialOrthogonalGroup (Fin 14) ℝ := by
  have hc : Continuous fun X => (exp (T X)).det := (exp_continuous.comp T.continuous).matrix_det
  have hp := (hc.tendsto 0).eventually (lt_mem_nhds (show (0:ℝ) < (exp (T 0)).det by simp))
  filter_upwards [hp] with X hX
  have h : exp (T X) ∈ orthogonalGroup (Fin 14) ℝ :=
    @exp_mem_unitary_of_mem_skewAdjoint Mat _ _ _ _ instContinuousStarMatrix _
      (skewAdjoint.mem_iff.mpr (ht X))
  refine mem_specialOrthogonalGroup_iff.mpr ⟨h,?_⟩
  have hs := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).mp h)
  rw [det_mul, det_transpose, ← sq, det_one] at hs
  exact (sq_eq_one_iff.mp hs).resolve_right (by change 0 < (exp (T X)).det at hX; linarith)

private noncomputable def diagPart : Mat →L[ℝ] Mat :=
  ((diagonalLinearMap (Fin 14) ℝ ℝ).comp (diagLinearMap (Fin 14) ℝ ℝ)).toContinuousLinearMap

private noncomputable def chart (s : Spectrum) (X : Mat) :=
  exp (turn s X) * (diagonal s + diagPart X) * exp ((-other s) X)

private theorem center (s : Spectrum) : chart s 0 = diagonal s := by simp [chart]

theorem smoothTurn (T : Mat →L[ℝ] Mat) : ContDiffAt ℝ 2 (fun X => exp (T X)) 0 :=
  (exp_analytic _).contDiffAt.comp 0 T.contDiff.contDiffAt

private theorem chart_smooth (s : Spectrum) : ContDiffAt ℝ 2 (chart s) 0 :=
  ((smoothTurn (turn s)).mul (contDiffAt_const.add diagPart.contDiff.contDiffAt)).mul
    (smoothTurn (-other s))

theorem turn_deriv (T : Mat →L[ℝ] Mat) : HasFDerivAt (fun X => exp (T X)) T 0 := by
  have h : HasFDerivAt exp (1 : Mat →L[ℝ] Mat) (T 0) := by rw [map_zero]; exact hasFDerivAt_exp_zero
  exact h.comp 0 T.hasFDerivAt

private theorem chart_deriv {s : Spectrum} (hs : Chamber s) :
    HasFDerivAt (chart s) (ContinuousLinearEquiv.refl ℝ Mat : Mat →L[ℝ] Mat) 0 := by
  have h := ((turn_deriv (turn s)).mul' (diagPart.hasFDerivAt.const_add (diagonal s))).mul'
    (turn_deriv (-other s))
  refine h.congr_fderiv ?_
  ext1 X
  change exp (turn s 0) * (diagonal s + diagPart 0) * ((-other s) X) +
    (exp (turn s 0) * diagPart X + turn s X * (diagonal s + diagPart 0)) *
    exp ((-other s) 0) = X
  simp only [map_zero, exp_zero, one_mul, add_zero, mul_one]
  change diagonal s * -other s X + (diagonal (diag X) + turn s X * diagonal s) = X
  ext i j
  rw [Matrix.add_apply, diagonal_mul, Matrix.add_apply, mul_diagonal, Matrix.neg_apply,
    turn_apply, other_apply, diagonal_apply]
  by_cases hij : i = j
  · subst j; simp
  rw [ite_eq_right hij, zero_add]
  have hn := sub_ne_zero.mpr (hs.sq_ne (Ne.symm hij))
  field_simp
  ring

/-- Local inverse in a prescribed direction at an arbitrary contact time.
`X` parametrizes the two frames and the diagonal at once. -/
theorem inverse_line {s : Spectrum} (hs : Chamber s) (H : Mat) (t : ℝ) :
    ∃ X : ℝ → Mat, X t = 0 ∧ ContDiffAt ℝ 2 X t ∧ HasDerivAt X H t ∧
      ∀ᶠ r in 𝓝 t, exp (turn s (X r)) * diagonal (s + diag (X r)) * (exp (other s (X r)))ᵀ =
        diagonal s + (r-t) • H := by
  have hc := chart_smooth s
  have hd := chart_deriv hs
  let g := hc.localInverse hd (by decide)
  have he : ∀ᶠ Y in 𝓝 (chart s 0), chart s (g Y) = Y :=
    (hc.hasStrictFDerivAt hd (by decide)).eventually_right_inverse
  have hg : ContDiffAt ℝ 2 g (chart s 0) := hc.to_localInverse hd (by decide)
  have hg' : HasFDerivAt g (ContinuousLinearMap.id ℝ Mat) (chart s 0) :=
    (hc.hasStrictFDerivAt hd (by decide)).to_localInverse.hasFDerivAt
  let f := fun r : ℝ => diagonal s + (r-t) • H
  have hf : f t = chart s 0 := by simp [f, center]
  have hf' : HasDerivAt f H t :=
    ((((hasDerivAt_id' t).sub_const t).smul_const H).const_add (diagonal s)).congr_deriv (one_smul ℝ H)
  rw [← hf] at he hg hg'
  refine ⟨g ∘ f, ?_, hg.comp t (by unfold f; fun_prop), hg'.comp_hasDerivAt t hf', ?_⟩
  · rw [Function.comp_apply, hf]; exact hc.localInverse_apply_image hd (by decide)
  filter_upwards [hf'.continuousAt.tendsto.eventually he] with r hr
  rw [← show star (exp (other s ((g ∘ f) r))) = (exp (other s ((g ∘ f) r)))ᵀ by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial],
    star_exp, other_skew, show diagonal (s + diag ((g ∘ f) r)) =
      diagonal s + diagPart ((g ∘ f) r) from (diagonal_add _ _).symm]
  exact hr

end CasseseChecks.SVD
