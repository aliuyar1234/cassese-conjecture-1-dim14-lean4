module

public import Checks.Annulus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate formula for the actual Cartan cubic and singular potential.
Use the diagonal `(2a, -a+√3 b, -a-√3 b)/√6`. The cyclic off-diagonal
entries (23,31,12) are the three quaternions `u,v,w` divided by `√2`.
Thus `xyz` is the real part of `u*v*w` in that order. -/

@[expose] public section

open Real

namespace CasseseChecks.Cartan

noncomputable def xyz (x : Space) : ℝ :=
    (x 2*x 6 - x 3*x 7 - x 4*x 8 - x 5*x 9)*x 10
  - (x 2*x 7 + x 3*x 6 + x 4*x 9 - x 5*x 8)*x 11
  - (x 2*x 8 - x 3*x 9 + x 4*x 6 + x 5*x 7)*x 12
  - (x 2*x 9 + x 3*x 8 - x 4*x 7 + x 5*x 6)*x 13

noncomputable def cubic (x : Space) : ℝ :=
  x 0^3 - 3*x 0*x 1^2 - 3/2 * (
      2*x 0 * (x 2^2+x 3^2+x 4^2+x 5^2) +
      (-x 0 + √3*x 1) * (x 6^2+x 7^2+x 8^2+x 9^2) +
      (-x 0 - √3*x 1) * (x 10^2+x 11^2+x 12^2+x 13^2)) + 3*√3*xyz x

noncomputable def potential (l : ℕ) (x : Space) := ‖x‖^(-1-(l:ℝ)⁻¹) * cubic x

noncomputable def angle (x : UnitSphere) := -sin (arcsin (cubic x) / 3)

private theorem coord (i : Fin 14) : ContDiff ℝ 2 (fun x : Space => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem cubic_smooth : ContDiff ℝ 2 cubic := by
  have hc := coord
  have ht : ContDiff ℝ 2 xyz := by unfold xyz; fun_prop
  unfold cubic
  fun_prop

theorem cubic_scale (r : ℝ) (x : Space) : cubic (r • x) = r^3 * cubic x := by
  have ht : xyz (r • x) = r^3 * xyz x := by
    simp only [xyz, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [cubic, ht, PiLp.smul_apply, smul_eq_mul]
  ring

theorem smooth (l : ℕ) (x : Space) (hx : x ≠ 0) : ContDiffAt ℝ 2 (potential l) x :=
  ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
    cubic_smooth.contDiffAt

theorem scale (l : ℕ) (r : ℝ) (hr : 0 < r) (x : Space) :
    potential l (r • x) = r^(2-(l:ℝ)⁻¹) * potential l x := by
  have he : r^(2-(l:ℝ)⁻¹) = r^(-1-(l:ℝ)⁻¹) * r^3 := by
    rw [show 2-(l:ℝ)⁻¹ = -1-(l:ℝ)⁻¹+(3:ℕ) by push_cast; ring, rpow_add hr, rpow_natCast]
  rw [potential, cubic_scale, norm_smul, Real.norm_of_nonneg hr.le,
    mul_rpow hr.le (norm_nonneg _), he, potential]
  ring

theorem angle_cont : Continuous angle := by
  exact (continuous_sin.comp ((continuous_arcsin.comp
    (cubic_smooth.continuous.comp continuous_subtypeVal)).div_const 3)).neg

theorem angle_bound (x : UnitSphere) : |angle x| ≤ 1/2 := by
  have h := arcsin_mem_Icc (cubic x)
  have hl : -(π / 6) ≤ arcsin (cubic x) / 3 := by linarith [h.1]
  have hu : arcsin (cubic x) / 3 ≤ π / 6 := by linarith [h.2]
  have h₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) hl
  have h₂ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) hu
  rw [sin_neg, sin_pi_div_six] at h₁
  rw [sin_pi_div_six] at h₂
  unfold angle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem angle_zero : ∃ x, angle x = 0 := by
  let y := EuclideanSpace.basisFun (Fin 14) ℝ 1
  have hy : y ∈ Metric.sphere (0 : Space) 1 :=
    mem_sphere_zero_iff_norm.mpr (OrthonormalBasis.norm_eq_one _ _)
  have h : cubic y = 0 := by norm_num [cubic, xyz, y, PiLp.single_apply]
  refine ⟨⟨y,hy⟩, ?_⟩
  simp [angle, h]

end CasseseChecks.Cartan
