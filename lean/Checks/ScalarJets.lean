module

public import Checks.Thickness
import Mathlib.Tactic.Ring

/-! Product and power rules in the coordinates used by the symmetric test. -/

@[expose] public section

open Filter Topology

namespace CasseseChecks.Jet

variable {s : Spectrum} {f g : Spectrum → ℝ}

theorem first_diff (hf : ContDiffAt ℝ 2 f s) (i : Fin 14) :
    DifferentiableAt ℝ (fun y => first y f i) s :=
  (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one.clm_apply (differentiableAt_const _)

theorem first_first (hf : ContDiffAt ℝ 2 f s) (i j : Fin 14) :
    first s (fun y => first y f j) i = second s f i j := by
  unfold first second
  rw [fderiv_clm_apply (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
    (differentiableAt_const _)]
  simp

theorem first_mul (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (i : Fin 14) :
    first s (fun y => f y * g y) i = f s * first s g i + g s * first s f i := by
  simp only [first, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

theorem second_mul (hf : ContDiffAt ℝ 2 f s) (hg : ContDiffAt ℝ 2 g s) (i j : Fin 14) :
    second s (fun y => f y * g y) i j = f s * second s g i j + g s * second s f i j +
      first s f i * first s g j + first s f j * first s g i := by
  have he : (fun y => first y (fun z => f z * g z) j) =ᶠ[𝓝 s]
      (fun y => f y * first y g j + g y * first y f j) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hf' hg'
    exact first_mul (hf'.differentiableAt (by decide)) (hg'.differentiableAt (by decide)) _
  have hdf := hf.differentiableAt (by decide)
  have hdg := hg.differentiableAt (by decide)
  have hx : DifferentiableAt ℝ (fun y => f y * first y g j) s := hdf.mul (first_diff hg j)
  have hy : DifferentiableAt ℝ (fun y => g y * first y f j) s := hdg.mul (first_diff hf j)
  rw [← first_first (hf.mul hg), first, he.fderiv_eq,
    fderiv_fun_add hx hy, add_apply]
  change first s (fun y => f y * first y g j) i + first s (fun y => g y * first y f j) i = _
  rw [first_mul hdf (first_diff hg _), first_mul hdg (first_diff hf _),
    first_first hg, first_first hf]
  unfold first; ring

theorem minus_mul (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (i j : Fin 14) :
    minus s (fun y => f y * g y) i j = f s * minus s g i j + g s * minus s f i j := by
  simp only [minus, first_mul hf hg, div_eq_mul_inv]; ring

theorem first_rpow (hf : DifferentiableAt ℝ f s) (h : f s ≠ 0) (e : ℝ) (i : Fin 14) :
    first s (fun y => (f y)^e) i = (e*(f s)^(e-1)) * first s f i := by
  rw [first, (hf.hasFDerivAt.rpow_const (p := e) (.inl h)).fderiv, smul_apply, smul_eq_mul, first]

theorem second_rpow (hf : ContDiffAt ℝ 2 f s) (h : f s ≠ 0) (e : ℝ) (i j : Fin 14) :
    second s (fun y => (f y)^e) i j = (e*(f s)^(e-1)) * second s f i j +
      (e*(e-1)*(f s)^(e-1-1)) * first s f i * first s f j := by
  have he : (fun y => first y (fun z => (f z)^e) j) =ᶠ[𝓝 s]
      (fun y => e*(f y)^(e-1) * first y f j) := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually_ne h] with y hy hy'
    exact first_rpow (hy.differentiableAt (by decide)) hy' _ _
  have hdf := hf.differentiableAt (by decide)
  have hd := (hdf.hasFDerivAt.rpow_const (p := e-1) (.inl h)).differentiableAt
  have hi : first s (fun y => e*(f y)^(e-1)) i = e * first s (fun y => (f y)^(e-1)) i := by
    rw [first, fderiv_const_mul hd, smul_apply, smul_eq_mul, first]
  rw [← first_first (hf.rpow_const_of_ne h), first, he.fderiv_eq]
  change first s (fun y => e*(f y)^(e-1) * first y f j) i = _
  rw [first_mul (hd.const_mul e) (first_diff hf j), first_first hf, hi, first_rpow hdf h]
  unfold first; ring

theorem minus_rpow (hf : DifferentiableAt ℝ f s) (h : f s ≠ 0) (e : ℝ) (i j : Fin 14) :
    minus s (fun y => (f y)^e) i j = (e*(f s)^(e-1)) * minus s f i j := by
  rw [minus, first_rpow hf h, first_rpow hf h, ← mul_sub, mul_div_assoc, minus]

end CasseseChecks.Jet
