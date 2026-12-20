module

public import Checks.ScalarJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Derivatives of `d`. At a single outlying last eigenvalue the constant
contribution from the trace cancels the slope of the square root. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks.Seed

open Jet

variable {s : Spectrum}

private noncomputable def mean (s : Spectrum) := (14:ℝ)⁻¹ * ∑ i, s i
private noncomputable def variance (s : Spectrum) :=
  (182:ℝ)⁻¹ * ((∑ i, (s i)^2) - 14*(mean s)^2)

private theorem mean_eq (s : Spectrum) : mean s = s 0 - total s/14 := by
  simp only [mean, total, down, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fin]; push_cast; ring

private theorem deviation_eq : deviation = fun s => Real.sqrt (variance s) := by
  funext s
  simp only [variance, deviation, mean, total, down, sub_sq, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, ← mul_sum]
  congr 1; push_cast; ring

private theorem d_eq : d = fun s => mean s + deviation s := by
  funext s; rw [mean_eq, d]

private theorem mean_deriv (s : Spectrum) : HasFDerivAt mean
    ((14:ℝ)⁻¹ • ∑ i : Fin 14, (ContinuousLinearMap.proj i : Spectrum →L[ℝ] ℝ)) s :=
  (HasFDerivAt.fun_sum (fun i _ => hasFDerivAt_apply i s)).const_mul _

private theorem mean_first (s : Spectrum) (i : Fin 14) : first s mean i = 1/14 := by
  rw [first, (mean_deriv s).fderiv]
  simp [smul_apply, _root_.sum_apply, Pi.single_apply]

private theorem variance_first (s : Spectrum) (i : Fin 14) :
    first s variance i = (s i - mean s)/91 := by
  have h := ((HasFDerivAt.fun_sum (u := univ) (fun j _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) j s).pow 2)).sub (((mean_deriv s).pow 2).const_mul 14)).const_mul
      (182:ℝ)⁻¹
  simp only [Pi.sub_apply] at h
  unfold variance
  rw [first, h.fderiv]
  simp [smul_apply, _root_.sum_apply, Pi.single_apply, mul_ite]
  ring

private theorem deviation_diff (h : 0 < deviation s) : ContDiffAt ℝ 2 deviation s := by
  rw [deviation_eq] at h ⊢
  exact ContDiffAt.sqrt (by unfold variance mean; fun_prop) (Real.sqrt_pos.mp h).ne'

theorem d_diff (h : 0 < deviation s) : ContDiffAt ℝ 2 d s := by
  rw [d_eq]
  exact ContDiffAt.add (by unfold mean; fun_prop) (deviation_diff h)

private theorem dev_first (h : 0 < deviation s) (i : Fin 14) :
    first s deviation i = first s d i - 1/14 := by
  rw [d_eq, first, first, fderiv_fun_add (mean_deriv s).differentiableAt
    ((deviation_diff h).differentiableAt (by decide)), add_apply]
  have h₁ := mean_first s i
  unfold first at h₁; rw [h₁]; ring

theorem d_first (h : 0 < deviation s) (i : Fin 14) :
    deviation s * (first s d i - 1/14) = (total s / 14 - down s i)/182 := by
  rw [← dev_first h, down, show total s/14 - (s 0-s i) = s i-mean s by rw [mean_eq]; ring,
    ← show 91 * first s variance i = s i-mean s by rw [variance_first]; ring]
  have hv : DifferentiableAt ℝ variance s := by unfold variance mean; fun_prop
  rw [deviation_eq] at h ⊢
  rw [first, fderiv_sqrt hv (Real.sqrt_pos.mp h).ne', smul_apply, smul_eq_mul, first]
  field_simp; ring

theorem d_second (h : 0 < deviation s) (i j : Fin 14) :
    deviation s * second s d i j = ((if j = i then 1 else 0)-1/14)/182 -
      (first s d i - 1/14)*(first s d j - 1/14) := by
  have he : (fun y => deviation y * (first y d j - 1/14)) =ᶠ[𝓝 s]
      (fun y => (182:ℝ)⁻¹ * (y j - mean y)) := by
    filter_upwards [(deviation_diff h).continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [d_first hy, mean_eq, down]; ring
  have hd := d_diff h
  have hd' : DifferentiableAt ℝ (fun y => first y d j - 1/14) s := (first_diff hd j).sub_const _
  have hi : first s (fun y => first y d j - 1/14) i = second s d i j := by
    rw [first, (HasFDerivAt.sub_const _ (first_diff hd j).hasFDerivAt).fderiv]
    exact first_first hd i j
  have hh : first s (fun y => deviation y * (first y d j - 1/14)) i =
      (182:ℝ)⁻¹ * ((if j = i then 1 else 0)-1/14) := by
    have hx := ((hasFDerivAt_apply (𝕜 := ℝ) j s).sub (mean_deriv s)).const_mul (182:ℝ)⁻¹
    simp only [Pi.sub_apply] at hx
    rw [first, he.fderiv_eq, hx.fderiv]
    simp [smul_apply, _root_.sum_apply, Pi.single_apply]
  rw [first_mul ((deviation_diff h).differentiableAt (by decide)) hd', hi, dev_first h] at hh
  linarith only [hh]

theorem d_minus (hs : Chamber s) (h : 0 < deviation s) {i j : Fin 14} (hij : i ≠ j) :
    deviation s * minus s d i j = 1/182 := by
  rw [minus, ← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr (hs.sorted.injective.ne hij))]
  have hi := d_first h i
  have hj := d_first h j
  unfold down at hi hj
  linarith only [hi,hj]

end CasseseChecks.Seed
