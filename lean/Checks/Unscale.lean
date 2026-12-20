module

public import Checks.Absorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Undo the normalization before taking derivatives. In particular there
is no artificial derivative of a maximum norm at a collision. -/

@[expose] public section

open Finset

namespace CasseseChecks.Shape

variable {s : Spectrum} {r p : ℝ}

private theorem seven (hp : 7 ≤ p) (hr : 0 < r) : (r^7)^(alpha p) = r^p := by
  rw [← Real.rpow_natCast_mul hr.le, alpha, degree, max_eq_right hp]
  congr 1
  push_cast
  ring

private theorem part_scale (r : ℝ) (s : Spectrum) {I : Indices} (hi : I ∈ slots) :
    part (r • s) I = r^7 * part s I := by
  simp only [part, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, mem_slots.mp hi]

private theorem paired_scale (hp : 7 ≤ p) (hr : 0 < r) (x y : ℝ) :
    paired p (r^7*x) (r^7*y) = r^p * paired p x y := by
  let m := max |x| |y|
  have hr' := pow_pos hr 7
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have he : r^7*x*(r^7*y)/(r^7*m)^2 = x*y/m^2 := by
    rw [mul_pow, show r^7*x*(r^7*y) = (r^7)^2*(x*y) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hr'.ne')]
  simp only [paired, abs_mul, abs_of_pos hr', ← mul_max_of_nonneg _ _ hr'.le]
  rw [he, Real.mul_rpow hr'.le hm, seven hp hr]
  unfold m
  ring

private theorem branch_scale (hp : 7 ≤ p) (hr : 0 < r) (x y : ℝ) :
    signedBranch (alpha p) (r^7*x) (r^7*y) = r^p * signedBranch (alpha p) x y := by
  have hr' := pow_pos hr 7
  simp only [signedBranch, abs_mul, abs_of_pos hr', Real.mul_rpow hr'.le (abs_nonneg x),
    Real.rpow_sub hr' (alpha p) 2, Real.rpow_two, seven hp hr]
  field_simp

theorem background_scale (hp : 7 ≤ p) (hr : 0 < r) (s : Spectrum) :
    background p (r • s) = r^p * background p s := by
  rw [background, background, mul_left_comm (r^p), mul_sum _ _ (r^p)]
  refine congrArg (_ * ·) (sum_congr rfl fun I hi => ?_)
  rw [part_scale _ _ hi, part_scale _ _ (complement_mem _ hi), paired_scale hp hr]

theorem continuation_scale (hp : 7 ≤ p) (hr : 0 < r) (s : Spectrum) :
    frozen p withoutLast (r • s) = r^p * frozen p withoutLast s := by
  rw [frozen, frozen, mul_left_comm (r^p), mul_sum _ _ (r^p)]
  refine congrArg (_ * ·) (sum_congr rfl fun I hi => ?_)
  have h := choice_mem hi (without_choice I)
  rw [part_scale _ _ h, part_scale _ _ (complement_mem _ h), branch_scale hp hr]

theorem minor_scale (hr : 0 < r) (s : Spectrum) :
    minorNorm (r • s) = r^7 * minorNorm s := by
  have he (I : Indices) (hi : I ∈ slots) :
      ((part (r • s) I + part (r • s) Iᶜ)/2)^2 = (r^7)^2 * ((part s I + part s Iᶜ)/2)^2 := by
    rw [part_scale _ _ hi, part_scale _ _ (complement_mem _ hi), ← mul_add, mul_div_assoc, mul_pow]
  rw [minorNorm, minorNorm, sum_congr rfl he, ← mul_sum, mul_left_comm,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

noncomputable def ca (η p : ℝ) := (1-η)*(1-alpha p/2)-2*η*(alpha p-1)
noncomputable def cb (η p : ℝ) := (1-η)*(alpha p/2)

noncomputable def base (η p : ℝ) (s : Spectrum) :=
  ca η p*(s 0)^p + cb η p * part s univ * (s 0)^(p-14)

noncomputable def correction (η p : ℝ) (s : Spectrum) := η/4 * (minorNorm s)^(alpha p)

noncomputable def exterior (η p : ℝ) := base η p + correction η p

theorem exterior_eq (hs : Chamber s) (hp : 7 ≤ p) (η : ℝ) :
    ‖s‖^p * outside η p (‖s‖⁻¹ • s) = exterior η p s := by
  have hr := hs.2 0 (by decide)
  have hd : part ((s 0)⁻¹ • s) univ = ((s 0)⁻¹)^14 * part s univ := by
    simp [part, prod_mul_distrib]
  have hm : 0 ≤ minorNorm s := Real.sqrt_nonneg _
  rw [hs.sup_eq, outside, hd, minor_scale (inv_pos.mpr hr), Real.mul_rpow (by positivity) hm,
    seven hp (inv_pos.mpr hr), Real.inv_rpow hr.le, exterior, Pi.add_apply, base, correction,
    ca, cb, Real.rpow_sub hr, show (s 0)^(14:ℝ) = (s 0)^14 by norm_num]
  field_simp
  ring

theorem unscale (hs : Chamber s) (hp : 7 ≤ p) :
    ‖s‖^p * background p (‖s‖⁻¹ • s) = background p s ∧
    ‖s‖^p * frozen p withoutLast (‖s‖⁻¹ • s) = frozen p withoutLast s := by
  have hr : 0 < ‖s‖ := hs.sup_eq.symm ▸ hs.2 0 (by decide)
  rw [← background_scale hp hr, ← continuation_scale hp hr, smul_inv_smul₀ hr.ne']
  exact ⟨rfl,rfl⟩

end CasseseChecks.Shape
