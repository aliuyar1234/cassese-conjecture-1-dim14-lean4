module

public import Checks.Background
public import Checks.Principal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three background formulas on normalized spectra. The larger branch
uses the maximum modulus, so its value is independent of the tie convention.
The auxiliary continuation is used only where the positive product ≥ 1/128. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks.Shape

noncomputable def degree (p : ℝ) := max 7 p
noncomputable def alpha (p : ℝ) := degree p / 7

theorem degree_pos (p : ℝ) : 0 < degree p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
theorem alpha_pos (p : ℝ) : 0 < alpha p := div_pos (degree_pos p) (by norm_num)

noncomputable def paired (p x y : ℝ) :=
  let m := max |x| |y|
  (1 - alpha p/2 + alpha p/2 * (x*y/m^2)) * m^(alpha p)

theorem paired_comm (p x y : ℝ) : paired p x y = paired p y x := by
  simp only [paired, max_comm |x| |y|, mul_comm x y]

theorem paired_branch (p x y : ℝ) (hx : x ≠ 0) (h : |y| ≤ |x|) :
    paired p x y = signedBranch (alpha p) x y := by
  have hp := abs_pos.mpr hx
  simp only [paired, signedBranch, max_eq_left h, Real.rpow_sub hp, Real.rpow_two]
  ring

private theorem ratio_bound (x y : ℝ) : |x*y/(max |x| |y|)^2| ≤ 1 := by
  let m := max |x| |y|
  by_cases hm : m = 0
  · simp [show max |x| |y| = 0 from hm]
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (max |x| |y|))]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hm)).mpr
  rw [one_mul, sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) ((abs_nonneg _).trans
    (le_max_left _ _))

private theorem paired_cont : Continuous (fun z : ℝ × ℝ × ℝ => paired z.1 z.2.1 z.2.2) := by
  let m := fun z : ℝ × ℝ × ℝ => max |z.2.1| |z.2.2|
  have h : Continuous (fun z => (m z)^(alpha z.1)) :=
    Continuous.rpow (by unfold m; fun_prop) (by unfold alpha degree; fun_prop)
      (fun z => .inr (alpha_pos _))
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : m z = 0
  · let b := fun w : ℝ × ℝ × ℝ => |1 - alpha w.1/2| + |alpha w.1/2|
    have hb : Continuous b := by unfold b alpha degree; fun_prop
    have hzero : m z ^ (alpha z.1) = 0 := by rw [hz, Real.zero_rpow (alpha_pos _).ne']
    have hlim := (hb.mul h).tendsto z
    simp only [Pi.mul_apply, hzero, mul_zero] at hlim
    rw [ContinuousAt, show paired z.1 z.2.1 z.2.2 = 0 from by
      simp only [paired, show max |z.2.1| |z.2.2| = 0 from hz, Real.zero_rpow (alpha_pos _).ne', mul_zero]]
    refine squeeze_zero_norm (a := fun w => b w * (m w)^(alpha w.1)) ?_ hlim
    intro w
    have hm : 0 ≤ m w := (abs_nonneg _).trans (le_max_left _ _)
    simp only [Real.norm_eq_abs, paired, abs_mul, b]
    rw [abs_of_nonneg (Real.rpow_nonneg hm _)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm _)
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (ratio_bound _ _))
  · have hm : max |z.2.1| |z.2.2| ≠ 0 := hz
    exact ContinuousAt.mul (f := fun w : ℝ × ℝ × ℝ =>
      1 - alpha w.1/2 + alpha w.1/2 * (w.2.1*w.2.2 / m w ^ 2))
      (by unfold alpha degree m; fun_prop (disch := positivity)) h.continuousAt

noncomputable def part (s : Spectrum) (S : Finset (Fin 14)) := ∏ i ∈ S, s i

noncomputable def background (p : ℝ) (s : Spectrum) :=
  (slots.card : ℝ)⁻¹ * ∑ S ∈ slots, paired p (part s S) (part s Sᶜ)

def withoutLast (S : Finset (Fin 14)) := if 13 ∈ S then Sᶜ else S

noncomputable def continued (p : ℝ) (s : Spectrum) :=
  (slots.card : ℝ)⁻¹ * ∑ S ∈ slots, signedBranch (alpha p)
    (max (1/128) (part s (withoutLast S))) (part s (withoutLast S)ᶜ)

noncomputable def minorNorm (s : Spectrum) :=
  Real.sqrt ((slots.card : ℝ)⁻¹ * ∑ S ∈ slots, ((part s S + part s Sᶜ)/2)^2)

noncomputable def outside (η p : ℝ) (s : Spectrum) :=
  (1-η)*(1-alpha p/2 + alpha p/2 * part s univ) - 2*η*(alpha p-1) + η/4 * (minorNorm s)^(alpha p)

theorem background_cont : Continuous (fun z : ℝ × Spectrum => background z.1 z.2) := by
  unfold background
  refine continuous_const.mul (continuous_finsetSum _ (fun S _ => ?_))
  exact paired_cont.comp (f := fun z : ℝ × Spectrum => (z.1, part z.2 S, part z.2 Sᶜ))
    (by unfold part; fun_prop)

theorem continued_cont : Continuous (fun z : ℝ × Spectrum => continued z.1 z.2) := by
  unfold continued
  refine continuous_const.mul (continuous_finsetSum _ (fun S _ => ?_))
  have h (s : Spectrum) : 0 < max (1/128) (part s (withoutLast S)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  simp only [signedBranch, abs_of_pos (h _)]
  refine Continuous.add (Continuous.mul ?_ (Continuous.rpow ?_ ?_ (fun z => .inl (h z.2).ne')))
    (Continuous.mul ?_ (Continuous.rpow ?_ ?_ (fun z => .inl (h z.2).ne')))
  all_goals simp only [alpha, degree, part]; fun_prop

theorem outside_cont (η : ℝ) : Continuous (fun z : ℝ × Spectrum => outside η z.1 z.2) := by
  unfold outside
  refine Continuous.add ?_ (continuous_const.mul (Continuous.rpow ?_ ?_ (fun z => .inr (alpha_pos _))))
  all_goals simp only [alpha, degree, minorNorm, part]; fun_prop

noncomputable def axis (v : ℝ) : Spectrum := fun i => if i = 13 then v else 1

theorem axis_one : axis 1 = 1 := by ext i; simp [axis]

theorem axis_norm (v : ℝ) (hv : |v| ≤ 1) : ‖axis v‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp only [axis, Real.norm_eq_abs]
    split <;> simp [hv]
  · simpa [axis] using norm_le_pi_norm (axis v) 0

private theorem part_axis (v : ℝ) (S : Finset (Fin 14)) :
    part (axis v) S = if 13 ∈ S then v else 1 := by
  exact prod_ite_eq' S 13 (fun _ => v)

theorem slots_pos : 0 < (slots.card : ℝ) := by
  have h : 0 < slots.card := by
    rw [slots_eq, card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by decide)
  exact_mod_cast h

private theorem average_const (f : Finset (Fin 14) → ℝ) (a : ℝ) (h : ∀ S, f S = a) :
    (slots.card : ℝ)⁻¹ * ∑ S ∈ slots, f S = a := by
  simp_rw [h, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ slots_pos.ne']

theorem background_axis (p v : ℝ) (hv : |v| ≤ 1) :
    background p (axis v) = 1-alpha p/2 + alpha p/2 * v := by
  apply average_const
  intro S
  have h : paired p 1 v = 1-alpha p/2 + alpha p/2*v := by
    simp [paired, max_eq_left hv]
  by_cases hs : 13 ∈ S
  · simpa [part_axis, hs] using (paired_comm p v 1).trans h
  · simpa [part_axis, hs] using h

theorem continued_axis (p v : ℝ) : continued p (axis v) = 1-alpha p/2 + alpha p/2 * v := by
  apply average_const
  intro S
  have hs : 13 ∉ withoutLast S := by unfold withoutLast; split <;> simp_all
  norm_num [part_axis, hs, signedBranch]

theorem outside_axis (η p v : ℝ) (hv : |v| ≤ 1) :
    outside η p (axis v) = (1-η)*(1-alpha p/2 + alpha p/2*v) - 2*η*(alpha p-1) +
      η/4*((1+v)/2)^(alpha p) := by
  have h : minorNorm (axis v) = (1+v)/2 := by
    rw [minorNorm, average_const _ (((1+v)/2)^2) (by
      intro S; by_cases hs : 13 ∈ S <;> simp [part_axis, hs, add_comm v]),
      Real.sqrt_sq (by linarith [(abs_le.mp hv).1])]
  simp [outside, h, part_axis]

private theorem paired_seven (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    paired 7 x y = (x+y)/2 := by
  have h (a b : ℝ) (ha : 0 < a) (h : |b| ≤ |a|) : paired 7 a b = (a+b)/2 := by
    rw [paired_branch _ _ _ ha.ne' h]
    norm_num [signedBranch, alpha, degree, abs_of_pos ha, Real.rpow_neg_one]
    field_simp
  rcases le_total |y| |x| with hxy | hyx
  · exact h x y hx hxy
  · rw [paired_comm, h y x hy hyx, add_comm x]

theorem complement_mem (S) (h : S ∈ slots) : Sᶜ ∈ slots := by
  simp only [mem_slots] at h ⊢
  rw [card_compl, h, Fintype.card_fin]

theorem complement_sum (f : Finset (Fin 14) → ℝ) :
    (∑ S ∈ slots, f Sᶜ) = ∑ S ∈ slots, f S :=
  sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) complement_mem complement_mem
    (by simp) (by simp) (by simp)

/-- At degree seven on the positive orthant, the background is the mean
of the sevenfold products. Rescale here to use the normalized formula. -/
theorem background_seven (s : Spectrum) (hs : ∀ i, 0 < s i) (r : ℝ) (hr : 0 < r) :
    r^7 * background 7 (r⁻¹ • s) - 1 = deltaSeven s := by
  have hp (S : Finset (Fin 14)) : 0 < part (r⁻¹ • s) S :=
    prod_pos (s := S) (f := (r⁻¹ • s)) (fun i _ => mul_pos (inv_pos.mpr hr) (hs i))
  have hpart (S) (h : S ∈ slots) : r^7 * part (r⁻¹ • s) S = part s S := by
    have hcard := mem_slots.mp h
    simp only [part, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, hcard, inv_pow]
    field_simp
  have h (S) (h : S ∈ slots) : r^7 * paired 7 (part (r⁻¹ • s) S) (part (r⁻¹ • s) Sᶜ) =
      (part s S + part s Sᶜ)/2 := by
    rw [paired_seven _ _ (hp S) (hp Sᶜ), ← mul_div_assoc, mul_add, hpart _ h,
      hpart _ (complement_mem _ h)]
  rw [background, mul_left_comm, mul_sum, sum_congr rfl h, ← sum_div, sum_add_distrib,
    complement_sum (part s), deltaSeven, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  change _ = _ * ((∑ S ∈ slots, part s S) - _)
  have hn := inv_mul_cancel₀ slots_pos.ne'
  linarith only [hn]

end CasseseChecks.Shape
