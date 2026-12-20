module

public import Checks.SpectralTest
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The larger-modulus choice is a maximum, even for two positive products.
Freeze either active choice at a switch. This avoids any regularity assumption
on the switch set, and still works at a zero last singular value. -/

@[expose] public section

open Filter Finset Real Set Topology

namespace CasseseChecks.Shape

private theorem positive_switch (a x y : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hy : 0 < y) (h : y ≤ x) :
    0 ≤ (1-a/2)*(x^a-y^a) + a/2*(y*x^(a-1)-x*y^(a-1)) := by
  let F := fun t : ℝ => (1-a/2)*(t^a-y^a) + a/2*(y*t^(a-1)-t*y^(a-1))
  let D := fun t : ℝ => a/2*(((2-a)*t+(a-1)*y)*t^(a-2) - y^(a-1))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (D t) t := by
    have hid := hasDerivAt_id' t
    have h₁ := ((hid.rpow_const (p := a) (.inl ht.ne')).sub_const (y^a)).const_mul (1-a/2)
    have h₂ := (((hid.rpow_const (p := a-1) (.inl ht.ne')).const_mul y).sub
      (hid.mul_const (y^(a-1)))).const_mul (a/2)
    apply (h₁.add h₂).congr_deriv
    have he : t^(a-1) = t^(a-2)*t := by rw [← rpow_add_one ht.ne', show a-2+1 = a-1 by ring]
    rw [he, show a-1-1 = a-2 by ring]
    unfold D
    ring
  have hpos (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have hm := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ha')
      (sub_nonneg.mpr ha) ht.le hy.le (by ring)
    have he : t^(2-a)*y^(a-1)*t^(a-2) = y^(a-1) := by
      rw [mul_right_comm, ← rpow_add ht, show 2-a+(a-2) = 0 by ring, rpow_zero, one_mul]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (he ▸
      mul_le_mul_of_nonneg_right hm (rpow_pos_of_pos ht (a-2)).le))
  have hmono : MonotoneOn F (Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hpos t (interior_subset ht))
  simpa [F] using hmono hy (hy.trans_le h) h

theorem larger_branch (a x y : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 2) (h : |y| ≤ |x|) :
    signedBranch a y x ≤ signedBranch a x y := by
  by_cases hy : y = 0
  · subst y
    have hp : 0 < a := by linarith
    simpa [signedBranch, zero_rpow hp.ne'] using
      mul_nonneg (show 0 ≤ 1-a/2 by linarith) (rpow_nonneg (abs_nonneg x) a)
  have hy' := abs_pos.mpr hy
  have hx' := hy'.trans_le h
  have hp := positive_switch a _ _ ha ha' hy' h
  have he (t : ℝ) (ht : 0 < t) : t^(a-1) = t^(a-2)*t := by
    rw [← rpow_add_one ht.ne', show a-2+1 = a-1 by ring]
  rw [he _ hx', he _ hy'] at hp
  have hxy : x*y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
  have hm := mul_nonneg (show 0 ≤ a/2 by linarith) (mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr (rpow_le_rpow_of_nonpos hy' h (by linarith : a-2 ≤ 0))))
  unfold signedBranch
  linarith only [hm, hp]

theorem branch_le (p x y : ℝ) (hp : alpha p ≤ 2) : signedBranch (alpha p) x y ≤ paired p x y := by
  rcases lt_or_ge |x| |y| with h|h
  · have hy := abs_pos.mp ((abs_nonneg _).trans_lt h)
    rw [paired_comm, paired_branch _ _ _ hy h.le]
    exact larger_branch _ _ _ (by unfold alpha degree; linarith [le_max_left (7:ℝ) p]) hp h.le
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))
    subst y
    simp [signedBranch, paired, zero_rpow (alpha_pos p).ne']
  exact (paired_branch _ _ _ hx h).symm.le

noncomputable def takeLarger (s : Spectrum) (I : Finset (Fin 14)) :=
  if |part s Iᶜ| ≤ |part s I| then I else Iᶜ

theorem chosen {s : Spectrum} (hs : Chamber s) (I : Finset (Fin 14)) :
    let J := takeLarger s I
    part s J ≠ 0 ∧ |part s Jᶜ| ≤ |part s J| := by
  have h : ∀ J : Finset (Fin 14), 13 ∉ J → 0 < part s J :=
    fun J hJ => prod_pos (fun i hi => hs.2 i (fun e => hJ (e ▸ hi)))
  have hp : 0 < |part s I| ∨ 0 < |part s Iᶜ| := by
    by_cases hi : 13 ∈ I
    · exact .inr (abs_pos.mpr (h _ (by simpa)).ne')
    · exact .inl (abs_pos.mpr (h _ hi).ne')
  simp only [takeLarger]
  split <;> simp only [compl_compl, ← abs_pos] <;> constructor <;> rcases hp with a|a <;> linarith

noncomputable def frozen (p : ℝ) (J : Finset (Fin 14) → Finset (Fin 14)) (s : Spectrum) :=
  (slots.card : ℝ)⁻¹ * ∑ I ∈ slots, signedBranch (alpha p) (part s (J I)) (part s (J I)ᶜ)

theorem contact {s : Spectrum} (hs : Chamber s) (p : ℝ) (hp : alpha p ≤ 2) :
    frozen p (takeLarger s) s = background p s ∧ ∀ y, frozen p (takeLarger s) y ≤ background p y := by
  constructor
  · refine congrArg (_ * ·) (sum_congr rfl fun I _ => ?_)
    obtain ⟨hx,hle⟩ := chosen hs I
    rw [← paired_branch p _ _ hx hle]
    unfold takeLarger
    split
    · rfl
    · rw [compl_compl, paired_comm]
  · intro y
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun I _ => ?_) (by positivity)
    apply (branch_le _ _ _ hp).trans
    unfold takeLarger
    split
    · exact le_rfl
    · rw [compl_compl, paired_comm]

theorem part_smooth (s : Spectrum) (I : Finset (Fin 14)) : ContDiffAt ℝ 2 (fun y => part y I) s := by
  induction I using Finset.induction_on with
  | empty => simp [part, contDiffAt_const]
  | @insert i I hi ih =>
    simp only [part, prod_insert hi]
    exact (contDiffAt_apply ℝ (fun _ => ℝ) i s).mul ih

theorem frozen_smooth (p : ℝ) (J : Finset (Fin 14) → Finset (Fin 14)) (s : Spectrum)
    (h : ∀ I ∈ slots, part s (J I) ≠ 0) : ContDiffAt ℝ 2 (frozen p J) s := by
  unfold frozen
  refine contDiffAt_const.mul (ContDiffAt.sum fun I hI => ?_)
  have hx := part_smooth s (J I)
  have ha : ContDiffAt ℝ 2 (fun y => |part y (J I)|) s := by
    rcases (h I hI).lt_or_gt with hn|hp
    · exact hx.neg.congr_of_eventuallyEq ((hx.continuousAt.eventually (gt_mem_nhds hn)).mono
        fun _ hy => abs_of_neg hy)
    · exact hx.congr_of_eventuallyEq ((hx.continuousAt.eventually (lt_mem_nhds hp)).mono
        fun _ hy => abs_of_pos hy)
  have hn := (abs_pos.mpr (h I hI)).ne'
  exact (contDiffAt_const.mul (ha.rpow_const_of_ne hn)).add
    ((contDiffAt_const.mul (hx.mul (part_smooth s (J I)ᶜ))).mul (ha.rpow_const_of_ne hn))

end CasseseChecks.Shape
