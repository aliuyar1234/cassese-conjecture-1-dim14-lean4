module

public import Checks.Glue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing the small coefficients before choosing the exponent.
Both coefficients are allowed to tend to zero together. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks

namespace Shape

private theorem pair_gap (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    paired 7 x y + (1-max |x| |y|)^2/2 ≤ (1+x*y)/2 := by
  let r := max |x| |y|
  have hr : 0 ≤ r := (abs_nonneg _).trans (le_max_left _ _)
  have hr' : r ≤ 1 := max_le hx hy
  have hm : x*y ≤ r^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) hr
  rcases hr.eq_or_lt with h|h
  · have h₁ : x = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans_eq h.symm)
    norm_num [paired,alpha,degree,h₁,show |y| = 0 from
      le_antisymm ((le_max_right _ _).trans_eq h.symm) (abs_nonneg _)]
  norm_num only [paired,alpha,degree,show max (7:ℝ) 7 = 7 from max_self _,
    div_self (by norm_num : (7:ℝ) ≠ 0), Real.rpow_one]
  change (1/2+1/2*(x*y/r^2))*r + (1-r)^2/2 ≤ _
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hm)]

theorem background_gap {s : Spectrum} (hc : Cap s) (h : s 12 < 1) :
    background 7 s < outside 0 7 s := by
  let b := (1+part s univ)/2
  have he (I : Indices) : paired 7 (part s I) (part s Iᶜ) +
      (1-max |part s I| |part s Iᶜ|)^2/2 ≤ b := by
    have h₁ := pair_gap _ _ (hc.part_le I) (hc.part_le Iᶜ)
    rwa [show part s I * part s Iᶜ = part s univ from prod_mul_prod_compl I s] at h₁
  have hb : outside 0 7 s = (slots.card:ℝ)⁻¹ * ∑ _i ∈ slots, b := by
    rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ slots_pos.ne']
    norm_num [outside,b,alpha,degree]; ring
  rw [hb, background]
  refine mul_lt_mul_of_pos_left (sum_lt_sum (fun I _ => le_trans
    (le_add_of_nonneg_right (by positivity)) (he I)) ?_) (inv_pos.mpr slots_pos)
  obtain ⟨I,hi⟩ := across_nonempty (show (12:Fin 14) ≠ 13 by decide)
  obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hi
  have h₃ : |s 12| < 1 := by rwa [abs_of_nonneg (hc.sign 12 (by decide))]
  have h₄ : max |part s I| |part s Iᶜ| < 1 := max_lt ((hc.part_index h₁).trans_lt h₃)
    ((hc.part_index h₂).trans_lt ((hc.order (show (12:Fin 14) ≤ 13 by decide)).trans_lt h₃))
  exact ⟨I,hm,lt_of_lt_of_le (lt_add_of_pos_right _ (half_pos (sq_pos_of_pos (sub_pos.mpr h₄)))) (he I)⟩

end Shape

namespace LiftData

open Shape

variable {l : ℕ} (L : LiftData l)

theorem inside_bound {s : Spectrum} (ht : Tube s) {p : ℝ} (ha : alpha p ≤ 2) :
    L.inside p s ≤ background p s + |L.perturb p s| := by
  have h₁ := frozen_le s ha
  rw [← continued_eq ht] at h₁
  have he : max (background p s) (continued p s + L.perturb p s) ≤
      background p s + |L.perturb p s| := max_le (le_add_of_nonneg_right (abs_nonneg _))
    (add_le_add h₁ (le_abs_self _))
  have hm (a b c d : ℝ) (ha : a ≤ c) (hb : b ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1) : mix d a b ≤ c := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left ha hd,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hd')]
  exact hm _ _ _ _ (add_le_add le_rfl (le_abs_self _)) he
    (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

theorem tune (l : ℕ) {h d : Spectrum → ℝ} (hh : Continuous h) (hd : Continuous d)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/800) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝[>] (7:ℝ), ∀ L : LiftData l,
      L.h = h → L.d = d → L.r₀ = r → L.η = η → L.τ = η → L.Overlap p := by
  let f := fun (z : ℝ × ℝ) (s : Spectrum) => background z.2 s +
    |z.1 * (max (1/2) (d s))^(degree z.2 - ((14*l:ℕ):ℝ)) * h s|
  let g := fun (z : ℝ × ℝ) (s : Spectrum) => outside z.1 z.2 s
  have hf : Continuous (Function.uncurry f) := by
    have hn : Continuous (fun z : (ℝ × ℝ) × Spectrum => max (1/2) (d z.2)) :=
      continuous_const.max (hd.comp continuous_snd)
    unfold Function.uncurry f
    refine Continuous.add ?_ (Continuous.abs (Continuous.mul (Continuous.mul (by fun_prop) ?_)
      (hh.comp continuous_snd)))
    · exact background_cont.comp (f := fun z : (ℝ × ℝ) × Spectrum => (z.1.2,z.2)) (by fun_prop)
    · exact hn.rpow (by unfold degree; fun_prop)
        (fun z => .inl (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _))))
  have hg : Continuous (Function.uncurry g) := by
    have he : Continuous (fun z : (ℝ × ℝ) × Spectrum => (minorNorm z.2)^(alpha z.1.2)) :=
      Continuous.rpow (by unfold minorNorm part; fun_prop) (by unfold alpha degree; fun_prop)
        (fun _ => .inr (alpha_pos _))
    unfold Function.uncurry g outside
    exact Continuous.add (by unfold alpha degree part; fun_prop) (Continuous.mul (by fun_prop) he)
  have hK := compact_cap.inter_right (isClosed_le (continuous_const (y := r/2)) spread_cont)
  have hgap := hK.eventually_forall_of_forall_eventually (x₀ := ((0,7) : ℝ × ℝ))
    (P := fun z s => f z s < g z s) (by
      intro s hs
      refine (hf.tendsto ((0,7),s)).eventually_lt (hg.tendsto _) ?_
      change f (0,7) s < g (0,7) s
      simp only [f,g,zero_mul,abs_zero,add_zero]
      apply background_gap hs.1
      have h₁ := (show Cap s from hs.1).range_spread.1
      rw [width, (show Cap s from hs.1).top] at h₁
      linarith only [hr,show r/2 ≤ spread s from hs.2,h₁])
  rw [nhds_prod_eq, eventually_prod_iff] at hgap
  obtain ⟨_,hη,_,hp,h⟩ := hgap
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hη] with η hη'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hp, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (7:ℝ) < 8 by norm_num))] with p hp' h₁ h₂
  intro M hM hdM hrM hηM hτM s hc hlow hhigh
  rw [hrM] at hlow hhigh
  have h₃ := M.inside_bound (hc.tube (hhigh.trans hr')) (alpha_interval (p := p) h₁ h₂).2
  rw [hηM]
  rw [perturb,hτM,hdM,hM] at h₃
  exact h₃.trans (h hη' hp' s ⟨hc,hlow⟩).le

end LiftData
end CasseseChecks
