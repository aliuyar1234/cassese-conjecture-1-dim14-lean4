module

public import Checks.ScaleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The multiplier making the perturbation homogeneous of degree `p`.
All estimates hold uniformly for 7 ≤ p ≤ 8, with the same width. -/

@[expose] public section

namespace CasseseChecks.Seed

open Jet Set

structure Multiplier (s : Spectrum) (K : ℝ) (f : Spectrum → ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f s
  value : 1 ≤ f s ∧ f s ≤ K
  slope : ∀ i, |first s f i| ≤ K * weight s i
  mixed : ∀ i j, width s * |second s f i j| ≤ K * weight s i * weight s j
  quotient : ∀ i j, width s * |minus s f i j| ≤ K * weight s i * weight s j

private theorem powers (k : ℝ) : ∃ B > (0:ℝ), ∀ p x : ℝ, 7 ≤ p → p ≤ 8 → 1/2 ≤ x → x ≤ 1 →
    let e := p-k
    x^e ≤ B ∧ |e*x^(e-1)| ≤ B ∧ |e*(e-1)*x^(e-1-1)| ≤ B := by
  let f (z : ℝ × ℝ) :=
    let e := z.1-k
    let x := max (1/2) z.2
    |x^e| + |e*x^(e-1)| + |e*(e-1)*x^(e-1-1)|
  have hx (z : ℝ × ℝ) : max (1/2) z.2 ≠ 0 := by positivity
  have hf : Continuous f := by
    have he : Continuous (fun z : ℝ × ℝ => z.1-k) := by fun_prop
    have hy : Continuous (fun z : ℝ × ℝ => max (1/2) z.2) := by fun_prop
    exact ((hy.rpow he (fun z => .inl (hx z))).abs.add
      (he.mul (hy.rpow (he.sub continuous_const) (fun z => .inl (hx z)))).abs).add
      ((he.mul (he.sub continuous_const)).mul (hy.rpow
        ((he.sub continuous_const).sub continuous_const) (fun z => .inl (hx z)))).abs
  obtain ⟨b,hb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (7:ℝ) 8 ×ˢ Icc (1/2:ℝ) 1) hf.continuousOn
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p x h₁ h₂ h₃ h₄
  have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((hb (p,x) ⟨⟨h₁,h₂⟩,h₃,h₄⟩).trans (le_max_right 1 b)))
  simp only [f, max_eq_right h₃] at h
  dsimp only
  have ha := abs_nonneg ((p-k)*x^(p-k-1))
  have hc := abs_nonneg ((p-k)*(p-k-1)*x^(p-k-1-1))
  have he := abs_nonneg (x^(p-k))
  refine ⟨?_,?_,?_⟩ <;> linarith only [h,ha,hc,he,le_abs_self (x^(p-k))]

theorem multiplier {l : ℕ} (hl : 0 < l) : ∃ K > (0:ℝ), ∀ p : ℝ, 7 ≤ p → p ≤ 8 →
    ∀ s, Chamber s → Tube s → Multiplier s K (fun y => (d y)^(p-((14*l:ℕ):ℝ))) := by
  let k : ℝ := ((14*l:ℕ):ℝ)
  obtain ⟨B,hB,h⟩ := powers k
  refine ⟨272*B,by positivity,?_⟩
  intro p hp hp' s hs ht
  let e := p-k
  have he : e ≤ 0 := by
    have hn : (14:ℝ) ≤ k := by unfold k; exact_mod_cast (show 14 ≤ 14*l by omega)
    unfold e; linarith
  have hd := d_diff (deviation_pos hs ht.toCap)
  have h₀ := hd.differentiableAt (by decide)
  obtain ⟨hx,hx'⟩ := ht.d_bounds
  have hx₀ : 0 < d s := by linarith
  obtain ⟨hv,ha,hb⟩ := h p (d s) hp hp' hx hx'
  have hw := hs.width_pos
  have h₁ := slope_bound hs ht.toCap
  have h₂ := weight_bounds hs ht.toCap
  refine ⟨hd.rpow_const_of_ne hx₀.ne', ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx₀ hx' he,
    by linarith only [hB,hv]⟩, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [first_rpow h₀ hx₀.ne', abs_mul]
    exact (mul_le_mul ha (h₁ i) (abs_nonneg _) hB.le).trans (by
      linarith only [mul_pos hB (h₂ i).1])
  · rw [second_rpow hd hx₀.ne']
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le).trans ?_
    rw [abs_mul, abs_mul _ (first s d j), abs_mul _ (first s d i)]
    have h₃ := mul_le_mul ha (hessian_bound hs ht.toCap i j) (by positivity) hB.le
    have h₄ := mul_le_mul (mul_le_mul hb (h₁ i) (abs_nonneg _) hB.le)
      (h₁ j) (abs_nonneg _) (by have := (h₂ i).1; positivity)
    have h₅ := mul_le_mul_of_nonneg_left ht.width_bounds.2 (show 0 ≤ B*weight s i*weight s j by
      have := (h₂ i).1; have := (h₂ j).1; positivity)
    linarith only [h₃, mul_le_mul_of_nonneg_left h₄ hw.le, h₅]
  · rw [minus_rpow h₀ hx₀.ne', abs_mul]
    have h₃ := mul_le_mul ha (quotient_bound hs ht.toCap i j) (by positivity) hB.le
    linarith only [h₃, mul_pos (mul_pos hB (h₂ i).1) (h₂ j).1]

end CasseseChecks.Seed
