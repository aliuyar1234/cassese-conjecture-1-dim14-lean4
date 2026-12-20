module

public import Checks.WeightedJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One tube radius works for every amplitude between zero and one. -/

@[expose] public section

open Filter Topology Finset

namespace CasseseChecks

open Jet Shape Seed

structure Room (B : ℝ) (s : Spectrum) : Prop where
  sign : B * width s ≤ 1
  small : 2048*(slots.card:ℝ)^2 * (B*(width s)^2) ≤ width s / 65536
  jets : (slots.card:ℝ) * (B*(width s)^2) ≤ margin s

theorem thin_room {B : ℝ} (hB : 0 < B) : ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ s, Cap s → LiftData.spread s < r → Room B s := by
  have he (P a : ℝ) (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0:ℝ), P*(8*r) < a := by
    have hc : Continuous (fun r => P*(8*r)) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 0).eventually
      (gt_mem_nhds (by simpa)))
  filter_upwards [he B 1 zero_lt_one,
    he (2048*(slots.card:ℝ)^2*B) (1/65536) (by norm_num),
    he ((slots.card:ℝ)*B) (1/524288) (by norm_num)] with r h₁ h₂ h₃
  intro s hc hr
  have hw := hc.width_bounds.1
  have hw' : width s ≤ 8*r := by linarith only [hc.range_spread.2, hr]
  constructor
  · exact (mul_le_mul_of_nonneg_left hw' hB.le).trans h₁.le
  · have h := (mul_le_mul_of_nonneg_left hw' (by positivity)).trans h₂.le
    linarith only [mul_le_mul_of_nonneg_right h hw]
  · have h := (mul_le_mul_of_nonneg_left hw' (by positivity)).trans h₃.le
    unfold margin; linarith only [mul_le_mul_of_nonneg_right h hw]

variable {s : Spectrum} {τ B : ℝ} {g : Spectrum → ℝ}

theorem attenuate (hr : Room B s) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hg : ContDiffAt ℝ 2 g s) (hs : Copositive s g)
    (hv : |g s| ≤ B*(width s)^2) (h₁ : ∀ i, -(B*(width s)^2) ≤ first s g i)
    (h₂ : ∀ i j, i ≠ j → second s g i j ≤ B*(width s)^2)
    (hm : ∀ i j, i ≠ j → -(B*(width s)^2) ≤ minus s g i j) :
    Small s (τ*g s) ∧ Jet.Bounds s (fun y => τ*g y) := by
  have h₀ : ContDiffAt ℝ 2 (fun _ : Spectrum => τ) s := contDiffAt_const
  have hf (i) : first s (fun y => τ*g y) i = τ * first s g i := by
    rw [first, fderiv_const_mul (hg.differentiableAt (by decide)), smul_apply, smul_eq_mul, first]
  have hd (i j) : second s (fun y => τ*g y) i j = τ * second s g i j := by
    rw [Jet.second_mul h₀ hg]
    simp [first, second]
  have hl (i j) : minus s (fun y => τ*g y) i j = τ * minus s g i j := by
    rw [minus, hf, hf, ← mul_sub, mul_div_assoc, minus]
  have ht := mul_le_of_le_one_left ((abs_nonneg _).trans hv) hτ'
  have hlower (x : ℝ) (hx : -(B*(width s)^2) ≤ x) : -margin s ≤ (slots.card:ℝ)*(τ*x) := by
    have h : -(B*(width s)^2) ≤ τ*x := by
      linarith only [ht,mul_le_mul_of_nonneg_left hx hτ.le]
    linarith only [hr.jets,mul_le_mul_of_nonneg_left h slots_pos.le]
  refine ⟨?_,fun w hw => ?_,fun i => ?_,fun i j hij => ?_,fun i j hij => ?_⟩
  · rw [Shape.Small, abs_mul, abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv hτ.le).trans ht)
      (by positivity)).trans hr.small
  · simp only [coeff, hd, hl, ← mul_add, mul_assoc τ, ← mul_sum]
    exact mul_nonneg hτ.le (hs w hw)
  · rw [hf]; exact hlower _ (h₁ i)
  · rw [hd]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (h₂ i j hij) hτ.le).trans ht) slots_pos.le).trans hr.jets
  · rw [hl]; exact hlower _ (hm i j hij)

theorem Coefficients.tame {l : ℕ} (hl : 0 < l) (c : Coefficients) {p C K A : ℝ}
    (hD : 0 ≤ c.D) (hC₁ : 0 ≤ c.C₁) (hτ : c.τ ≤ 1) (hC : 0 < C) (hp : 7 ≤ p)
    (hs : Chamber s) (hc : Cap s) (hr : LiftData.spread s < 1/800) (hb : Room (4*K*C) s)
    (hf : Multiplier s K (fun y => (d y)^(p-((14*l:ℕ):ℝ))))
    (hg : Control s C A g) (he : g s = h l c.D c.C₀ c.C₁ s)
    (hle : ∀ᶠ y in 𝓝 s, g y ≤ h l c.D c.C₀ c.C₁ y) : Tame s ((c.lift hl).bump p) := by
  let f (y : Spectrum) := (d y)^(p-((14*l:ℕ):ℝ))
  let G (y : Spectrum) := f y * g y
  have hd : ContDiffAt ℝ 2 G s := hf.smooth.mul hg.smooth
  have hsign := hg.product_sign hs hc hf hb.sign
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hg.product_size hs hc hf hC
  obtain ⟨ha,hb'⟩ := attenuate hb c.hτ hτ hd hsign h₀ h₁ h₂ h₃
  have hq := c.bump_eq hl hp hs hc hr
  have ht : c.τ * G s = (c.lift hl).bump p s := by
    simp only [hq.self_of_nhds, weightedSeed, G, f, he]
  refine ⟨fun hz => ?_, ht ▸ ha, fun y => c.τ * G y, ht, ?_, contDiffAt_const.mul hd, hb'⟩
  · simp only [hq.self_of_nhds, weightedSeed]
    have hu := hc.tube hr.le
    exact mul_nonneg c.hτ.le (mul_nonneg (Real.rpow_nonneg (by linarith [hu.d_bounds.1]) _)
      (strip_nonneg hu hz l hD hC₁))
  · filter_upwards [hle,hq,hf.smooth.continuousAt.eventually
      (lt_mem_nhds (zero_lt_one.trans_le hf.value.1))] with y hy hy' hfy
    rw [hy', weightedSeed]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (le_of_lt hfy)) c.hτ.le

end CasseseChecks
