module

public import Checks.Unscale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full local lift, including switches at determinant zero. The
hypotheses on the perturbation use only its ordered scalar profile. -/

@[expose] public section

open Filter Topology

namespace CasseseChecks

open Shape

structure Tame (s : Spectrum) (H : Spectrum → ℝ) : Prop where
  strip : |s 13| ≤ 1/2 → 0 ≤ H s
  small : Small s (H s)
  support : ∃ g, g s = H s ∧ (∀ᶠ y in 𝓝 s, g y ≤ H y) ∧ ContDiffAt ℝ 2 g s ∧ Jet.Bounds s g

namespace LiftData

variable {l : ℕ} (L : LiftData l) {s : Spectrum} {p : ℝ}

noncomputable def bump (p : ℝ) (s : Spectrum) := ‖s‖^p * L.perturb p (‖s‖⁻¹ • s)
noncomputable def innerProfile (p : ℝ) (s : Spectrum) := ‖s‖^p * L.inside p (‖s‖⁻¹ • s)

def Estimates (p : ℝ) := ∀ s, Chamber s → Cap s → spread s < L.r₀ → Tame s (L.bump p)

theorem norm_shift (hc : Cap s) : Tendsto (fun v : Spectrum => ‖v‖⁻¹ • v) (𝓝 s) (𝓝 s) := by
  have h : ContinuousAt (fun v : Spectrum => ‖v‖⁻¹ • v) s := by fun_prop (disch := simp [hc.norm])
  simpa only [hc.norm, inv_one, one_smul] using h.tendsto

theorem spread_cont : Continuous spread := by unfold spread; fun_prop

theorem thin_near (hs : Chamber s) (hc : Cap s) (hr : spread s < L.r₀) :
    ∀ᶠ y in 𝓝 s, Chamber y ∧ spread (‖y‖⁻¹ • y) < L.r₀ :=
  hs.near.and ((spread_cont.continuousAt.tendsto.comp (norm_shift hc)).eventually (gt_mem_nhds hr))

private theorem positive_side (ht : Tube s) (h : Tame s (L.bump p)) (hz : -(1/2) ≤ s 13) :
    L.inside p s = background p s + L.perturb p s := by
  rcases le_total (1/2) (s 13) with h₁|h₁
  · have hw : 1 ≤ max 0 (2*s 13) := le_trans (by linarith) (le_max_right _ _)
    simp [inside, min_eq_left hw, mix]
  · have hb := abs_le.mpr ⟨hz,h₁⟩
    have hp := h.strip hb
    simp only [bump, ht.norm, Real.one_rpow, one_mul, inv_one, one_smul] at hp
    rw [inside, continued_eq ht, frozen_strip ht hb, max_eq_right (le_add_of_nonneg_right hp), mix]
    ring

private theorem negative_side (ht : Tube s) (hz : s 13 ≤ 0) (p : ℝ) :
    L.inside p s = max (background p s) (frozen p withoutLast s + L.perturb p s) := by
  have hw : 2*s 13 ≤ 0 := by linarith
  simp [inside, max_eq_left hw, mix, continued_eq ht]

private theorem positive_inner (hs : Chamber s) (hc : Cap s) (hr : spread s < L.r₀)
    (hr' : L.r₀ ≤ 1/800) (hp : 7 ≤ p) (he : L.Estimates p) (hz : 0 ≤ s 13) :
    ∀ᶠ y in 𝓝 s, L.innerProfile p y = background p y + L.bump p y := by
  have h₀ := ((continuous_apply 13).tendsto s |>.comp (norm_shift hc)).eventually
    (lt_mem_nhds (show -(1/2) < s 13 by linarith))
  filter_upwards [L.thin_near hs hc hr, h₀] with y hy hy'
  obtain ⟨h₁,h₂⟩ := hy.1.normalize
  have h := L.positive_side (h₂.tube (hy.2.le.trans hr')) (he _ h₁ h₂ hy.2) (le_of_lt hy')
  rw [innerProfile, h, mul_add, (unscale hy.1 hp).1, bump]

private theorem negative_inner (hs : Chamber s) (hc : Cap s) (hr : spread s < L.r₀)
    (hr' : L.r₀ ≤ 1/800) (hp : 7 ≤ p) (hz : s 13 < 0) :
    ∀ᶠ y in 𝓝 s, L.innerProfile p y = max (background p y) (frozen p withoutLast y + L.bump p y) := by
  have h₀ := ((continuous_apply 13).tendsto s |>.comp (norm_shift hc)).eventually (gt_mem_nhds hz)
  filter_upwards [L.thin_near hs hc hr, h₀] with y hy hy'
  have h := L.negative_side (hy.1.normalize.2.tube (hy.2.le.trans hr')) (le_of_lt hy') p
  rw [innerProfile, h, mul_max_of_nonneg _ _ (by positivity), mul_add,
    (unscale hy.1 hp).1, (unscale hy.1 hp).2, bump]

theorem inner_test (hs : Chamber s) (hc : Cap s) (hr : spread s < L.r₀)
    (hr' : L.r₀ ≤ 1/800) (hp : 7 < p) (hp' : p < 8) (he : L.Estimates p) :
    SpectralTest (L.innerProfile p) s := by
  have ht := hc.tube (hr.le.trans hr')
  have ha : 1 < alpha p ∧ alpha p ≤ 5/4 := by
    rw [alpha, degree, max_eq_right hp.le]; constructor <;> linarith
  have ha' : alpha p < 2 := by linarith [ha.2]
  have h := he _ hs hc hr
  obtain ⟨g,hg,hle,hd,hb⟩ := h.support
  rcases le_or_gt 0 (s 13) with hz|hz
  · have hf := L.positive_inner hs hc hr hr' hp.le he hz
    have hpos := frozen_test hs hc ha.1 ha' (takeLarger_choice s) (fun I => (chosen hs I).1)
      (fun I => selected_bound (chosen hs I).2) (positive_reserve hs ht hz ha.1 ha.2) hb hd
    obtain ⟨hc',hc''⟩ := contact hs p ha'.le
    refine hpos.touch ?_ ?_
    · rw [Pi.add_apply, hc', hg, hf.self_of_nhds]
    · filter_upwards [hf, hle] with y hy hy'
      rw [hy]; exact add_le_add (hc'' y) hy'
  have hf := L.negative_inner hs hc hr hr' hp.le hz
  rcases le_total (frozen p withoutLast s + L.bump p s) (background p s) with hA|hA
  · refine (background_test hs ha.1 ha').touch ?_ ?_
    · rw [hf.self_of_nhds, max_eq_left hA]
    · filter_upwards [hf] with y hy
      rw [hy]; exact le_max_left _ _
  have hrsv := continued_reserve hs ht hz.le ha.1 ha.2 h.small hA
  have hprod (I) : part s (withoutLast I)*part s (withoutLast I)ᶜ ≤
      part s (withoutLast I)*part s (withoutLast I) :=
    mul_le_mul_of_nonneg_left ((other_nonpos hs hz.le I).trans (without_pos hs I).le)
      (without_pos hs I).le
  have hneg := frozen_test hs hc ha.1 ha' without_choice (fun I => (without_pos hs I).ne')
    hprod hrsv hb hd
  refine hneg.touch ?_ ?_
  · rw [Pi.add_apply, hg, hf.self_of_nhds, max_eq_right hA]
  · filter_upwards [hf, hle] with y hy hy'
    rw [hy]; exact le_trans (add_le_add_right hy' _) (le_max_right _ _)

end LiftData
end CasseseChecks
