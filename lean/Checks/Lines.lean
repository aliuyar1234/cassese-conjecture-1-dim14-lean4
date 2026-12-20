module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from second variations at active branches to convexity on lines.
    No finiteness assumption on the set of branch changes is necessary. -/

@[expose] public section

open Filter Set Topology

namespace CasseseChecks

def LowerTestAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (d : ℝ), g t = f t ∧ (∀ᶠ u in 𝓝 t, g u ≤ f u) ∧
    (∀ᶠ u in 𝓝 t, DifferentiableAt ℝ g u) ∧ HasDerivAt (deriv g) d t ∧ 0 ≤ d

def HasLowerTests (f : ℝ → ℝ) : Prop := ∀ t, LowerTestAt f t

private theorem second_nonpos {g : ℝ → ℝ} {t : ℝ} (hm : IsLocalMax g t)
    (hc : ContinuousAt g t) : deriv (deriv g) t ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have heq : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [hm, hl] with u hu hv using le_antisymm hu hv
  have hz := heq.deriv.deriv_eq
  rw [deriv_const', deriv_const] at hz
  exact hp.ne' hz

/-- A continuous function with a lower test of nonnegative curvature at every
point is convex. The lower test only needs the curvature sign at contact. -/
theorem convex_of_lower_tests (f : ℝ → ℝ) (hf : Continuous f) (ht : HasLowerTests f) :
    ConvexOn ℝ univ f := by
  refine convexOn_of_slope_mono_adjacent (convex_univ) ?_
  intro x y z _ _ hxy hyz
  by_contra! h
  have hx := sub_pos.mpr hxy
  have hy := sub_pos.mpr hyz
  have hz := sub_pos.mpr (hxy.trans hyz)
  let D := (z-x)*f y + (f x-f z)*y + x*f z - z*f x
  have hD : 0 < D := by
    dsimp only [D]
    linarith only [(div_lt_div_iff₀ hy hx).mp h]
  let ε := D / (2*(y-x)*(z-y))
  have he : 0 < ε := by unfold ε; positivity
  let b := f x - f z - ε*(x+z)
  let c := x*f z - z*f x + ε*x*z
  let q := fun t : ℝ => ε*t^2 + b*t + c
  let F := fun t : ℝ => (z-x)*f t + q t
  have hFx : F x = 0 := by dsimp only [F, q, b, c]; ring
  have hFz : F z = 0 := by dsimp only [F, q, b, c]; ring
  have hFy : 0 < F y := by
    have heq : ε * (2*(y-x)*(z-y)) = D := div_mul_cancel₀ _ (by positivity)
    have hid : 2*F y = 2*D - ε * (2*(y-x)*(z-y)) := by
      dsimp only [F, q, b, c, D]
      ring
    linarith
  have hcont : Continuous F := by unfold F q; fun_prop
  obtain ⟨t, ⟨h₁, h₂⟩, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hxy.trans hyz).le) hcont.continuousOn
  have hpos := hFy.trans_le (hmax (show y ∈ Icc x z from ⟨hxy.le, hyz.le⟩))
  have hxt : x < t := lt_of_le_of_ne h₁ (fun heq => hpos.ne' (heq ▸ hFx))
  have htz : t < z := lt_of_le_of_ne h₂ (fun heq => hpos.ne' (heq.symm ▸ hFz))
  obtain ⟨g, d, heq, hle, hg, hd, hd₀⟩ := ht t
  let G := fun u : ℝ => (z-x)*g u + q u
  have hGt : G t = F t := by dsimp only [G, F]; rw [heq]
  have hm : IsLocalMax G t := by
    filter_upwards [hle, Icc_mem_nhds hxt htz] with u hu hu'
    rw [hGt]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hu hz.le) _) (hmax hu')
  have hder (u : ℝ) (hu : DifferentiableAt ℝ g u) :
      HasDerivAt G ((z-x)*deriv g u + (2*ε*u+b)) u := by
    have hq := ((((hasDerivAt_pow 2 u).const_mul ε).add
      ((hasDerivAt_id' u).const_mul b)).add_const c)
    apply ((hu.hasDerivAt.const_mul (z-x)).add hq).congr_deriv
    simp
    ring
  have hd₂ : HasDerivAt (deriv G) ((z-x)*d + 2*ε) t := by
    have hq := (((hasDerivAt_id' t).const_mul (2*ε)).add_const b)
    refine (((hd.const_mul (z-x)).add hq).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hg] with u hu using (hder u hu).deriv
  have hbad := second_nonpos hm (hder t hg.self_of_nhds).continuousAt
  rw [hd₂.deriv] at hbad
  linarith only [hbad, he, mul_nonneg hz.le hd₀]

/-- For each fixed direction, a dense set of good translates suffices. -/
theorem convex_on_all_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : Continuous f) (h : E)
    (hd : Dense {x : E | HasLowerTests fun t : ℝ => f (x + t • h)}) (x : E) :
    ConvexOn ℝ univ (fun t : ℝ => f (x + t • h)) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  have hc : IsClosed {x : E | f (x + (a • y + b • z) • h) ≤
      a • f (x + y • h) + b • f (x + z • h)} := isClosed_le (by fun_prop) (by fun_prop)
  apply hc.closure_subset_iff.mpr _ (hd x)
  intro u hu
  exact (convex_of_lower_tests _ (by fun_prop) hu).2 (mem_univ y) (mem_univ z) ha hb hab

end CasseseChecks
