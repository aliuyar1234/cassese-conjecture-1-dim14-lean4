module

public import Checks.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from the unweighted scalar supports to the full signed profile.
`Refutation.lean` derives `SeedInput` from `Seed.seed_model`. -/

@[expose] public section

open Filter Topology

namespace CasseseChecks

open Seed

/-- Only a scalar support for the explicit *unweighted* `h` is asked for.
The directions tested in `Control.curvature` have nonnegative coordinates.
In particular this does not assume rank-one convexity on all matrices. -/
def SeedInput : Prop := ∀ᶠ l : ℕ in atTop,
  ∃ D ≥ (0:ℝ), ∃ C₀ : ℝ, ∃ C₁ ≥ (0:ℝ), ∃ C > (0:ℝ), ∃ r > (0:ℝ),
    ∀ s, Chamber s → s 0 = 1 → LiftData.spread s < r →
      ∃ A g, Control s C A g ∧ g s = h l D C₀ C₁ s ∧ (∀ᶠ y in 𝓝 s, g y ≤ h l D C₀ C₁ y)

theorem curvature_of_seed (hseed : SeedInput) : CurvatureInput := by
  filter_upwards [hseed, eventually_gt_atTop 0] with l h₀ hl
  obtain ⟨D,hD,C₀,C₁,hC₁,C,hC,ρ,hρ,hsupp⟩ := h₀
  obtain ⟨K,hK,hm⟩ := multiplier hl
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < ρ ∧ r < 1/800 :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds ((gt_mem_nhds hρ).and
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/800))))
  obtain ⟨r,⟨hr₀,hr₁,hr₂⟩,hroom⟩ := (hr.and (thin_room (B := 4*K*C) (by positivity))).exists
  have he : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < 1/2 :=
    (show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨η,⟨hη,hη'⟩,ho⟩ := (he.and
    (LiftData.tune l (h_cont l D C₀ C₁) d_cont hr₀ hr₂.le)).exists
  let c : Coefficients := ⟨D,C₀,C₁,r,η,η,hr₀,hη,hη⟩
  have he' : η < 1 := by linarith
  refine ⟨hl,c,(c.lift hl).glued_test hr₂.le he'
    (ho.mono fun _ h => h _ rfl rfl rfl rfl rfl) ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (7:ℝ) < 8 by norm_num))]
    with p hp hp'
  intro s hs hc hr'
  have hp₁ : 7 < p := hp
  have hp₂ : p < 8 := hp'
  have hthin : LiftData.spread s < r := hr'
  have ht := hthin.trans hr₂
  obtain ⟨A,g,hg,hg',hle⟩ := hsupp s hs hc.top (hthin.trans hr₁)
  exact c.tame hl hD hC₁ he'.le hC hp₁.le hs hc ht (hroom _ hc hthin)
    (hm p hp₁.le hp₂.le _ hs (hc.tube ht.le)) hg hg' hle

end CasseseChecks
