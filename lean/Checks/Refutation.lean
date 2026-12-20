module

public import Checks.Conditional
public import Checks.SeedModel
import Mathlib.Tactic.Positivity

/-! Cassese, Conjecture 1. The witness and both conclusions are closed
theorems. The interval is open on the left: the claim holds at `p = 7`. -/

@[expose] public section

open Filter Topology

namespace CasseseChecks

theorem seed_input : SeedInput := by
  filter_upwards [eventually_ge_atTop (100:ℕ)] with l hl
  obtain ⟨D,hD,C₀,C₁,hC₁,C,hC,a,ha,h⟩ := Seed.seed_model hl
  have hb : 0 < min a 1 := lt_min ha one_pos
  refine ⟨D,hD,C₀,C₁,hC₁,576*C/min a 1,by positivity,1,one_pos,fun s hs he _ => ?_⟩
  have ht : Seed.Site s := ⟨hs,hs.cap he⟩
  exact Seed.Model.control (by omega) ht hC hb (min_le_right ..)
    ((h s ht).relax le_rfl (min_le_left ..))

theorem counterexamples : ∀ᶠ l : ℕ in atTop, ∃ (hl : 0 < l) (c : Coefficients),
    ∀ᶠ p in 𝓝[>] (7:ℝ), Counterexample p (candidate c hl p) :=
  concrete_reduction (curvature_of_seed seed_input)

theorem failure_near_seven : ∀ᶠ p in 𝓝[>] (7:ℝ), ¬ Claim 14 p := by
  obtain ⟨_,_,_,h⟩ := counterexamples.exists
  exact h.mono fun _ hc => hc.not_claim

theorem failure_interval : ∃ ε > (0:ℝ), ∀ p : ℝ, 7 < p → p < 7 + ε → ¬ Claim 14 p := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp failure_near_seven
  exact ⟨b-7,sub_pos.mpr hb,fun p hp hp' => h ⟨hp,by rwa [add_sub_cancel] at hp'⟩⟩

theorem refutation : ¬ Conjecture := by
  obtain ⟨_,_,_,h⟩ := counterexamples.exists
  obtain ⟨_,hc⟩ := h.exists
  exact hc.refutes

end CasseseChecks
