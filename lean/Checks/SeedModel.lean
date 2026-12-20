module

public import Checks.CoreModel
public import Checks.CostModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The active branch determines which lower support to use. `C₀` first
restricts activity of `raw`; only then is the extra wall coefficient `C₁`
chosen to cover the negative cost of the other branch. -/

@[expose] public section

namespace CasseseChecks.Seed

variable {l : ℕ} {D C₀ : ℝ} {s : Spectrum}

theorem gap_room (hl : 2 ≤ l) (hD : 0 ≤ D) : ∃ b > (0:ℝ), ∀ s, Site s →
    unitSize l s * b ≤ raw l D s + offset l s := by
  have hc : Continuous (fun p : Node => Core.branch l D p p.2 + p.1^l) :=
    ((Core.branch_diff l D).continuous.comp (f := fun p : Node => (p,p.2)) (by fun_prop)).add
      (continuous_fst.pow l)
  have hp (p : Node) (hb : Box p) : 0 < Core.branch l D p p.2 + p.1^l := by
    rw [Core.branch,Core.penalty,Core.prefactor_at hb,one_mul,add_right_comm]
    exact add_pos_of_pos_of_nonneg (Core.base_room hb l) (by unfold scatter; positivity)
  obtain ⟨_,_,b,hb,h⟩ := dominate compact_box (f := fun _ => 0) continuous_const hc
    (fun _ _ => le_rfl) (fun p hb _ => hp p hb)
  refine ⟨b,hb,fun s hs => ?_⟩
  have hh := h (node s) hs.box
  rw [mul_zero,add_zero] at hh
  have he := mul_le_mul_of_nonneg_left hh (hs.size_pos l).le
  rw [mul_add,(Core.contact hs hl D).value,show (node s).1 = ratio s from rfl,hs.units] at he
  exact he.trans (add_le_add_right (offset_bound _ _ hs.cap.sorted) _)

theorem first_active (hs : Site s) {A Z δ : ℝ} (hc : 0 < C₀) (he : C₀ * δ = A + Z)
    (hr : |raw l D s| ≤ unitSize l s * A) (hz : offset l s ≤ unitSize l s * Z)
    (h : C₀ * walls l s - offset l s ≤ raw l D s) : Wall.totalPeak l (node s) ≤ δ := by
  apply le_of_mul_le_mul_left _ (mul_pos (hs.size_pos l) hc)
  rw [mul_assoc,mul_assoc _ C₀ δ,he,mul_add,mul_left_comm,← Wall.total_eq hs]
  linarith only [h,hz,(abs_le.mp hr).2]

theorem second_active (hs : Site s) {b : ℝ} (hc : 0 < C₀)
    (hr : unitSize l s * b ≤ raw l D s + offset l s)
    (h : raw l D s ≤ C₀ * walls l s - offset l s) : b / C₀ ≤ Wall.totalPeak l (node s) := by
  apply (div_le_iff₀' hc).mpr
  apply le_of_mul_le_mul_left _ (hs.size_pos l)
  rw [mul_left_comm _ C₀,← Wall.total_eq hs]
  linarith only [hr,h]

theorem seed_model (hl : 100 ≤ l) : ∃ D ≥ (0:ℝ), ∃ C₀ : ℝ, ∃ C₁ ≥ (0:ℝ),
    ∃ C > (0:ℝ), ∃ a > (0:ℝ), ∀ s, Site s → Model l s C a (h l D C₀ C₁) := by
  have hl' : 2 ≤ l := by omega
  obtain ⟨D,hD,δ,hδ,A,hA,a,ha,hraw⟩ := Core.model hl
  obtain ⟨Z,hZ,hcost⟩ := Cost.model hl'
  obtain ⟨b,hb,hgap⟩ := gap_room hl' hD.le
  let C₀ := (A+Z)/δ
  have hc : 0 < C₀ := by unfold C₀; positivity
  have he : C₀ * δ = A + Z := div_mul_cancel₀ _ hδ.ne'
  obtain ⟨W,hW,v,hv,hw⟩ := Wall.model hl' (div_pos hb hc)
  let C₁ := (a+2*Z)/v
  have hc' : 0 < C₁ := by unfold C₁; positivity
  have he' : C₁ * v = a + 2*Z := div_mul_cancel₀ _ hv.ne'
  refine ⟨D,hD.le,C₀,C₁,hc'.le,C₁*W + (A + (C₀*W + Z)),by positivity,a,ha,fun s hs => ?_⟩
  obtain ⟨hr,hr'⟩ := hraw s hs
  obtain ⟨hz,hz'⟩ := hcost s hs
  obtain ⟨hw₀,hw₁⟩ := hw s hs
  rcases le_total (C₀*walls l s - offset l s) (raw l D s) with h₁|h₂
  · have m := (hw₀.scale hc'.le).add (hr' (first_active hs hc he hr hz' h₁))
    refine (m.relax (add_le_add_right (le_add_of_nonneg_right (by positivity)) _)
      (by simp)).raise ?_ (fun y => add_le_add_right (le_max_left ..) _)
    rw [h,max_eq_left h₁]
  · have m := ((hw₁ (second_active hs hc (hgap s hs) h₂)).scale hc'.le).add
      ((hw₀.scale hc.le).add hz)
    refine (m.relax (add_le_add_right (le_add_of_nonneg_left hA.le) _)
      (by rw [he']; linarith)).raise ?_ ?_
    · rw [h,max_eq_right h₂,sub_eq_add_neg]
    · intro y; rw [h,← sub_eq_add_neg]; exact add_le_add_right (le_max_right ..) _

end CasseseChecks.Seed
