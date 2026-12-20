module

public import Checks.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized coefficient of `Z` contains `ω^ℓ`. This pays for up to
two last-slot derivatives, each costing at worst `ω⁻¹`. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks.Seed

open Jet LiftData

theorem Site.units {s : Spectrum} (hs : Site s) (l : ℕ) :
    unitSize l s * ratio s ^ l = spread s ^ (14*l) := by
  rw [unitSize,← mul_pow,ratio,mul_assoc,mul_div_cancel₀ _ hs.ht.ne',← pow_succ,pow_mul]

namespace Cost

noncomputable def push (s x : Spectrum) (i : Fin 14) :=
  mid s + spread s * x i / factor (ratio s) i
noncomputable def cost (l : ℕ) (s x : Spectrum) :=
  -(ratio s ^ l) * poly (14*l) s (push s x)

variable {s : Spectrum} {l : ℕ}

theorem cancel (hs : Site s) (y : Spectrum) : push s (pull s y) = y := by
  ext i; unfold push pull
  have := hs.pos
  have := (hs.factors i).1
  field_simp; ring

theorem cost_diff (hs : Site s) (l) : ContDiffAt ℝ 2 (cost l s) (node s).2 := by
  have he : push s (node s).2 = s := cancel hs s
  exact contDiffAt_const.mul (ContDiffAt.comp _ (g := poly (14*l) s) (f := push s)
    (by rw [he]; exact poly_diff hs _) (by unfold push; fun_prop))

theorem contact (hs : Site s) (l : ℕ) :
    Contact l s (fun y => 13^(14*l) * cost l s y) (fun y => -offset l y) := by
  have he (y) : unitSize l s * (13^(14*l) * cost l s (pull s y)) =
      -((13*spread s)^(14*l) * poly (14*l) s y) := by
    rw [cost,cancel hs,mul_pow,← hs.units]; ring
  refine ⟨(he s).trans (congrArg Neg.neg (value hs l)),?_⟩
  filter_upwards [upper hs l] with y h
  rw [he]; exact neg_le_neg h

private theorem pay (hs : Site s) (hl : 2 ≤ l) (i j) {x y C : ℝ}
    (he : factor (ratio s) i * factor (ratio s) j * x = -(ratio s ^ l) * y)
    (hy : |y| ≤ C) : |x| ≤ C := by
  have h := hs.rat
  have hi (a) : ratio s ≤ factor (ratio s) a := by unfold factor; split; exact le_rfl; exact hs.rat_le
  have ha := (hs.factors i).1
  have hb := (hs.factors j).1
  have hh : ratio s^l ≤ factor (ratio s) i * factor (ratio s) j :=
    (pow_le_pow_of_le_one h.le hs.rat_le hl).trans (by rw [sq]; exact mul_le_mul (hi i) (hi j) h.le ha.le)
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  rw [← abs_of_pos (mul_pos ha hb),← abs_mul,he,abs_mul,abs_neg,abs_of_pos (pow_pos h _),
    abs_of_pos (mul_pos ha hb)]
  exact mul_le_mul hh hy (abs_nonneg _) (mul_pos ha hb).le

noncomputable def budget (k : ℕ) : ℝ :=
  14*24^k + 14*(G k*5) + 14*(G k*256 + H k*5*5) + (H k + 14*G k*256)

theorem budget_pos (k : ℕ) : 0 < budget k := by unfold budget G H; positivity

theorem test (hs : Site s) (hl : 2 ≤ l) :
    Test (node s) (budget (14*l)) (-(budget (14*l)) + -(budget (14*l))) (cost l s) := by
  let k := 14*l
  have hk : 2 ≤ k := by unfold k; omega
  have hr := hs.pos
  have hr' := hs.rat
  have hc := cost_diff hs l
  have hd := poly_diff hs k
  have hg : 0 ≤ G k := by unfold G; positivity
  have hh : 0 ≤ H k := by unfold H; positivity
  have hv : 0 ≤ (24:ℝ)^k := by positivity
  obtain ⟨hv₁,hv₂,hv₃⟩ := poly_bounds hs k
  have he : (fun y => 1 * cost l s (pull s y)) = fun y => -(ratio s^l) * poly k s y := by
    ext y; rw [one_mul,cost,cancel hs]
  have h₁ (i) : first s (fun y => -(ratio s^l) * poly k s y) i =
      -(ratio s^l) * first s (poly k s) i := lin_scale (hd.differentiableAt (by decide)) _ (basis i)
  have h₂ (i j) : second s (fun y => -(ratio s^l) * poly k s y) i j =
      -(ratio s^l) * second s (poly k s) i j := bil_scale hd _ (basis i) (basis j)
  have hm (i j) : minus s (fun y => -(ratio s^l) * poly k s y) i j =
      -(ratio s^l) * minus s (poly k s) i j := by rw [minus,h₁,h₁,← mul_sub,mul_div_assoc,minus]
  have hb {x y : ℝ} (i j) (h : -(ratio s^l) * y =
      1/spread s^2 * factor (ratio s) i * factor (ratio s) j * x) (hy : |spread s^2*y| ≤ budget k) :
      |x| ≤ budget k := by
    refine pay hs hl i j ?_ hy
    rw [mul_left_comm (-(ratio s^l)),h]; field_simp
  have norm (i j) : |second (node s).2 (cost l s) i j| ≤ budget k := by
    have h := change_second hc 1 i j
    rw [he,h₂] at h
    exact hb i j h ((hv₃ i j).trans (by unfold budget; linarith only [hg,hh,hv]))
  have div (i j) : -budget k ≤ quot (node s) (cost l s) i j := by
    have h := change_quot hs hc 1 i j
    rw [he,hm] at h
    exact (abs_le.mp (hb i j h ((poly_minus hs hk i j).trans
      (by unfold budget; linarith only [hg,hh,hv])))).1
  refine ⟨⟨hc,?_,fun i => ?_,norm⟩,div,fun w hw => ?_⟩
  · change |cost l s (pull s s)| ≤ budget k
    rw [cost,cancel hs,abs_mul,abs_neg,abs_of_pos (pow_pos hr' _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr'.le hs.rat_le)).trans
      (hv₁.trans (by unfold budget; linarith only [hg,hh]))
  · have h := change_first hc 1 i
    rw [he,h₁] at h
    refine pay hs hl i 0 ?_ ((hv₂ i).trans (by unfold budget; linarith only [hg,hh,hv]))
    rw [mul_left_comm (-(ratio s^l)),h,show factor (ratio s) 0 = 1 by simp [factor]]
    field_simp
  · rw [testForm,← form_bil]
    exact add_le_add ((form_const _ hw).symm.le.trans
      (form_mono hw.1 fun i j => (abs_le.mp (norm i j)).1))
      ((form_const _ hw).symm.le.trans (form_mono hw.1 div))

theorem model (hl : 2 ≤ l) : ∃ C > (0:ℝ), ∀ s, Site s →
    Model l s C (-2*C) (fun y => -offset l y) ∧ offset l s ≤ unitSize l s * C := by
  let C := 13^(14*l) * budget (14*l)
  have hb := budget_pos (14*l)
  refine ⟨C,by unfold C; positivity,fun s hs => ?_⟩
  have hg := (test hs hl).scale (show (0:ℝ) ≤ 13^(14*l) by positivity)
  have hc := contact hs l
  refine ⟨⟨_,hg.relax le_rfl (by unfold C; exact le_of_eq (by ring)),hc⟩,?_⟩
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hg.val).1 (hs.size_pos l).le
  rw [hc.value,mul_neg] at h
  exact neg_le_neg_iff.mp h

end Cost
end CasseseChecks.Seed
