module

public import Checks.Overlap
public import Checks.Concrete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two lengths in the normalized chamber: `width` omits slot 14,
`down s 13` includes it. Their ratio weights the last coordinate. -/

@[expose] public section

open Filter Finset Topology

namespace CasseseChecks

open Seed Shape LiftData

variable {s : Spectrum}

theorem Chamber.width_pos (hs : Chamber s) : 0 < width s :=
  sub_pos.mpr (hs.sorted (show (0:Fin 14) < 12 by decide))

theorem Cap.down_bounds (hc : Cap s) (i : Fin 14) : 0 ≤ down s i ∧ down s i ≤ down s 13 :=
  ⟨sub_nonneg.mpr (hc.sorted (Fin.zero_le _)), sub_le_sub_left (hc.sorted (by omega)) _⟩

theorem Cap.total_bounds (hc : Cap s) :
    down s 13 ≤ total s ∧ total s ≤ down s 13 + 13 * width s := by
  refine ⟨single_le_sum (f := down s) (fun i _ => (hc.down_bounds i).1) (mem_univ _), ?_⟩
  have he := sum_le_card_nsmul (univ.erase (13:Fin 14)) (down s) (width s)
    (fun i hi => sub_le_sub_left (hc.sorted (show i ≤ 12 by have := (mem_erase.mp hi).1; omega)) _)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  rw [total]
  norm_num at he
  linarith only [he]

theorem Cap.deviation_upper (hc : Cap s) : deviation s ≤ total s/14 := by
  have ht := (hc.down_bounds 13).1.trans hc.total_bounds.1
  have hh : ∑ i, (down s i)^2 ≤ total s * total s := by
    conv => rhs; arg 2; unfold total
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right ((hc.down_bounds i).2.trans hc.total_bounds.1)
        (hc.down_bounds i).1
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hh]⟩

theorem Cap.axis_distance (hc : Cap s) :
    down s 13 / 20 ≤ deviation s ∧ down s 13 / 14 - 2*width s ≤ deviation s := by
  let a := down s 13
  have ha : 0 ≤ a := (hc.down_bounds 13).1
  have hw : 0 ≤ width s := hc.width_bounds.1
  have haw : width s ≤ a := (hc.down_bounds 12).2
  have hsq : a^2 ≤ ∑ i, (down s i)^2 :=
    single_le_sum (f := fun i => (down s i)^2) (fun _ _ => sq_nonneg _) (mem_univ 13)
  have ht := hc.total_bounds
  have hsum : ∑ i, (down s i-total s/14)^2 = (∑ i, (down s i)^2) - (total s)^2/14 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    unfold total; push_cast; ring
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun i => (down s i-total s/14)^2)
    (subset_univ ({0,13} : Indices)) (fun _ _ _ => sq_nonneg _)
  rw [hsum] at hb
  simp only [sum_insert (by decide : (0:Fin 14) ∉ ({13}:Indices)), sum_singleton,
    show down s 0 = 0 from sub_self _] at hb
  change a/20 ≤ _ ∧ a/14 - 2*width s ≤ _
  have he : deviation s ^ 2 = ((∑ i, (down s i)^2) - (total s)^2/14)/182 :=
    Real.sq_sqrt (div_nonneg (le_trans (by positivity) hb) (by norm_num))
  have hd : 0 ≤ deviation s := Real.sqrt_nonneg _
  change (0-total s/14)^2 + (a-total s/14)^2 ≤ _ at hb
  have h₁ : a/20 ≤ deviation s := by
    nlinarith only [hd, ha, he, hb, sq_nonneg (a-2*total s/14)]
  refine ⟨h₁, ?_⟩
  have h₂ := pow_le_pow_left₀ (ha.trans ht.1) ht.2 2
  change total s ^ 2 ≤ (a + 13 * width s)^2 at h₂
  have h₃ : (a/14)^2 - (deviation s)^2 ≤ a/14 * (2 * width s) := by
    linarith only [he, hsq, h₂, mul_le_mul_of_nonneg_right haw hw, mul_nonneg ha hw]
  rcases ha.eq_or_lt with h|h
  · linarith
  apply le_of_mul_le_mul_left _ (show 0 < a/14 + deviation s by positivity)
  linarith only [h₃, mul_nonneg hw hd]

theorem Tube.d_bounds (ht : Tube s) : 1/2 ≤ d s ∧ d s ≤ 1 := by
  have ht₁ := ht.total_bounds.2
  rw [width, down, ht.top] at ht₁
  rw [Seed.d, ht.top]
  constructor
  · linarith only [ht₁, ht.near, (abs_le.mp (ht.bound 13)).1,
      show 0 ≤ deviation s from Real.sqrt_nonneg _]
  · linarith only [ht.deviation_upper]

namespace Seed

noncomputable def weight (s : Spectrum) (i : Fin 14) :=
  if i = 13 then width s / down s 13 else 1

theorem weight_bounds (hs : Chamber s) (hc : Cap s) (i : Fin 14) :
    0 < weight s i ∧ weight s i ≤ 1 := by
  have h := hs.width_pos
  have h' : width s ≤ down s 13 := (hc.down_bounds 12).2
  have ha := h.trans_le h'
  unfold weight
  split
  · exact ⟨div_pos h ha, (div_le_one ha).mpr h'⟩
  · exact ⟨zero_lt_one,le_rfl⟩

theorem walls_nonneg (l : ℕ) (s : Spectrum) : 0 ≤ walls l s := by
  refine sum_nonneg fun j _ => pow_nonneg ?_ _
  obtain ⟨x,_,h⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (f := atGap j s) (by unfold atGap; fun_prop)
  rw [gap,h]; exact abs_nonneg _

theorem strip_nonneg (ht : Tube s) (hz : |s 13| ≤ 1/2) (l : ℕ) {D C₀ C₁ : ℝ}
    (hd : 0 ≤ D) (hc : 0 ≤ C₁) : 0 ≤ h l D C₀ C₁ s := by
  have hr : 0 ≤ spread s := by linarith only [ht.range_spread.2, ht.width_bounds.1]
  have he : spread s ≤ extra s := by
    unfold spread extra low
    linarith only [(abs_le.mp hz).2, ht.low (i := 10) (by decide), ht.low (i := 11) (by decide),
      ht.near, ht.le 0, ht.le 1, ht.le 2, ht.le 3]
  have he' := hr.trans he
  have ht₂ : 0 ≤ moment 2 s := moment_nonneg s 1
  have ht₂₄ : 0 ≤ moment 24 s := moment_nonneg s 12
  have hh : 0 ≤ root (spread s) (moment 24 s) := by unfold root; positivity
  have hv : 0 ≤ scatter s := by unfold scatter; positivity
  have hf : 0 ≤ root (spread s) (moment 24 s) - 3/5*spread s^2 + moment 2 s/200 +
      (14*l:ℝ)/10*spread s*extra s + extra s^2 := by
    linarith only [hh, ht₂, pow_le_pow_left₀ hr he 2, sq_nonneg (spread s),
      show 0 ≤ (14*l:ℝ)/10*spread s*extra s by positivity]
  refine add_nonneg (mul_nonneg hc (walls_nonneg l s)) (le_max_of_le_left ?_)
  unfold raw; dsimp only; positivity

end Seed

noncomputable def weightedSeed (l : ℕ) (D C₀ C₁ p : ℝ) (s : Spectrum) :=
  d s ^ (p - ((14*l:ℕ):ℝ)) * h l D C₀ C₁ s

theorem Coefficients.bump_eq {l : ℕ} (hl : 0 < l) (c : Coefficients) {p : ℝ} (hp : 7 ≤ p)
    (hs : Chamber s) (hc : Cap s) (hr : spread s < 1/800) :
    (c.lift hl).bump p =ᶠ[𝓝 s] (fun y => c.τ * weightedSeed l c.D c.C₀ c.C₁ p y) := by
  filter_upwards [hs.near, (spread_cont.continuousAt.tendsto.comp (norm_shift hc)).eventually
    (gt_mem_nhds hr)] with y hy hy'
  have ht := hy.normalize.2.tube (le_of_lt hy')
  have hn : 0 < ‖y‖ := hy.sup_eq.symm ▸ hy.2 0 (by decide)
  have hd : 0 ≤ d y := by
    rw [← smul_inv_smul₀ hn.ne' y, d_scale _ hn.le]
    exact mul_nonneg hn.le (le_trans (by norm_num) ht.d_bounds.1)
  simp only [bump, perturb, lift, weightedSeed, degree, max_eq_right hp, max_eq_right ht.d_bounds.1]
  simp only [d_scale _ (inv_nonneg.mpr hn.le), h_scale hl _ _ _ _ (inv_nonneg.mpr hn.le),
    Real.mul_rpow (inv_nonneg.mpr hn.le) hd, Real.inv_rpow hn.le,
    Real.rpow_sub hn, Real.rpow_natCast, inv_pow]
  field_simp

end CasseseChecks
