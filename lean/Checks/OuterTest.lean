module

public import Checks.OuterBounds
public import Checks.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second variation of the actual exterior profile. The minor contribution
pays for the full loss uniformly on a neighborhood of the reflection. -/

@[expose] public section

open Finset Filter Topology Matrix

namespace CasseseChecks.Shape

open SVD Exterior

variable {s : Spectrum} {η p : ℝ}

theorem minor_pos (hs : Chamber s) : 0 < minorNorm s := by
  obtain ⟨I,hI⟩ := across_nonempty (show (0:Fin 14) ≠ 13 by decide)
  have h : 0 < mass s I + mass s (exchange 0 13 I) := by
    rw [pair_mass _ hI]
    refine mul_pos (hs.sum_pos (by decide)) (add_pos (prod_pos fun i hi => hs.2 _ ?_)
      (prod_pos fun i hi => hs.2 _ (mem_erase.mp hi).1))
    exact fun e => (mem_compl.mp (mem_filter.mp hI).2.2) (e ▸ (mem_erase.mp hi).2)
  rw [minorNorm, Real.sqrt_pos]
  refine mul_pos (inv_pos.mpr slots_pos) (sum_pos' (fun _ _ => sq_nonneg _) ?_)
  have he (J : Indices) (hj : J ∈ slots) (hm : 0 < mass s J) :
      ∃ K ∈ slots, 0 < ((part s K + part s Kᶜ)/2)^2 :=
    ⟨J, hj, pow_pos (div_pos hm (by norm_num)) _⟩
  rcases lt_or_ge 0 (mass s I) with h₁ | h₁
  · exact he I (mem_filter.mp hI).1 h₁
  exact he _ (mem_filter.mp (exchange_mem 0 13 I hI)).1 (by linarith)

theorem correction_smooth (hs : Chamber s) (η p : ℝ) : ContDiffAt ℝ 2 (correction η p) s := by
  have hn := minor_pos hs
  have ht : ContDiffAt ℝ 2 minorNorm s := by
    unfold minorNorm at hn ⊢
    refine ContDiffAt.sqrt (contDiffAt_const.mul (ContDiffAt.sum fun I _ => ?_))
      (Real.sqrt_pos.mp hn).ne'
    exact (((part_smooth _ I).add (part_smooth _ Iᶜ)).div_const 2).pow 2
  exact contDiffAt_const.mul (ht.rpow_const_of_ne hn.ne')

theorem correction_bound (hs : Chamber s) (hη : 0 < η) (ha : 1 ≤ alpha p)
    (ha' : alpha p ≤ 2) (u v : Spectrum) :
    η/4 * (alpha p*(alpha p-1)*minorNorm s^(alpha p-2)*leading (diagonal s) (vecMulVec u v)) ≤
      variation s (correction η p) u v := by
  have he : psi (diagonal s) = minorNorm s := by rw [psi, signed_diagonal hs]
  have h := psi_curvature (diagonal s) u v (alpha p) ha ha' (he.symm ▸ minor_pos hs)
  rw [he] at h
  rw [← ray_variation hs u v (correction_smooth hs η p)]
  change _ ≤ deriv (deriv fun t => η/4 * (psi (diagonal s + t • vecMulVec u v))^(alpha p)) 0
  rw [scaled_second]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem alpha_interval (hp : 7 < p) (hp' : p < 8) : 1 < alpha p ∧ alpha p ≤ 2 := by
  rw [alpha, degree, max_eq_right hp.le]; constructor <;> linarith

theorem safe_test (hs : Chamber s) (hc : Cap s) (hp : 7 < p) (hp' : p < 8)
    (hη : 0 < η) (hq : 0 ≤ Q η p) (h : Q η p * s 12 ≤ P η p) :
    SpectralTest (exterior η p) s := by
  have h₁ := base_smooth hs η p
  have h₂ := correction_smooth hs η p
  refine ⟨_, rfl, Eventually.of_forall (fun _ => le_rfl), h₁.add h₂, fun u v => ?_⟩
  rw [exterior, variation_add h₁ h₂]
  refine add_nonneg (base_safe hs hc hp.le hp' hq h u v) ?_
  obtain ⟨ha,ha'⟩ := alpha_interval hp hp'
  refine le_trans ?_ (correction_bound hs hη ha.le ha' u v)
  have hm := minor_pos hs
  have hb := sub_pos.mpr ha
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (leading_nonneg _ _))

private theorem absorb {X a : ℝ} (hp : 7 < p) (hp' : p < 8) (hη : 0 < η)
    (hx : 0 < X) (h : X^(2-alpha p) < a/4096) :
    34*(Q η p-P η p) ≤ η/4 * (alpha p*(alpha p-1)*X^(alpha p-2)*a) := by
  have ha := (alpha_interval hp hp').1
  have h₀ : 4096 ≤ X^(alpha p-2)*a := by
    rw [← neg_sub 2, Real.rpow_neg hx.le, le_inv_mul_iff₀ (by positivity)]
    linarith only [h]
  have h₁ : 34*(2*p) ≤ alpha p/4*(X^(alpha p-2)*a) := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ alpha p by linarith), ha, hp']
  rw [deficit hp.le]
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hη.le (sub_nonneg.mpr ha.le))]

private theorem mirror_values : part (axis (-1)) univ = -1 ∧ minorNorm (axis (-1)) = 0 := by
  have h (I : Indices) : part (axis (-1)) I = if 13 ∈ I then -1 else 1 :=
    prod_ite_eq' _ _ (fun _ => -1)
  have he (I : Indices) (_ : I ∈ slots) : ((part (axis (-1)) I + part (axis (-1)) Iᶜ)/2)^2 = 0 := by
    by_cases hi : 13 ∈ I <;> simp [h, hi]
  simp [minorNorm, sum_congr rfl he, h univ]

theorem reflection_test (hη : 0 < η) :
    ∀ᶠ z : ℝ × Spectrum in 𝓝 (7,axis (-1)), Chamber z.2 → Cap z.2 →
      7 < z.1 → z.1 < 8 → 0 ≤ P η z.1 → SpectralTest (exterior η z.1) z.2 := by
  obtain ⟨c,hc,he⟩ := leading_near
  have hn : Continuous (fun z : ℝ × Spectrum => minorNorm z.2) := by
    unfold minorNorm part; fun_prop
  have ha : Continuous (fun z : ℝ × Spectrum => 2-alpha z.1) := by unfold alpha degree; fun_prop
  have hm := (hn.tendsto (7,axis (-1))).rpow (ha.tendsto _) (.inr (by norm_num [alpha,degree]))
  have hd : Continuous (fun z : ℝ × Spectrum => part z.2 univ) := by unfold part; fun_prop
  have hD := (hd.tendsto (7,axis (-1))).eventually (gt_mem_nhds
    (show part (axis (-1)) univ < 0 by rw [mirror_values.1]; norm_num))
  have hlt : minorNorm (axis (-1)) ^ (2-alpha 7) < c/4096 := by
    rw [mirror_values.2]; norm_num [alpha,degree]; positivity
  filter_upwards [hD,hm.eventually (gt_mem_nhds hlt),
    (continuous_snd.matrix_diagonal.tendsto ((7:ℝ),axis (-1))).eventually he]
    with z hdet hΨ hlead
  intro hs ht hp hp' hP
  have h₁ := base_smooth hs η z.1
  have h₂ := correction_smooth hs η z.1
  refine ⟨_, rfl, Eventually.of_forall (fun _ => le_rfl), h₁.add h₂, unit_test ?_⟩
  intro u v hu hv
  obtain ⟨hα,hα'⟩ := alpha_interval hp hp'
  have hQ : P η z.1 ≤ Q η z.1 := by
    rw [← sub_nonneg, deficit hp.le]
    have : 0 < z.1 := by linarith
    have := sub_pos.mpr hα
    positivity
  rw [exterior, variation_add h₁ h₂]
  have hbase := base_loss hs ht hp.le hp' hP hQ (le_of_lt hdet) u v hu hv
  have hpaid := absorb hp hp' hη (minor_pos hs) (lt_of_lt_of_le hΨ
    (div_le_div_of_nonneg_right (hlead u v hu hv) (by norm_num)))
  linarith only [hbase, hpaid.trans (correction_bound hs hη hα.le hα' u.ofLp v.ofLp)]

end CasseseChecks.Shape
