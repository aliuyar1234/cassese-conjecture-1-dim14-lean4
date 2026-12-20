module

public import Checks.OuterJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform estimates for the part of the exterior curvature that can be
negative. The denominator of a mixed term is not bounded away from zero. -/

@[expose] public section

open Finset Matrix

namespace CasseseChecks

theorem variation_scale (s : Spectrum) (g : Spectrum → ℝ) (u v : Spectrum) (a b : ℝ) :
    variation s g (a • u) (b • v) = (a*b)^2 * variation s g u v := by
  have hac (H : Exterior.Mat) (c : ℝ) : SVD.acceleration s (c • H) =
      c^2 • SVD.acceleration s H := by
    ext i
    simp only [SVD.acceleration, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_add, ← mul_sub, mul_pow, mul_pow, mul_add (c^2), mul_div_assoc, mul_div_assoc]
  have hv : (a • u)*(b • v) = (a*b) • (u*v) := by
    ext i; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [variation, variation, hv, smul_vecMulVec, vecMulVec_smul, smul_smul, hac, map_smul,
    map_smul, _root_.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem unit_test {s : Spectrum} {g : Spectrum → ℝ}
    (h : ∀ u v : Space, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ variation s g u.ofLp v.ofLp) (x y : Spectrum) :
    0 ≤ variation s g x y := by
  let u : Space := WithLp.toLp 2 x
  let v : Space := WithLp.toLp 2 y
  have unit (w : Space) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have he : variation s g x y = (‖u‖*‖v‖)^2 *
      variation s g (‖u‖⁻¹ • u).ofLp (‖v‖⁻¹ • v).ofLp := by
    rw [← variation_scale, ← WithLp.ofLp_smul 2 ‖u‖ (‖u‖⁻¹ • u), ← WithLp.ofLp_smul 2 ‖v‖ (‖v‖⁻¹ • v)]
    have hn (w : Space) : ‖w‖ • ‖w‖⁻¹ • w = w := by
      by_cases hw : w = 0
      · simp [hw]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w
    rw [hn, hn]
  rw [he]
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  exact mul_nonneg (sq_nonneg _) (h _ _ (unit _ hu) (unit _ hv))

namespace Shape

variable {s : Spectrum} {p η : ℝ}

theorem deficit (hp : 7 ≤ p) (η : ℝ) : Q η p-P η p = 2*p*η*(alpha p-1) := by
  rw [Q, P, cb, ca, alpha, degree, max_eq_right hp]; ring

private theorem minors_le (hc : Cap s) (i : Fin 14) : |part s (univ.erase i)| ≤ s 12 := by
  have h : |s 12| = s 12 := abs_of_nonneg (hc.sign 12 (by decide))
  by_cases hi : i = 12
  · exact (hc.part_index (mem_erase.mpr ⟨show 13 ≠ i by omega, mem_univ 13⟩)).trans
      ((hc.order (show (12 : Fin 14) ≤ 13 by decide)).trans_eq h)
  exact (hc.part_index (mem_erase.mpr ⟨Ne.symm hi, mem_univ 12⟩)).trans_eq h

theorem base_safe (hs : Chamber s) (hc : Cap s) (hp : 7 ≤ p) (hp' : p < 8)
    (hq : 0 ≤ Q η p) (h : Q η p * s 12 ≤ P η p) (u v : Spectrum) :
    0 ≤ variation s (base η p) u v := by
  have hp₀ := (mul_nonneg hq (hc.sign 12 (by decide))).trans h
  have hd : -P η p ≤ Q η p*part s univ := by
    have h' := hc.part_index (mem_univ (12 : Fin 14))
    rw [abs_of_nonneg (hc.sign 12 (by decide))] at h'
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h').1 hq,h]
  rw [base_variation hs hc]
  refine add_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sum_nonneg fun i hi => ?_)
  · linarith only [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 14-p-1),
      mul_nonneg (sub_nonneg.mpr hp) hp₀]
  · exact outer_mixed_nonneg _ _ _ _ _ _ (strict_one hs hc (mem_erase.mp hi).1) hq
      ((mul_le_mul_of_nonneg_left (minors_le hc i) hq).trans h)

theorem base_loss (hs : Chamber s) (hc : Cap s) (hp : 7 ≤ p) (hp' : p < 8)
    (hP : 0 ≤ P η p) (hQ : P η p ≤ Q η p) (hD : part s univ ≤ 0)
    (u v : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    -34*(Q η p-P η p) ≤ variation s (base η p) u.ofLp v.ofLp := by
  let d := Q η p-P η p
  have hd : 0 ≤ d := sub_nonneg.mpr hQ
  have hb (i j) : (u.ofLp i * v.ofLp j)^2 ≤ 1 := by
    have h₁ : |u.ofLp i| ≤ 1 := (PiLp.norm_apply_le u i).trans_eq hu
    have h₂ : |v.ofLp j| ≤ 1 := (PiLp.norm_apply_le v j).trans_eq hv
    rw [sq_le_one_iff_abs_le_one, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
  have h₁ : -8*d ≤ ((p-1)*P η p+(14-p-1)*Q η p*part s univ)*(u.ofLp 0*v.ofLp 0)^2 := by
    have h₀ : -8*d ≤ (p-1)*P η p+(14-p-1)*Q η p*part s univ := by
      have he := mul_le_mul_of_nonneg_left (abs_le.mp (hc.part_le univ)).1 (hP.trans hQ)
      unfold d
      linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 14-p-1),
        mul_nonneg (sub_nonneg.mpr hp) hP,
        mul_nonneg (show 0 ≤ p-5 by linarith) (sub_nonneg.mpr hQ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left (hb 0 0) hd]
  rw [base_variation hs hc]
  have he : -34*(Q η p-P η p) = -8*d + ∑ _i ∈ (univ : Indices).erase 0, -(d)*2 := by
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [d]; ring
  rw [he]
  refine add_le_add h₁ (sum_le_sum fun i hi => ?_)
  refine le_trans ?_ (outer_mixed_near_reflection _ _ _ _ _ _ (strict_one hs hc (mem_erase.mp hi).1)
    (hc.part_le _) hP hQ ((part_remove s i).trans_le hD))
  exact mul_le_mul_of_nonpos_left (by linarith [hb 0 i,hb i 0]) (neg_nonpos.mpr hd)

end Shape
end CasseseChecks
