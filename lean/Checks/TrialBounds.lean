module

public import Checks.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two squares for each open gap. At `ω = 0` the second square no longer
sees the last coordinate; the first one detects that remaining direction. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Wall

variable {m : Mark} {σ : ℝ} {l : ℕ}

noncomputable def energy (l : ℕ) (m : Mark) (w : Spectrum) :=
  l * |prod m|^(l-2) * (((l:ℝ)-1)*(V m w)^2 + (1+E m)⁻¹*(U m w)^2)

theorem energy_cont (l : ℕ) : Continuous (Function.uncurry (energy l)) := by
  have hv : Continuous (Function.uncurry V) := by
    unfold Function.uncurry V
    exact continuous_finsetSum _ fun i _ => ((cof_diff i).continuous.comp continuous_fst).mul
      (by fun_prop)
  exact (continuous_const.mul ((prod_diff.continuous.comp continuous_fst).abs.pow _)).mul
    ((continuous_const.mul (hv.pow _)).add ((denom_diff.continuous.comp continuous_fst).mul
      (U_diff.continuous.pow _)))

private theorem off_diagonal (m : Mark) (w : Spectrum) :
    form (fun i j => if i = j then 0 else cof m i * cof m j) w =
      (V m w)^2 - ∑ i, (cof m i * w i)^2 := by
  rw [eq_sub_iff_add_eq,V,sq,Fintype.sum_mul_sum,form,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : (cof m i * w i)^2 = ∑ j : Fin 14, if i = j then (cof m i * w i)^2 else 0 := by simp
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i = j <;> simp [hi,sq]; ring

theorem loss_bound (m : Mark) (w : Spectrum) :
    loss m w + (1+E m)⁻¹ * (U m w)^2 ≤ ∑ i, (cof m i * w i)^2 := by
  have he : loss m w = E m * (shift m w)^2 - 2*U m w * shift m w + ∑ i, (cof m i * w i)^2 := by
    simp only [loss,E,U,sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hh : (1+E m)*shift m w = U m w :=
    mul_inv_cancel_left₀ (by have := E_nonneg m; positivity) _
  have ha : (1+E m)⁻¹ * (U m w)^2 = shift m w * U m w := by unfold shift; ring
  rw [he,ha]
  linarith only [congrArg (· * shift m w) hh,sq_nonneg (shift m w)]

theorem Stationary.bound (h : Stationary m σ) (hl : 2 ≤ l)
    (hs : ∀ i j, i ≠ j → sep m.1 i j ≠ 0) (w : Spectrum) :
    energy l m w ≤ testForm m.1 (piece l (m,σ)) w := by
  have hq : quot m.1 (piece l (m,σ)) = fun i j => -(l:ℝ) * |prod m|^(l-2) *
      (if i = j then 0 else cof m i * cof m j) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [quot_diag]
    rw [h.div hl i j (hs i j hij), ite_eq_right hij]; ring
  rw [testForm,(h.piece_along hl w).curve,hq,form_scale,off_diagonal,energy]
  linarith only [mul_le_mul_of_nonneg_left (loss_bound m w)
    (show 0 ≤ (l:ℝ)*|prod m|^(l-2) by positivity)]

theorem energy_nonneg (hl : 2 ≤ l) (m : Mark) (w : Spectrum) : 0 ≤ energy l m w := by
  have h : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  have := E_nonneg m
  have := sub_nonneg.mpr h
  unfold energy; positivity

theorem energy_pos (hl : 2 ≤ l) (hm : Box m.1) (hn : prod m ≠ 0)
    {w : Spectrum} (hw : Simplex w) : 0 < energy l m w := by
  have hl' : 1 < (l:ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (l:ℝ) := by linarith
  have hh : 0 < 1+E m := by linarith only [E_nonneg m]
  have hc (i) : cof m i ≠ 0 := fun he => hn (by rw [← expand m i,he,mul_zero])
  refine mul_pos (mul_pos hl₀ (pow_pos (abs_pos.mpr hn) _)) ?_
  by_cases h : U m w = 0
  · have he (i) : 0 ≤ b m i := by unfold b factor; split; exact hm.left; exact zero_le_one
    have hw₀ (i) (hi : i ≠ 13) : w i = 0 := by
      have hi' := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => b m j * cof m j ^ 2 * w j)
        (fun j _ => mul_nonneg (mul_nonneg (he j) (sq_nonneg _)) (hw.1 j))).mp h i (mem_univ _)
      exact (mul_eq_zero.mp hi').resolve_left (by simp [b,factor,hi,hc])
    have hw' : w 13 = 1 := (sum_eq_single_of_mem (13:Fin 14) (mem_univ _) (f := w)
      (fun i _ hi => hw₀ i hi)).symm.trans hw.2
    have hv : V m w = cof m 13 := by
      rw [V, sum_eq_single_of_mem 13 (mem_univ _) (fun i _ hi => by rw [hw₀ i hi,mul_zero]),
        hw',mul_one]
    rw [hv,h]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hl')
      (sq_pos_of_ne_zero (hc 13))) (by positivity)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl'.le) (sq_nonneg _))
      (mul_pos (inv_pos.mpr hh) (sq_pos_of_ne_zero h))

def marks : Set Mark := {p | Box p} ×ˢ Set.Icc (-8) 8

theorem compact_marks : IsCompact marks := compact_box.prod isCompact_Icc

theorem energy_floor (hl : 2 ≤ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0:ℝ), ∀ m ∈ marks, ∀ w, Simplex w → (|prod m|^l - ε)/K ≤ energy l m w := by
  have hc : Continuous (fun z : Mark × Spectrum => ε - |prod z.1|^l) :=
    continuous_const.sub ((prod_diff.continuous.comp continuous_fst).abs.pow _)
  obtain ⟨K,hK,_,hpos,h⟩ := dominate (compact_marks.prod compact_simplex) (energy_cont l) hc
    (fun z _ => energy_nonneg hl z.1 z.2) (by
      rintro ⟨m,w⟩ ⟨hm,hw⟩ he
      have hz : prod m = 0 := by
        by_contra hn; exact (energy_pos hl hm.1 hn hw).ne' he
      simp [hz,zero_pow (show l ≠ 0 by omega),hε])
  refine ⟨K,hK,fun m hm w hw => (div_le_iff₀ hK).mpr ?_⟩
  have he := h (m,w) ⟨hm,hw⟩
  simp only [Function.uncurry] at he
  linarith only [he,hpos]

theorem piece_bounds (hl : 2 ≤ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ m ∈ marks, ∀ σ ∈ Set.Icc (-1:ℝ) 1, Stationary m σ →
      (∀ i j, i ≠ j → sep m.1 i j ≠ 0) →
      Test m.1 C (max 0 ((|prod m|^l-ε)/K)) (piece l (m,σ)) := by
  obtain ⟨K,hK,h⟩ := energy_floor hl hε
  obtain ⟨A,hA,ha⟩ := family_limits (compact_marks.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1)))
    (P := fun z => z.1.1) (by fun_prop) (piece_diff l)
  obtain ⟨B,hB,hb⟩ := uniform_bound compact_marks (f := fun ij : Fin 14 × Fin 14 => fun m =>
      -(l:ℝ) * |prod m|^(l-2) * cof m ij.1 * cof m ij.2) (fun ij =>
    ((continuous_const.mul (prod_diff.continuous.abs.pow _)).mul (cof_diff ij.1).continuous).mul
      (cof_diff ij.2).continuous)
  refine ⟨max A B,hA.trans_le (le_max_left ..),K,hK,fun m hm σ hσ hz hs =>
    ⟨(ha (m,σ) ⟨hm,hσ⟩).raise (le_max_left ..),fun i j => ?_,fun w hw =>
      (max_le (energy_nonneg hl m w) (h m hm w hw)).trans (hz.bound hl hs w)⟩⟩
  by_cases hij : i = j
  · subst j; rw [quot_diag]; exact neg_nonpos.mpr (hB.le.trans (le_max_right ..))
  rw [hz.div hl i j (hs i j hij)]
  exact (neg_le_neg (le_max_right ..)).trans (abs_le.mp (hb m hm (i,j))).1

end CasseseChecks.Seed.Wall
