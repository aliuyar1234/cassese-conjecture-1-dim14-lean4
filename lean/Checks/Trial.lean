module

public import Checks.Contact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Determinant supports with an affine trial abscissa. Damping its slope
by replacing the sum of squared cofactors `E` by `1+E` avoids any pole,
even where a gap closes. Stationarity still gives the exact gradient. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Wall

open Jet

abbrev Mark := Node × ℝ

noncomputable def b (m : Mark) (i : Fin 14) := factor m.1.1 i
noncomputable def entry (m : Mark) (i : Fin 14) := b m i * m.2 - m.1.2 i
noncomputable def prod (m : Mark) := ∏ i, entry m i
noncomputable def cof (m : Mark) (i : Fin 14) := ∏ j ∈ univ.erase i, entry m j
noncomputable def E (m : Mark) := ∑ i, (cof m i * b m i)^2
noncomputable def U (m : Mark) (w : Spectrum) := ∑ i, b m i * (cof m i)^2 * w i
noncomputable def V (m : Mark) (w : Spectrum) := ∑ i, cof m i * w i
noncomputable def shift (m : Mark) (w : Spectrum) := (1+E m)⁻¹ * U m w
noncomputable def trial (m : Mark) (y : Spectrum) := m.2 + shift m (y-m.1.2)
noncomputable def piece (l : ℕ) (z : Mark × ℝ) (y : Spectrum) :=
  (z.2 * ∏ i, (b z.1 i * trial z.1 y - y i))^l

theorem E_nonneg (m : Mark) : 0 ≤ E m := sum_nonneg fun _ _ => sq_nonneg _

theorem trial_at (m : Mark) : trial m m.1.2 = m.2 := by simp [trial,shift,U]

theorem factor_diff (i : Fin 14) : ContDiff ℝ 2 (fun t => factor t i) := by
  unfold factor; split <;> fun_prop

theorem b_diff (i : Fin 14) : ContDiff ℝ 2 (fun m => b m i) :=
  (factor_diff i).comp (contDiff_fst.comp contDiff_fst)

theorem entry_diff (i : Fin 14) : ContDiff ℝ 2 (fun m => entry m i) :=
  ((b_diff i).mul contDiff_snd).sub (by fun_prop)

theorem cof_diff (i : Fin 14) : ContDiff ℝ 2 (fun m => cof m i) :=
  contDiff_prod (fun j _ => entry_diff j)

theorem prod_diff : ContDiff ℝ 2 prod := contDiff_prod (fun i _ => entry_diff i)

theorem E_diff : ContDiff ℝ 2 E := by
  unfold E; apply ContDiff.sum; intro i _; exact ((cof_diff i).mul (b_diff i)).pow _

theorem denom_diff : ContDiff ℝ 2 (fun m => (1+E m)⁻¹) :=
  (contDiff_const.add E_diff).inv (fun m => by have := E_nonneg m; positivity)

theorem U_diff : ContDiff ℝ 2 (Function.uncurry U) := by
  unfold Function.uncurry U
  apply ContDiff.sum
  intro i _
  exact (((b_diff i).mul ((cof_diff i).pow 2)).comp contDiff_fst).mul (by fun_prop)

theorem trial_diff : ContDiff ℝ 2 (Function.uncurry trial) := by
  have hu := U_diff.comp (f := fun z : Mark × Spectrum => (z.1,z.2-z.1.1.2)) (by fun_prop)
  exact (contDiff_snd.comp contDiff_fst).add ((denom_diff.comp contDiff_fst).mul hu)

theorem piece_diff (l : ℕ) : ContDiff ℝ 2 (Function.uncurry (piece l)) := by
  have ht := trial_diff.comp (f := fun z : (Mark × ℝ) × Spectrum => (z.1.1,z.2)) (by fun_prop)
  refine ContDiff.pow (ContDiff.mul (by fun_prop) (contDiff_prod fun i _ => ?_)) _
  exact (((b_diff i).comp (contDiff_fst.comp contDiff_fst)).mul ht).sub (by fun_prop)

variable {m : Mark} {σ : ℝ} {l : ℕ}

theorem expand (m : Mark) (i : Fin 14) : entry m i * cof m i = prod m :=
  mul_prod_erase _ _ (mem_univ _)

structure Stationary (m : Mark) (σ : ℝ) : Prop where
  ne : prod m ≠ 0
  sign : σ * prod m = |prod m|
  zero : ∑ i, cof m i * b m i = 0

theorem Stationary.cof_ne (h : Stationary m σ) (i : Fin 14) : cof m i ≠ 0 := by
  intro he; apply h.ne; rw [← expand m i,he,mul_zero]

theorem trial_along (m : Mark) (w : Spectrum) :
    Along m.1.2 w (trial m) m.2 (shift m w) 0 := by
  let c := fun i => b m i * (cof m i)^2
  have h (i) := (((Along.coord m.1.2 w i).sub (Along.const _ _ (m.1.2 i))).scale (c i))
  have hu := Along.sum (I := univ) (F := fun i y => c i * (y i-m.1.2 i))
    (A := fun i => c i * (m.1.2 i-m.1.2 i)) (B := fun i => c i * (w i-0))
    (C := fun i => c i * (0-0)) (fun i _ => h i)
  refine ((Along.const m.1.2 w m.2).add (hu.scale (1+E m)⁻¹)).edit (by simp) ?_ (by simp)
  simp [shift,U,c]

private theorem log_product {x w : Spectrum} {F : Fin 14 → Scalar} {d r : Spectrum}
    (h : ∀ i, Along x w (F i) (d i) (d i * r i) 0) (I : Finset (Fin 14)) :
    Along x w (fun y => ∏ i ∈ I, F i y) (∏ i ∈ I, d i)
      ((∏ i ∈ I, d i) * ∑ i ∈ I, r i)
      ((∏ i ∈ I, d i) * ((∑ i ∈ I, r i)^2 - ∑ i ∈ I, (r i)^2)) := by
  induction I using Finset.induction_on with
  | empty => simpa using Along.const x w 1
  | @insert i I hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact ((h i).mul ih).edit rfl (by ring) (by ring)

noncomputable def loss (m : Mark) (w : Spectrum) :=
  ∑ i, (cof m i * (b m i * shift m w - w i))^2

theorem Stationary.product (h : Stationary m σ) (w : Spectrum) :
    Along m.1.2 w (fun y => ∏ i, (b m i * trial m y - y i))
      (prod m) (-V m w) (((V m w)^2 - loss m w)/prod m) := by
  let r : Spectrum := fun i => cof m i * (b m i * shift m w - w i) / prod m
  have hn := h.ne
  have hf (i) : Along m.1.2 w (fun y => b m i * trial m y - y i) (entry m i)
      (entry m i * r i) 0 := by
    refine (((trial_along m w).scale (b m i)).sub (Along.coord _ _ i)).edit rfl ?_ (by ring)
    unfold r; rw [← mul_div_assoc,← mul_assoc,expand,mul_div_cancel_left₀ _ hn]
  have he : ∑ i, r i = -V m w / prod m := by
    simp only [r,← sum_div,mul_sub,← mul_assoc, sum_sub_distrib,← sum_mul,h.zero,zero_mul,zero_sub,V]
  have hq : ∑ i, (r i)^2 = loss m w / (prod m)^2 := by simp only [loss,r,div_pow,← sum_div]
  refine (log_product hf univ).edit rfl ?_ ?_
  · change prod m * _ = _; rw [he,mul_div_cancel₀ _ hn]
  · change prod m * _ = _; rw [he,hq]; field_simp

theorem Stationary.piece_along (h : Stationary m σ) (hl : 2 ≤ l) (w : Spectrum) :
    Along m.1.2 w (piece l (m,σ)) (|prod m|^l) (-(l:ℝ) * |prod m|^(l-2) * prod m * V m w)
      (l * |prod m|^(l-2) * (l * (V m w)^2 - loss m w)) := by
  have hn := h.ne
  have hσ : σ^2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [← mul_pow,h.sign,sq_abs,one_mul]
  refine (((h.product w).scale σ).pow l).edit (by rw [h.sign]) ?_ ?_
  · rw [h.sign,show l-1 = l-2+1 by omega,pow_succ,← h.sign]
    linear_combination -(l:ℝ) * (σ * prod m)^(l-2) * prod m * V m w * hσ
  · rw [h.sign,show l-1 = l-2+1 by omega,pow_succ,← h.sign]
    rw [show l-2+1 = l-1 by omega,Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
    field_simp
    linear_combination (σ * prod m)^(l-2) * (l*(V m w)^2-loss m w) * hσ

theorem Stationary.first (h : Stationary m σ) (hl : 2 ≤ l) (i : Fin 14) :
    Jet.first m.1.2 (piece l (m,σ)) i = -(l:ℝ) * |prod m|^(l-2) * prod m * cof m i := by
  have he : V m (basis i) = cof m i := by simp [V,basis,Pi.single_apply,mul_ite]
  exact (h.piece_along hl (basis i)).slope.trans (by rw [he])

theorem Stationary.div (h : Stationary m σ) (hl : 2 ≤ l) (i j : Fin 14)
    (hne : sep m.1 i j ≠ 0) : quot m.1 (piece l (m,σ)) i j =
      -(l:ℝ) * |prod m|^(l-2) * cof m i * cof m j := by
  have he : prod m * (b m i * cof m i - b m j * cof m j) =
      cof m i * cof m j * sep m.1 i j := by
    rw [mul_sub]
    conv => lhs; lhs; lhs; rw [← expand m j]
    conv => lhs; rhs; lhs; rw [← expand m i]
    unfold entry b sep; ring
  rw [quot, jump, div_eq_iff hne, h.first hl, h.first hl]
  unfold b at he
  linear_combination -(l:ℝ) * |prod m|^(l-2) * he

end CasseseChecks.Seed.Wall
