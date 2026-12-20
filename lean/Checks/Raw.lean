module

public import Checks.Scale
public import Checks.Walls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual Hessian seed, including both constants in the maximum.
Clearing negative powers of `r` defines the same function at `r = 0`
without separate continuity arguments there. The indices start at zero. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed

open LiftData

noncomputable def high (s : Spectrum) := (s 0 + s 1 + s 2 + s 3) / 4
noncomputable def low (s : Spectrum) := (s 10 + s 11 + s 12) / 3
noncomputable def mid (s : Spectrum) := (high s + low s) / 2
noncomputable def extra (s : Spectrum) := low s - s 13

noncomputable def moment (j : ℕ) (s : Spectrum) :=
  ∑ i ∈ ({4,5,6,7,8,9} : Finset (Fin 14)), (s i - mid s)^j

noncomputable def scatter (s : Spectrum) :=
  (∑ i ∈ ({0,1,2,3} : Finset (Fin 14)), (s i - high s)^2) +
    ∑ i ∈ ({10,11,12} : Finset (Fin 14)), (s i - low s)^2

noncomputable def root (r M : ℝ) := ((1/3)^12*r^24 + M) ^ ((12:ℝ)⁻¹)

noncomputable def raw (l : ℕ) (D : ℝ) (s : Spectrum) :=
  let r := spread s
  let T := extra s
  r^(13*l-2) * (r^l * (root r (moment 24 s) - 3/5*r^2 + moment 2 s/200 +
      (14*l:ℝ)/10*r*T + T^2) + T^l * (r^2 + moment 2 s/1000) + D*(r+T)^l*scatter s)

noncomputable def h (l : ℕ) (D C₀ C₁ : ℝ) (s : Spectrum) :=
  C₁*walls l s + max (raw l D s) (C₀*walls l s - offset l s)

private theorem root_scale (t r M : ℝ) (hM : 0 ≤ M) :
    root (t*r) (t^24*M) = t^2 * root r M := by
  have he : (1/3)^12*(t*r)^24 + t^24*M = (t^2)^12 * ((1/3)^12*r^24+M) := by ring
  have he' := Real.pow_rpow_inv_natCast (n := 12) (sq_nonneg t) (by decide)
  rw [Nat.cast_ofNat] at he'
  rw [root, he, Real.mul_rpow (by positivity) (by positivity), he', root]

private theorem raw_cont (l : ℕ) (D : ℝ) : Continuous (raw l D) := by
  have hr : Continuous (fun s => root (spread s) (moment 24 s)) := by
    unfold root
    apply Continuous.rpow_const (by unfold spread moment mid high low; fun_prop)
    intro s; right; norm_num
  have hm : Continuous (moment 2) := by unfold moment mid high low; fun_prop
  have hv : Continuous scatter := by unfold scatter high low; fun_prop
  have ht : Continuous extra := by unfold extra low; fun_prop
  have hs : Continuous spread := by unfold spread; fun_prop
  have h₀ := (hr.sub (continuous_const (y := (3:ℝ)/5) |>.mul (hs.pow 2))).add
    (hm.div_const 200)
  have h₁ := (h₀.add (((continuous_const (y := (14*l:ℝ)/10)).mul hs).mul ht)).add (ht.pow 2)
  exact (hs.pow (13*l-2)).mul (((hs.pow l |>.mul h₁).add
    ((ht.pow l).mul ((hs.pow 2).add (hm.div_const 1000)))).add
      (((continuous_const (y := D)).mul ((hs.add ht).pow l)).mul hv))

theorem h_cont (l : ℕ) (D C₀ C₁ : ℝ) : Continuous (h l D C₀ C₁) :=
  (continuous_const.mul (walls_cont l)).add ((raw_cont l D).max
    ((continuous_const.mul (walls_cont l)).sub (offset_cont l)))

theorem h_shift (l : ℕ) (D C₀ C₁ a : ℝ) (s : Spectrum) :
    h l D C₀ C₁ (fun i => a+s i) = h l D C₀ C₁ s := by
  let x : Spectrum := fun i => a+s i
  have ha : high x = a + high s := by unfold high x; ring
  have hb : low x = a + low s := by unfold low x; ring
  have hc : mid x = a + mid s := by rw [mid, ha, hb, mid]; ring
  have hr : spread x = spread s := by unfold spread x; ring
  have ht : extra x = extra s := by rw [extra, hb]; simp [extra, x]
  have hm (j) : moment j x = moment j s := by
    simp only [moment, hc]; simp [x]
  have hv : scatter x = scatter s := by
    simp only [scatter, ha, hb]; simp [x]
  rw [h, walls_shift, offset_shift, h]
  change C₁*walls l s + max (raw l D x) _ = _
  simp only [raw, hr, ht, hm, hv]

theorem moment_nonneg (s : Spectrum) (j : ℕ) : 0 ≤ moment (2*j) s := by
  apply sum_nonneg
  intro i _
  rw [pow_mul]
  positivity

private theorem combine_powers {l : ℕ} (hl : 0 < l) (t : ℝ) :
    t^(13*l-2) * (t^l * t^2) = t^(14*l) := by
  rw [← pow_add, ← pow_add, show 13*l-2 + (l+2) = 14*l by omega]

private theorem raw_scale {l : ℕ} (hl : 0 < l) (D t : ℝ) (s : Spectrum) :
    raw l D (t • s) = t^(14*l) * raw l D s := by
  have ha : high (t • s) = t * high s := by simp [high]; ring
  have hb : low (t • s) = t * low s := by simp [low]; ring
  have hc : mid (t • s) = t * mid s := by rw [mid, ha, hb, mid]; ring
  have hr : spread (t • s) = t * spread s := by simp [spread]; ring
  have ht : extra (t • s) = t * extra s := by rw [extra, hb]; simp [extra, mul_sub]
  have hm (j) : moment j (t • s) = t^j * moment j s := by
    simp only [moment, hc, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, mul_sum]
  have hv : scatter (t • s) = t^2 * scatter s := by
    simp only [scatter, ha, hb, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, mul_add, mul_sum]
  simp only [raw, hr, ht, hm, hv, root_scale t _ _ (moment_nonneg s 12)]
  rw [← combine_powers hl t, ← mul_add t (spread s)]
  simp only [mul_pow]
  ring

theorem h_scale {l : ℕ} (hl : 0 < l) (D C₀ C₁ t : ℝ) (ht : 0 ≤ t) (s : Spectrum) :
    h l D C₀ C₁ (t • s) = t^(14*l) * h l D C₀ C₁ s := by
  rw [h, walls_scale l t ht, raw_scale hl, offset_scale l t ht, h, mul_add (t^(14*l)),
    mul_max_of_nonneg _ _ (pow_nonneg ht _), mul_sub, mul_left_comm C₁, mul_left_comm C₀]

theorem h_axis {l : ℕ} (hl : 0 < l) (D C₀ C₁ v : ℝ) : h l D C₀ C₁ (Shape.axis v) = 0 := by
  have ha : Tied (Shape.axis v) := by norm_num [Tied, Shape.axis]
  have hr : spread (Shape.axis v) = 0 := by norm_num [spread, Shape.axis]
  have hr' : raw l D (Shape.axis v) = 0 := by
    simp only [raw, hr, zero_pow (show 13*l-2 ≠ 0 by omega), zero_mul]
  rw [h, walls_zero hl _ ha, hr', mul_zero, mul_zero, zero_sub,
    max_eq_left (neg_nonpos.mpr (offset_nonneg _ _)), add_zero]

theorem on_ties {l : ℕ} (hl : 0 < l) (D C₀ C₁ : ℝ) (s : Spectrum) (hs : Antitone s)
    (ht : Tied s) (he : s 12 = s 13) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₂ : moment 2 s = spread s ^ 2 * a) (h₂₄ : moment 24 s = spread s ^ 24 * b) :
    h l D C₀ C₁ s = spread s ^ (14*l) * (root 1 b - 3/5 + a/200) := by
  have hex : extra s = 0 := by
    unfold extra low
    linarith only [ht.2.2.2.1, ht.2.2.2.2, he]
  have hv : scatter s = 0 := by
    have h₁ : high s = s 3 := by unfold high; linarith only [ht.1, ht.2.1, ht.2.2.1]
    have h₂ : low s = s 12 := by unfold low; linarith only [ht.2.2.2.1, ht.2.2.2.2]
    norm_num [scatter, h₁, h₂, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]
  have root' := root_scale (spread s) 1 b hb
  rw [mul_one] at root'
  have hraw : raw l D s = spread s ^ (14*l) * (root 1 b - 3/5 + a/200) := by
    simp only [raw, hv, hex, h₂, h₂₄, root', zero_pow hl.ne', mul_zero, zero_mul, add_zero]
    rw [← combine_powers hl]
    ring
  rw [h, walls_zero hl _ ht, mul_zero, mul_zero, zero_add, zero_sub, hraw]
  apply max_eq_left
  have hbase : -1 ≤ root 1 b - 3/5 + a/200 := by
    have hv : 0 ≤ root 1 b := by unfold root; positivity
    linarith
  have hp : 0 ≤ spread s ^ (14*l) := by rw [pow_mul]; positivity
  linarith only [offset_bound l s hs, mul_le_mul_of_nonneg_left hbase hp]

end CasseseChecks.Seed
