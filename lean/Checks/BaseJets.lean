module

public import Checks.RawModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Labelled jets of the unpenalized polynomial support. The group means
are varied when computing the first derivatives, even at a tied spectrum. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Core

open LiftData Jet

variable {p : Node} {l : ℕ}

theorem high_along (x w : Spectrum) : Along x w high (high x) (high w) 0 := by
  have h := (((Along.coord x w 0).add (Along.coord x w 1)).add (Along.coord x w 2)).add
    (Along.coord x w 3)
  have he : high = fun y => (4:ℝ)⁻¹ * (y 0 + y 1 + y 2 + y 3) := by ext; unfold high; ring
  rw [he]; exact (h.scale _).edit rfl rfl (by ring)

theorem low_along (x w : Spectrum) : Along x w low (low x) (low w) 0 := by
  have h := ((Along.coord x w 10).add (Along.coord x w 11)).add (Along.coord x w 12)
  have he : low = fun y => (3:ℝ)⁻¹ * (y 10 + y 11 + y 12) := by ext; unfold low; ring
  rw [he]; exact (h.scale _).edit rfl rfl (by ring)

theorem mid_along (x w : Spectrum) : Along x w mid (mid x) (mid w) 0 := by
  have he : mid = fun y => (2:ℝ)⁻¹ * (high y + low y) := by ext; unfold mid; ring
  rw [he]; exact (((high_along x w).add (low_along x w)).scale _).edit rfl rfl (by ring)

theorem spread_along (hp : Box p) (w : Spectrum) : Along p.2 w spread 1 (spread w) 0 := by
  have he : spread = fun y => (2:ℝ)⁻¹ * (high y - low y) := by ext; unfold spread high low; ring
  rw [he]
  exact (((high_along _ _).sub (low_along _ _)).scale _).edit (by rw [hp.top,hp.bot]; norm_num)
    rfl (by ring)

theorem T_along (hp : Box p) (w : Spectrum) : Along p.2 w (T p.1) (t p) (T p.1 w) 0 :=
  (((low_along _ _).scale p.1).sub (Along.coord _ _ 13)).edit (T_at hp) rfl (by ring)

noncomputable def L (x w : Spectrum) (i : Fin 14) := w i - mid w - x i * spread w

theorem quad_along (hp : Box p) (c : ℝ) (a w : Spectrum) :
    Along p.2 w (Q c a) (Q c a p.2)
      (2 * Q c a p.2 * spread w + ∑ i ∈ B, 2*a i*p.2 i * L p.2 w i) (2 * Q c a w) := by
  have h (i) := (((Along.coord p.2 w i).sub (mid_along p.2 w)).sq.scale (a i))
  have hh := Along.sum (I := B) (F := fun i y => a i * (y i-mid y)^2)
    (A := fun i => a i * (p.2 i-mid p.2)^2) (B := fun i => a i*(2*(p.2 i-mid p.2)*(w i-mid w)))
    (C := fun i => a i*(2*(p.2 i-mid p.2)*(0-0)+2*(w i-mid w)^2)) (fun i _ => h i)
  refine (((spread_along hp w).sq.scale c).add hh).edit ?_ ?_ ?_
  · rw [Q,hp.spread]
  · simp only [Q,hp.spread,hp.mid,sub_zero,L,mul_add,mul_sum,add_mul,sum_mul]
    rw [add_assoc (_ * _ * spread w),← sum_add_distrib]
    congr 1
    · ring
    · exact sum_congr rfl fun _ _ => by ring
  · rw [Q,mul_add 2,mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun _ _ => by ring

noncomputable def a (x : Spectrum) (i : Fin 14) := α x i + 1/200
noncomputable def slopeF (x w : Spectrum) := ∑ i ∈ B, 2*a x i*x i * L x w i
noncomputable def slopeC (x w : Spectrum) := ∑ i ∈ B, 2*(1/1000:ℝ)*x i * L x w i

theorem F_along (hp : Box p) (w : Spectrum) : Along p.2 w (F p.2) (F p.2 p.2)
    (2*F p.2 p.2*spread w + slopeF p.2 w) (2*F p.2 w) :=
  quad_along hp _ _ _

theorem C_along (hp : Box p) (w : Spectrum) : Along p.2 w C (C p.2)
    (2*C p.2*spread w + slopeC p.2 w) (2*C w) := quad_along hp _ _ _

noncomputable def m (l : ℕ) (p : Node) (i : Fin 14) :=
  p.1^l * (2*a p.2 i*p.2 i) + t p ^ l * (2*(1/1000:ℝ)*p.2 i)
noncomputable def H (l : ℕ) (p : Node) :=
  (14*l:ℝ)/10 * p.1^(l-1) + 2*p.1^(l-2)*t p + l*t p^(l-1)*C p.2
noncomputable def value (l : ℕ) (p : Node) :=
  p.1^l*F p.2 p.2 + (14*l:ℝ)/10*p.1^(l-1)*t p + p.1^(l-2)*t p^2 + t p^l*C p.2

theorem base_at (hp : Box p) (l : ℕ) : base l p p.2 = value l p := by
  simp only [base,A,hp.spread,T_at hp,one_pow,one_mul,value]

theorem base_first (hp : Box p) (hl : 2 ≤ l) (w : Spectrum) :
    lin p.2 (base l p) w = 14*l * value l p * spread w + H l p * (T p.1 w - t p*spread w) +
      ∑ i ∈ B, m l p i * L p.2 w i := by
  have hr := spread_along hp w
  have ht := T_along hp w
  have ha := (((F_along hp w).scale (p.1^l)).add
    ((hr.mul ht).scale ((14*l:ℝ)/10*p.1^(l-1)))).add (ht.sq.scale (p.1^(l-2)))
  have hh := ((hr.pow (13*l-2)).mul (((hr.pow l).mul ha).add ((ht.pow l).mul (C_along hp w)))).slope
  refine hh.trans ?_
  have he : ∑ i ∈ B, m l p i * L p.2 w i = p.1^l*slopeF p.2 w + t p^l*slopeC p.2 w := by
    rw [slopeF,slopeC,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold m; ring
  rw [he,Nat.cast_sub (by omega : 2 ≤ 13*l)]
  push_cast
  simp only [value,H,one_pow]
  have hq : t p * t p ^ (l-1) = t p ^ l := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  linear_combination (l:ℝ) * C p.2 * spread w * hq

theorem base_free (hp : Box p) (hl : 2 ≤ l) {w : Spectrum} (hu : high w = 0) (hb : low w = 0) :
    bil p.2 (base l p) w w =
      p.1^l * (2*F p.2 w) + 2*p.1^(l-2)*(w 13)^2 + t p^l*(2*C w) +
      l*((l:ℝ)-1)*t p^(l-2)*C p.2*(w 13)^2 - 2*l*t p^(l-1)*slopeC p.2 w*w 13 := by
  have hr : Along p.2 w spread 1 0 0 := (spread_along hp w).edit rfl
    (by change (high w-low w)/2 = _; rw [hu,hb]; ring) rfl
  have ht : Along p.2 w (T p.1) (t p) (-(w 13)) 0 := (T_along hp w).edit rfl
    (by rw [T,hb]; ring) rfl
  have ha := (((F_along hp w).scale (p.1^l)).add
    ((hr.mul ht).scale ((14*l:ℝ)/10*p.1^(l-1)))).add (ht.sq.scale (p.1^(l-2)))
  refine ((hr.pow (13*l-2)).mul (((hr.pow l).mul ha).add ((ht.pow l).mul (C_along hp w)))).curve.trans ?_
  simp only [one_pow,one_mul,zero_mul,mul_zero,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0),
    show spread w = 0 by change (high w-low w)/2 = _; rw [hu,hb]; ring]
  rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]; ring

end CasseseChecks.Seed.Core
