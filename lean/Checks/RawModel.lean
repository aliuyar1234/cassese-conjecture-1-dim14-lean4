module

public import Checks.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial supports in the frozen chart. The coefficients, as well as
the first and second variations in `y`, extend across the face `ω=0`. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks.Seed.Core

open LiftData

noncomputable def T (ω : ℝ) (y : Spectrum) := ω * low y - y 13
noncomputable def t (p : Node) := 1 - p.1
noncomputable def A (l : ℕ) (p : Node) (y : Spectrum) :=
  p.1^l * F p.2 y + (14*l:ℝ)/10*p.1^(l-1) * (spread y * T p.1 y) + p.1^(l-2) * T p.1 y ^ 2
noncomputable def base (l : ℕ) (p : Node) (y : Spectrum) :=
  spread y ^ (13*l-2) * (spread y ^ l * A l p y + T p.1 y ^ l * C y)
noncomputable def prefactor (l : ℕ) (ω : ℝ) (y : Spectrum) :=
  spread y ^ (13*l-2) * (ω * spread y + T ω y)^l
noncomputable def penalty (l : ℕ) (p : Node) (y : Spectrum) := prefactor l p.1 y * scatter y
noncomputable def branch (l : ℕ) (D : ℝ) (p : Node) (y : Spectrum) :=
  base l p y + D * penalty l p y

variable {s : Spectrum} {p : Node} {l : ℕ}

theorem T_at (hp : Box p) : T p.1 p.2 = t p := by rw [T,hp.bot,hp.last,t]; ring
theorem t_nonneg (hp : Box p) : 0 ≤ t p := sub_nonneg.mpr hp.right

theorem prefactor_at (hp : Box p) (l : ℕ) : prefactor l p.1 p.2 = 1 := by
  simp [prefactor,hp.spread,T_at hp,t]

theorem F_diff : ContDiff ℝ 2 (Function.uncurry F) := by
  have hr : ContDiff ℝ 2 (fun z : Spectrum × Spectrum => (R z.1 ^ 11)⁻¹) :=
    ((R_diff.comp contDiff_fst).pow _).inv (fun _ => (pow_pos (R_pos _) _).ne')
  unfold Function.uncurry F Q α₀ α
  simp only [div_eq_mul_inv]
  unfold spread mid high low; fun_prop

theorem base_diff (l : ℕ) : ContDiff ℝ 2 (Function.uncurry (base l)) := by
  have hf : ContDiff ℝ 2 (fun z : Node × Spectrum => F z.1.2 z.2) :=
    F_diff.comp (f := fun z : Node × Spectrum => (z.1.2,z.2)) (by fun_prop)
  unfold Function.uncurry base A T C Q spread mid high low
  fun_prop

theorem penalty_diff (l : ℕ) : ContDiff ℝ 2 (Function.uncurry (penalty l)) := by
  unfold Function.uncurry penalty prefactor T spread scatter high low; fun_prop

theorem branch_diff (l : ℕ) (D : ℝ) : ContDiff ℝ 2 (Function.uncurry (branch l D)) :=
  (base_diff l).add (contDiff_const.mul (penalty_diff l))

theorem spread_pull (s y : Spectrum) : spread (pull s y) = spread y / spread s := by
  norm_num [spread,pull,factor]; ring

theorem T_pull (hs : Site s) (y : Spectrum) : T (ratio s) (pull s y) = extra y / height s := by
  have hr := hs.pos
  have hh := hs.ht
  norm_num [T,extra,low,pull,factor,ratio]; field_simp; ring

theorem scatter_pull (s y : Spectrum) : scatter (pull s y) = scatter y / spread s^2 := by
  have hh : high (pull s y) = (high y-mid s)/spread s := by norm_num [high,pull,factor]; ring
  have hl : low (pull s y) = (low y-mid s)/spread s := by norm_num [low,pull,factor]; ring
  rw [scatter,hh,hl,scatter,add_div,sum_div,sum_div]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hn : i ≠ 13 := by revert i; decide
    rw [pull,factor,ite_eq_right hn,one_mul,← sub_div,sub_sub_sub_cancel_right,div_pow]
  · refine sum_congr rfl fun i hi => ?_
    have hn : i ≠ 13 := by revert i; decide
    rw [pull,factor,ite_eq_right hn,one_mul,← sub_div,sub_sub_sub_cancel_right,div_pow]

theorem moment_pull (s y : Spectrum) (k : ℕ) :
    moment k (pull s y) = moment k y / spread s^k := by
  have hh : mid (pull s y) = (mid y-mid s)/spread s := by
    norm_num [mid,high,low,pull,factor]; ring
  rw [moment,hh,moment,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hn : i ≠ 13 := by revert i; decide
  rw [pull,factor,ite_eq_right hn,one_mul,← sub_div,sub_sub_sub_cancel_right,div_pow]

theorem root_pull (hs : Site s) (y : Spectrum) :
    spread s^2 * root (spread (pull s y)) (moment 24 (pull s y)) = root (spread y) (moment 24 y) := by
  have hr := hs.pos
  have hm : 0 ≤ moment 24 (pull s y) := moment_nonneg _ 12
  have he := Real.pow_rpow_inv_natCast (n := 12) (sq_nonneg (spread s)) (by decide)
  rw [Nat.cast_ofNat] at he
  rw [root,← he,← Real.mul_rpow (by positivity) (by positivity),root]
  congr 1
  rw [spread_pull,moment_pull,div_pow]; field_simp

private theorem scaling (hl : 2 ≤ l) {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (x e a f c v D : ℝ) :
    (r^13*h)^l * ((x/r)^(13*l-2) * ((x/r)^l * ((r/h)^l * f +
       a*(r/h)^(l-1)*(x/r*(e/h)) + (r/h)^(l-2)*(e/h)^2) + (e/h)^l*c) +
      D * ((x/r)^(13*l-2) * (r/h*(x/r)+e/h)^l * v)) =
    x^(13*l-2) * (x^l * (r^2*f + a*x*e + e^2) + e^l*(r^2*c) + D*(x+e)^l*(r^2*v)) := by
  have hw : r/h*(x/r)+e/h = (x+e)/h := by field_simp
  have h₁ : (r^13*h)^l * (x/r)^(13*l-2) = x^(13*l-2)*r^2*h^l := by
    rw [mul_pow,← pow_mul,div_pow]
    have he : r^(13*l) = r^(13*l-2)*r^2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [he]; field_simp
  have h₂ : (r/h)^(l-1) = (r/h)^l/(r/h) := by
    rw [eq_div_iff (by positivity),← pow_succ,Nat.sub_add_cancel (by omega)]
  have h₃ : (r/h)^(l-2) = (r/h)^l/(r/h)^2 := by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hw,h₂,h₃,mul_add (_ ^ l) (_ * _) (D * _),← mul_assoc,h₁,
    mul_left_comm (_ ^ l) D,← mul_assoc ((r^13*h)^l) _ v,← mul_assoc ((r^13*h)^l),h₁]
  simp only [div_pow]
  field_simp

theorem branch_pull (hs : Site s) (hl : 2 ≤ l) (D : ℝ) (y : Spectrum) :
    unitSize l s * branch l D (node s) (pull s y) =
      spread y^(13*l-2) * (spread y^l * (spread s^2 * F (node s).2 (pull s y) +
        (14*l:ℝ)/10*spread y*extra y + extra y^2) + extra y^l *
          (spread y^2 + moment 2 y/1000) + D*(spread y+extra y)^l*scatter y) := by
  have hr := hs.pos
  have hc : spread s^2 * C (pull s y) = spread y^2 + moment 2 y/1000 := by
    rw [C_eq,spread_pull,moment_pull,div_pow]; field_simp
  have hv : spread s^2 * scatter (pull s y) = scatter y := by
    rw [scatter_pull,mul_div_cancel₀ _ (by positivity)]
  simp only [branch,base,A,penalty,prefactor,node,spread_pull,T_pull hs]
  rw [unitSize,ratio,scaling hl hr hs.ht,hc,hv]

theorem contact (hs : Site s) (hl : 2 ≤ l) (D : ℝ) : Contact l s (branch l D (node s)) (raw l D) := by
  have he : F (node s).2 (node s).2 = root (spread (node s).2) (moment 24 (node s).2) -
      3/5*spread (node s).2^2 + moment 2 (node s).2/200 := by
    rw [F_at hs.box,hs.box.spread,moment,moment,hs.box.mid]; simp [R]
  have hh (y) : spread s^2 * (root (spread (pull s y)) (moment 24 (pull s y)) -
      3/5*spread (pull s y)^2 + moment 2 (pull s y)/200) =
      root (spread y) (moment 24 y) - 3/5*spread y^2 + moment 2 y/200 := by
    have hr := hs.pos
    rw [mul_add,mul_sub,root_pull hs,spread_pull,moment_pull,div_pow]; field_simp
  refine ⟨?_,?_⟩
  · change unitSize l s * branch l D (node s) (pull s s) = _
    rw [branch_pull hs hl,show F (node s).2 (pull s s) = _ from he]
    simp only [node,hh s]; rfl
  have hc : Continuous (fun y => spread (pull s y)) := by unfold spread pull; fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 0 < spread (pull s s) by
    change 0 < spread (node s).2; rw [hs.box.spread]; norm_num))] with y hy
  have hr : 0 < spread y := by
    change 0 < spread (pull s y) at hy
    rw [spread_pull] at hy
    exact (div_pos_iff_of_pos_right hs.pos).mp hy
  rw [branch_pull hs hl,raw]
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (pow_pos hr l).le) _) _
  apply add_le_add_left _
  apply add_le_add_left _
  rw [← hh,F_eq]
  exact mul_le_mul_of_nonneg_left (by linarith only [root_support (node s).2 _ hy]) (sq_nonneg _)

end CasseseChecks.Seed.Core
