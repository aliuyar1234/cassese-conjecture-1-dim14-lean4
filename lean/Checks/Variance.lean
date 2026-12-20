module

public import Checks.Collisions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two block variances. On ties their first variations vanish, but
their within-block divided differences still contribute a factor two. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Core

open Jet LiftData

variable {p : Node} {x w : Spectrum} {l : ℕ} {i j : Fin 14}

theorem block_along (I : Finset (Fin 14)) {c : Scalar} (h : Along x w c (c x) (c w) 0)
    (he : ∑ i ∈ I, (x i - c x) = 0) :
    Along x w (fun y => ∑ i ∈ I, (y i-c y)^2) (∑ i ∈ I, (x i-c x)^2)
      (2*∑ i ∈ I, (x i-c x)*w i) (2*∑ i ∈ I, (w i-c w)^2) := by
  have hh := Along.sum (I := I) (F := fun i y => (y i-c y)^2)
    (A := fun i => (x i-c x)^2) (B := fun i => 2*(x i-c x)*(w i-c w))
    (C := fun i => 2*(x i-c x)*(0-0)+2*(w i-c w)^2) (fun i _ => ((Along.coord x w i).sub h).sq)
  refine hh.edit rfl ?_ ?_
  · simp only [mul_sub ((2:ℝ)*_),sum_sub_distrib,← sum_mul,← mul_sum,he,mul_zero,
      zero_mul,sub_zero]
    simp only [mul_sum,mul_assoc]
  · simp [mul_sum]

noncomputable def dev (x w : Spectrum) :=
  (∑ i ∈ topBlock, (x i-high x)*w i) + ∑ i ∈ botBlock, (x i-low x)*w i

theorem scatter_along (x w : Spectrum) :
    Along x w scatter (scatter x) (2*dev x w) (2*scatter w) := by
  have hu : ∑ i ∈ topBlock, (x i-high x) = 0 := by
    rw [sum_sub_distrib,top_sum,sum_const,nsmul_eq_mul,show topBlock.card = 4 by decide]; norm_num
  have hb : ∑ i ∈ botBlock, (x i-low x) = 0 := by
    rw [sum_sub_distrib,bot_sum,sum_const,nsmul_eq_mul,show botBlock.card = 3 by decide]; norm_num
  exact ((block_along _ (high_along x w) hu).add (block_along _ (low_along x w) hb)).edit
    rfl (by rw [dev,mul_add]) (by rw [scatter,mul_add])

theorem prefactor_along (hp : Box p) (l : ℕ) (w : Spectrum) : ∃ a,
    Along p.2 w (prefactor l p.1) 1
      (↑(13*l-2:ℕ)*spread w + l*(p.1*spread w + T p.1 w)) a := by
  have hr := spread_along hp w
  refine ⟨_,((hr.pow (13*l-2)).mul (((hr.scale p.1).add (T_along hp w)).pow l)).edit ?_ ?_ rfl⟩
  · simp [t]
  · simp [t,add_comm]

theorem penalty_slots (hp : Box p) (l : ℕ) (i : Fin 14) :
    first p.2 (penalty l p) i =
      2*((if i ∈ topBlock then p.2 i-high p.2 else 0) + (if i ∈ botBlock then p.2 i-low p.2 else 0)) +
      scatter p.2 * (↑(13*l-2:ℕ)*spread (basis i) + l*(p.1*spread (basis i) + T p.1 (basis i))) := by
  obtain ⟨_,h⟩ := prefactor_along hp l (basis i)
  refine (h.mul (scatter_along p.2 (basis i))).slope.trans ?_
  simp [dev,basis,Pi.single_apply,mul_ite]

theorem penalty_middle (hp : Box p) (l : ℕ) (hi : i ∈ B) :
    first p.2 (penalty l p) i = 0 := by
  obtain ⟨hu,hb,hn⟩ := B_info hi
  have h₁ : high (basis i) = 0 := by simpa [hu] using high_basis i
  have h₂ : low (basis i) = 0 := by simpa [hb] using low_basis i
  have h₃ : spread (basis i) = 0 := by change (high _ - low _)/2 = _; rw [h₁,h₂]; norm_num
  simp only [penalty_slots hp,hu,hb,ite_false,T,h₃,h₂]
  simp [basis,Ne.symm hn]

theorem penalty_last (hp : Box p) (l : ℕ) : first p.2 (penalty l p) 13 = -(scatter p.2 * l) := by
  norm_num [penalty_slots hp,topBlock,botBlock,T,spread,low,basis]

theorem penalty_inside (hp : Box p) (l : ℕ) (h : Together i j) :
    jump p (penalty l p) i j = 2 * sep p i j := by
  have hs : (i ∈ topBlock ↔ j ∈ topBlock) ∧ (i ∈ botBlock ↔ j ∈ botBlock) ∧ i ≠ 13 ∧ j ≠ 13 := by
    revert i j; decide
  obtain ⟨hu,hb,hi,hj⟩ := hs
  have h₁ : high (basis i) = high (basis j) := by
    apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0); simp only [high_basis,hu]
  have h₂ : low (basis i) = low (basis j) := by
    apply mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0); simp only [low_basis,hb]
  have h₃ : spread (basis i) = spread (basis j) := by
    change (high _ - low _)/2 = (high _ - low _)/2; rw [h₁,h₂]
  simp only [jump,penalty_slots hp,sep,factor,hi,hj,ite_false,T,h₂,h₃,hu,hb,
    show basis i 13 = 0 by simp [basis,Ne.symm hi], show basis j 13 = 0 by simp [basis,Ne.symm hj]]
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · simp only [ite_eq_left h,ite_eq_right (top_info h).1]; ring
  · simp only [ite_eq_right (bot_info h).1,ite_eq_left h]; ring

theorem penalty_tied (hp : Box p) (hx : Tied p.2) (l : ℕ) (w : Spectrum) :
    Along p.2 w (penalty l p) 0 0 (2*scatter w) := by
  have hs : scatter p.2 = 0 := by
    exact add_eq_zero_iff_of_nonneg (by positivity) (by positivity) |>.mpr
      ⟨sum_eq_zero fun i hi => by rw [tied_top hx hi]; norm_num,
       sum_eq_zero fun i hi => by rw [tied_bot hx hi]; norm_num⟩
  have hd : dev p.2 w = 0 := by
    rw [dev,sum_eq_zero (fun i hi => by rw [tied_top hx hi]; ring),
      sum_eq_zero (fun i hi => by rw [tied_bot hx hi]; ring)]; ring
  obtain ⟨_,h⟩ := prefactor_along hp l w
  exact (h.mul (scatter_along p.2 w)).edit (by simp [hs]) (by simp [hs,hd]) (by simp [hs,hd])

theorem branch_jump (p : Node) (l : ℕ) (D : ℝ) (i j : Fin 14) :
    jump p (branch l D p) i j = jump p (base l p) i j + D * jump p (penalty l p) i j := by
  have hb := (family_smooth (base_diff l) p).contDiffAt (x := p.2)
  have hv := (family_smooth (penalty_diff l) p).contDiffAt (x := p.2)
  unfold branch; rw [jump_add hb (contDiffAt_const.mul hv),jump_mul hv]

theorem branch_tied (hp : Box p) (hx : Tied p.2) (l : ℕ) (D : ℝ) (i j : Fin 14) :
    jump p (branch l D p) i j = jump p (base l p) i j := by
  have hz (i) : first p.2 (penalty l p) i = 0 := (penalty_tied hp hx l (basis i)).slope
  rw [branch_jump]; simp [jump,hz]

theorem branch_bil (hp : Box p) (hx : Tied p.2) (l : ℕ) (D : ℝ) (w : Spectrum) :
    bil p.2 (branch l D p) w w = bil p.2 (base l p) w w + D * (2*scatter w) := by
  have hb := (family_smooth (base_diff l) p).contDiffAt (x := p.2)
  have hv := (family_smooth (penalty_diff l) p).contDiffAt (x := p.2)
  unfold branch; rw [bil_add hb (contDiffAt_const.mul hv),bil_scale hv,(penalty_tied hp hx l w).curve]

end CasseseChecks.Seed.Core
