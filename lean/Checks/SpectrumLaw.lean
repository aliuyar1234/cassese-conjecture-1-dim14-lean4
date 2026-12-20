module

public import Checks.Polar
public import Checks.SpectralSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The entire Hessian spectrum with multiplicities, by Parseval and
interpolation. No assumption about simple eigenvalues is made. -/

@[expose] public section

open Finset
open scoped Gradient RealInnerProductSpace

namespace CasseseChecks.Cartan

def SpectralLaw (s : Spectrum) (hi lo mid X Y : ℝ) : Prop := ∀ f : ℝ → ℝ,
  (∑ i, f (s i)) = 4*f hi + 4*f lo + 4*f mid + f X + f Y

set_option maxHeartbeats 800000 in
theorem Plane.law {x u : Space} {C S : ℝ} (p : Plane x u C S) (l : ℕ)
    (g v r D : ℝ) (hg : (l:ℝ)⁻¹ = g) (hv : C = 4*v^3 - 3*v) (hr : r^2 = 27*(1-v^2))
    (hD : D^2 = ((-g*(2-g)*C - -9*C)/2)^2 + 9*(1-g)^2*(1-C^2)) :
    let H := fderiv ℝ (∇ (potential l)) x
    let q := (2-g)*C
    let c := 3*v-3*C
    let t := (-g*(2-g)*C + -9*C)/2
    SpectralLaw (ordinary H) (q+c+r) (q+c-r) (q-6*v-3*C) (q+t+D) (q+t-D) := by
  let H := fderiv ℝ (∇ (potential l)) x
  let e := (sym_symm H).eigenvectorBasis dim
  let q := (2-g)*C
  let A := -g*(2-g)*C
  let B := -9*C
  let K := 3*(1-g)*S
  let a : Spectrum := fun i => ⟪x,e i⟫
  let b : Spectrum := fun i => ⟪u,e i⟫
  let z : Spectrum := fun i => ordinary H i - q
  let d : Spectrum := fun i => (z i+3*C)/6
  let w : Spectrum := fun i => a i^2+b i^2
  let m := 1-⟪u,u⟫
  have hS (hm : m ≠ 0) : S = 0 :=
    (p.edge fun he => hm (sub_eq_zero.mpr he.symm)).1
  have he (i : Fin 14) : H (e i) = (z i+q) • e i := by
    have hs : H.toLinearMap.IsSymmetric := hessian_symm l x p.unit
    have hH : sym H = H := by
      rw [sym, hs.clm_adjoint_eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    have h : sym H (e i) = ordinary H i • e i := (sym_symm H).apply_eigenvectorBasis dim i
    rw [hH] at h
    rw [h, show z i + q = ordinary H i from sub_add_cancel _ _]
  have h (i : Fin 14) := p.split l (e i) (a i) (b i) (z i) (d i) g hg rfl rfl
    (by rw [real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow]) (he i) (by unfold d; ring)
  have ha : (∑ i, a i^2) = 1 := by
    rw [show (∑ i, a i^2) = _ from e.sum_sq_inner_left x, ← real_inner_self_eq_norm_sq, p.unit]
  have hb : (∑ i, b i^2) = ⟪u,u⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact e.sum_sq_inner_left u
  have hab : (∑ i, a i * b i) = 0 := by
    simp only [a, b, real_inner_comm _ u, e.sum_inner_mul_inner, p.orth]
  have hw : (∑ i, w i) = 1 + ⟪u,u⟫ := by rw [show (∑ i, w i) = _ from
    sum_add_distrib (f := fun i => a i^2) (g := fun i => b i^2), ha, hb]
  have hwz : (∑ i, w i * z i) + m*B = A+B := by
    have he' (i) : w i * z i = A*a i^2 + 2*K*(a i*b i) + B*b i^2 := (h i).2.1
    simp_rw [he']
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ha, hb, hab]
    unfold m
    ring
  have hp : D^2 = ((A-B)/2)^2+K^2 := by
    unfold A B K
    linear_combination hD - 9*(1-g)^2*p.circle
  have hd₀ : (∑ i, (1-w i)) - m = 12 := by
    rw [sum_sub_distrib, hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold m
    norm_num
    ring
  have hd₁ : (∑ i, (1-w i)*d i) - m*(-C) = 0 := by
    have he' (i) : (1-w i)*d i = ⟪T x (e i),e i⟫ - (C*a i^2 + 2*S*(a i*b i) - C*b i^2) :=
      (h i).2.2.2.1
    simp_rw [he']
    rw [sum_sub_distrib, trace_zero, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ha, hb, hab]
    unfold m
    ring
  have hm (hn : m ≠ 0) : C^2 = 1 := by simpa [hS hn] using p.circle
  have hd₂ : (∑ i, (1-w i)*d i^2) - m*(-C)^2 = 6 := by
    have he' (i) : (1-w i)*d i^2 = ⟪T x (e i),T x (e i)⟫ - w i := (h i).2.2.2.2
    simp_rw [he']
    rw [sum_sub_distrib, trace_sq x p.unit, hw, neg_sq]
    have hc : m*C^2 = m := by
      by_cases hn : m = 0
      · rw [hn, zero_mul]
      rw [hm hn, mul_one]
    rw [hc]
    unfold m
    ring
  dsimp only
  intro f
  have hpol := polar_sum z w A B K D m hp (fun hn => by unfold K; rw [hS hn, mul_zero])
    (fun i => (h i).1) (by rw [hw]; unfold m; ring) hwz (fun t => f (q+t))
  have htr := transverse_sum d (fun i => 1-w i) C v r m hv hr hm (fun i => (h i).2.2.1)
    hd₀ hd₁ hd₂ (fun t => f (q+6*t-3*C))
  have he' (i) : q+6*d i-3*C = ordinary H i := by unfold d z; ring
  have hz (i) : q+z i = ordinary H i := by unfold z; ring
  simp only [he', show q+6*(-C)-3*C = q+B by unfold B; ring,
    show q+6*(v/2+r/6)-3*C = q+(3*v-3*C)+r by ring,
    show q+6*(v/2-r/6)-3*C = q+(3*v-3*C)-r by ring,
    show q+6*(-v)-3*C = q-6*v-3*C by ring] at htr
  simp only [hz, ← add_assoc, ← add_sub_assoc] at hpol
  simp_rw [sub_mul, one_mul, sum_sub_distrib] at htr
  change (∑ i, f (ordinary H i)) = 4*f (q+(3*v-3*C)+r) + 4*f (q+(3*v-3*C)-r) +
    4*f (q-6*v-3*C) + f (q+(A+B)/2+D) + f (q+(A+B)/2-D)
  linarith only [hpol,htr]

end CasseseChecks.Cartan
