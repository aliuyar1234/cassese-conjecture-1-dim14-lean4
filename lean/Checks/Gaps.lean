module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Curvature of a power of the value at a moving stationary point. -/

public section

open Filter Topology

namespace CasseseChecks

/-- For an open gap the signed determinant has the form `P(x) + t*T(x)`
along a rank-one line. `z(t)` is the maximizing root of its first derivative.
Use `A = -vᵀRv`, `B = vᵀR²v`, `D = tr(R²)` and `ℓ = j+2`. -/
theorem gap_second (P T z : ℝ → ℝ) (A B D : ℝ) (j : ℕ)
    (hp : 0 < P (z 0)) (hd : 0 < D)
    (h₁ : T (z 0) = P (z 0)*A) (h₂ : deriv T (z 0) = P (z 0)*B)
    (hp₂ : HasDerivAt (deriv P) (-(P (z 0))*D) (z 0))
    (ht₂ : DifferentiableAt ℝ (deriv T) (z 0))
    (h : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ z t ∧ DifferentiableAt ℝ P (z t) ∧
      DifferentiableAt ℝ T (z t) ∧ deriv P (z t) + t*deriv T (z t) = 0) :
    HasDerivAt (deriv (fun t => (P (z t) + t*T (z t))^(j+2)))
      (((j:ℝ)+2)*P (z 0)^(j+2)*(((j:ℝ)+1)*A^2 + B^2/D)) 0 := by
  let M := fun t => P (z t) + t*T (z t)
  have hM : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt M (T (z t)) t := by
    filter_upwards [h] with t ht
    obtain ⟨hz,hp',ht',he⟩ := ht
    have hpz := hp'.hasDerivAt.comp t hz.hasDerivAt
    have htz := ht'.hasDerivAt.comp t hz.hasDerivAt
    apply (hpz.add ((hasDerivAt_id' t).mul htz)).congr_deriv
    simp only [Function.comp_apply]
    linarith only [congrArg (fun x : ℝ => x*deriv z t) he]
  have hz := h.self_of_nhds.1.hasDerivAt
  have h₃ := (hp₂.comp 0 hz).add ((hasDerivAt_id' (0:ℝ)).mul (ht₂.hasDerivAt.comp 0 hz))
  have heq := h₃.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (h.mono fun _ hx => hx.2.2.2))
  simp only [Function.comp_apply, h₂, one_mul, zero_mul, add_zero] at heq
  have hz' : deriv z 0 = B/D := by
    apply (eq_div_iff hd.ne').mpr
    apply mul_left_cancel₀ hp.ne'
    linarith only [heq]
  have htz := h.self_of_nhds.2.2.1.hasDerivAt.comp 0 hz
  have hpow := ((hM.self_of_nhds.pow (j+1)).const_mul (((j+2:ℕ):ℝ))).mul htz
  refine (hpow.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hm : M 0 = P (z 0) := by simp [M]
    simp only [Pi.pow_apply, Function.comp_apply, hm, h₁, h₂, hz', Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  · filter_upwards [hM] with t ht using (ht.pow (j+2)).deriv

end CasseseChecks
