module

public import Checks.Hessian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Split each Hessian eigenvector into its polar and transverse components.
We allow a zero tangential vector when the cubic is ±1. The moment argument
does not have to choose a special basis in a repeated eigenspace. -/

@[expose] public section

open scoped Gradient RealInnerProductSpace

namespace CasseseChecks.Cartan

structure Plane (x u : Space) (C S : ℝ) : Prop where
  val : cubic x = C
  unit : ⟪x,x⟫ = 1
  circle : C^2 + S^2 = 1
  orth : ⟪x,u⟫ = 0
  edge : ⟪u,u⟫ ≠ 1 → S = 0 ∧ u = 0
  pole : S = 0 → u = 0
  radial : square x = C • x + S • u

theorem plane (x : Space) (hx : ⟪x,x⟫ = 1) : ∃ u S, Plane x u (cubic x) S := by
  let v := square x - cubic x • x
  let S := ‖v‖
  have ho : ⟪x,v⟫ = 0 := by
    rw [show v = square x - cubic x • x from rfl, inner_sub_right,
      real_inner_comm (square x) x, ← cubic_inner, real_inner_smul_right, hx]
    ring
  have hq : cubic x^2 + S^2 = 1 := by
    rw [show S^2 = ⟪v,v⟫ from (real_inner_self_eq_norm_sq v).symm]
    unfold v
    rw [inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_comm (square x) x,
      real_inner_smul_right, inner_sub_left, real_inner_smul_left, ← cubic_inner, eikonal, hx]
    ring
  refine ⟨S⁻¹ • v, S, rfl, hx, hq, by rw [real_inner_smul_right, ho, mul_zero], ?_, ?_, ?_⟩
  · intro h
    by_cases hs : v = 0
    · simp [S, hs]
    exact False.elim (h (by rw [real_inner_self_eq_norm_sq,
      show ‖S⁻¹ • v‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) hs, one_pow]))
  · intro h; simp [h]
  · have he : S • S⁻¹ • v = v := by
      by_cases hs : S = 0
      · have hv : v = 0 := norm_eq_zero.mp hs
        rw [hv, smul_zero, smul_zero]
      exact smul_inv_smul₀ hs v
    rw [he, show v = square x - cubic x • x from rfl, add_sub_cancel]

namespace Plane

variable {x u : Space} {C S : ℝ} (p : Plane x u C S)

include p

theorem tangential : T x u = S • x - C • u := by
  by_cases hs : S = 0
  · rw [p.pole hs, map_zero, hs, zero_smul, smul_zero, sub_zero]
  apply smul_right_injective Space hs
  have h := power x
  rw [p.radial, map_add, map_smul, map_smul, self, p.radial, p.unit] at h
  linear_combination (norm := module) h - p.circle • x

theorem polar_action (l : ℕ) (g : ℝ) (hg : (l:ℝ)⁻¹ = g) :
    let H := fderiv ℝ (∇ (potential l)) x
    let q := (2-g)*C
    H x = (q + -g*(2-g)*C) • x + (3*(1-g)*S) • u ∧
    H u = (3*(1-g)*S) • x + (q + -9*C) • u := by
  have he : ⟪square x,x⟫ = C := (cubic_inner x).symm.trans p.val
  have he' : ⟪square x,u⟫ = S := by
    rw [p.radial, inner_add_left, real_inner_smul_left, real_inner_smul_left, p.orth]
    by_cases hu : ⟪u,u⟫ = 1
    · rw [hu]; ring
    rw [(p.edge hu).1]; ring
  dsimp only
  constructor
  · rw [hessian l x p.unit, he, p.unit, self, p.radial, hg, p.val]
    module
  · rw [hessian l x p.unit, he', p.orth, p.tangential, hg, p.val]
    module

private theorem orthogonal (e : Space) (a b : ℝ) (ha : ⟪x,e⟫ = a) (hb : ⟪u,e⟫ = b) :
    let r := e-a • x-b • u
    ⟪x,r⟫ = 0 ∧ ⟪square x,r⟫ = 0 := by
  let r := e-a • x-b • u
  have h₀ : ⟪x,r⟫ = 0 := by
    simp only [r, inner_sub_right, ha, real_inner_smul_right, p.unit, p.orth]; ring
  have h₁ : ⟪u,r⟫ = 0 := by
    by_cases hu : ⟪u,u⟫ = 1
    · simp only [r, inner_sub_right, hb, real_inner_smul_right, hu, real_inner_comm x u, p.orth]
      ring
    rw [(p.edge hu).2, inner_zero_left]
  have h₂ : ⟪square x,r⟫ = 0 := by
    rw [p.radial, inner_add_left, real_inner_smul_left, real_inner_smul_left, h₀, h₁]; ring
  exact ⟨h₀,h₂⟩

private theorem transverse (e : Space) (a b d : ℝ) (ha : ⟪x,e⟫ = a) (hb : ⟪u,e⟫ = b)
    (he : ⟪e,e⟫ = 1) (ht : T x (e-a • x-b • u) = d • (e-a • x-b • u)) :
    let w := 1-(a^2+b^2)
    (w ≠ 0 → 4*d^3 - 3*d + C = 0) ∧
    w*d = ⟪T x e,e⟫ - (C*a^2 + 2*S*(a*b) - C*b^2) ∧
    w*d^2 = ⟪T x e,T x e⟫ - (a^2+b^2) := by
  let r := e-a • x-b • u
  obtain ⟨h₀,h₂⟩ := p.orthogonal e a b ha hb
  have hw : ⟪r,e⟫ = 1-(a^2+b^2) := by
    simp only [r, inner_sub_left, he, real_inner_smul_left, ha, hb]; ring
  refine ⟨fun hn => ?_, ?_, ?_⟩
  · rw [← p.val]
    exact off_cubic x r d p.unit (by rintro h; rw [h, inner_zero_left] at hw; exact hn hw.symm)
      h₀ h₂ ht
  · have h : ⟪T x r,e⟫ = d*(1-(a^2+b^2)) := by
      rw [show T x r = d • r from ht, real_inner_smul_left, hw]
    simp only [r, map_sub, map_smul, self, p.radial, p.tangential, inner_sub_left,
      inner_add_left, real_inner_smul_left, ha, hb] at h
    linarith only [h]
  · have h : ⟪T x (T x r),e⟫ = d^2*(1-(a^2+b^2)) := by
      rw [show T x r = d • r from ht, map_smul, show T x r = d • r from ht,
        real_inner_smul_left, real_inner_smul_left, hw]
      ring
    have tx : T x (T x x) = x := by rw [self, power, p.unit, one_smul]
    have tu : T x (T x u) = u := by
      rw [p.tangential, map_sub, map_smul, map_smul, self, p.radial, p.tangential]
      linear_combination (norm := module) p.circle • u
    unfold r at h
    simp only [map_sub, map_smul, tx, tu, inner_sub_left, real_inner_smul_left, ha, hb,
      symmetry x (T x e) e] at h
    linarith only [h]

/-- Moment contributions from a single Hessian eigenvector `e`. `z` is
its shifted eigenvalue and `d` the corresponding transverse root. -/
theorem split (l : ℕ) (e : Space) (a b z d g : ℝ) (hg : (l:ℝ)⁻¹ = g)
    (ha : ⟪x,e⟫ = a) (hb : ⟪u,e⟫ = b) (he : ⟪e,e⟫ = 1)
    (h : fderiv ℝ (∇ (potential l)) x e = (z+(2-g)*C) • e) (hd : 6*d = z+3*C) :
    let A := -g*(2-g)*C
    let B := -9*C
    let K := 3*(1-g)*S
    let w := a^2+b^2
    (w ≠ 0 → (z-A)*(z-B) = K^2) ∧
    w*z = A*a^2 + 2*K*(a*b) + B*b^2 ∧
    (1-w ≠ 0 → 4*d^3 - 3*d + C = 0) ∧
    (1-w)*d = ⟪T x e,e⟫ - (C*a^2 + 2*S*(a*b) - C*b^2) ∧
    (1-w)*d^2 = ⟪T x e,T x e⟫ - w := by
  let H := fderiv ℝ (∇ (potential l)) x
  let A := -g*(2-g)*C
  let B := -9*C
  let K := 3*(1-g)*S
  obtain ⟨h₁,h₂⟩ := p.polar_action l g hg
  have hh := hessian_symm l x p.unit
  have ea : (z-A)*a = K*b := by
    have eq : ⟪H x,e⟫ = ⟪x,H e⟫ := hh x e
    rw [h₁, h, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, ha, hb] at eq
    unfold A K
    linarith only [eq]
  have eb : (z-B)*b = K*a := by
    have eq : ⟪H u,e⟫ = ⟪u,H e⟫ := hh u e
    rw [h₂, h, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, ha, hb] at eq
    unfold B K
    linarith only [eq]
  refine ⟨fun hn => ?_, ?_, p.transverse e a b d ha hb he ?_⟩
  · by_cases ha₀ : a = 0
    · have hne : b ≠ 0 := by intro heq; exact hn (by simp [ha₀,heq])
      apply mul_right_cancel₀ hne
      linear_combination (z-A)*eb + K*ea
    apply mul_right_cancel₀ ha₀
    linear_combination (z-B)*ea + K*eb
  · linear_combination a*ea + b*eb
  let r := e-a • x-b • u
  have her : H r = (z+(2-g)*C) • r := by
    unfold r H
    rw [map_sub, map_sub, map_smul, map_smul, h, h₁, h₂]
    linear_combination (norm := module) ea • x + eb • u
  obtain ⟨h₀,h₂⟩ := p.orthogonal e a b ha hb
  unfold H at her
  rw [hessian l x p.unit, hg, p.val, h₀, h₂] at her
  change T x r = d • r
  linear_combination (norm := module) (1/6:ℝ) • her - (1/6:ℝ) • (hd • r)

end Plane
end CasseseChecks.Cartan
