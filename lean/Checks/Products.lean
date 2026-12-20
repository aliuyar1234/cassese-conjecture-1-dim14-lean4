module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar derivative and the frame sign in the complementary-product average. -/

@[expose] public section

open Filter Topology
namespace CasseseChecks

noncomputable def branch (a x y : ℝ) := (1-a/2)*x^a + (a/2)*(x*y)*x^(a-2)

private theorem dbranch (a : ℝ) (x y : ℝ → ℝ) (t : ℝ) (hp : 0 < x t)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    deriv (fun s => branch a (x s) (y s)) t =
      a/2*(2-a)*(x t)^(a-1)*(deriv x t + deriv y t) +
      a/2*(a-1)*(x t)^(a-2)*(deriv x t*y t + x t*deriv y t) := by
  have h₁ := (hx.hasDerivAt.rpow_const (p := a) (.inl hp.ne')).const_mul (1-a/2)
  have h₂ := ((hx.hasDerivAt.mul hy.hasDerivAt).const_mul (a/2)).mul
    (hx.hasDerivAt.rpow_const (p := a-2) (.inl hp.ne'))
  apply ((h₁.add h₂).congr_deriv _).deriv
  simp only [Pi.mul_apply]
  rw [Real.rpow_sub_one hp.ne' (a-2), show a-1 = a-2+1 by ring, Real.rpow_add_one hp.ne']
  have hm := div_mul_cancel₀ ((x t)^(a-2)) hp.ne'
  linear_combination (a/2 * y t * deriv x t * (a-2)) * hm

/-- Twice differentiating the scalar formula when the product is affine. For the
negative large factor, reflect `(x,y)` simultaneously before applying this lemma. -/
theorem branch_second (a : ℝ) (x y : ℝ → ℝ) (t x₂ y₂ : ℝ) (hp : 0 < x t)
    (hx : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ x s) (hy : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ y s)
    (hxx : HasDerivAt (deriv x) x₂ t) (hyy : HasDerivAt (deriv y) y₂ t)
    (hprod : ∃ A B : ℝ, ∀ᶠ s in 𝓝 t, x s*y s = A+B*s) :
    HasDerivAt (deriv (fun s => branch a (x s) (y s)))
      (a/2*(a-1)*(2-a)*(x t)^(a-3)*(x t-y t)*(deriv x t)^2 +
        a/2*(2-a)*(x t)^(a-1)*(x₂+y₂)) t := by
  obtain ⟨A, B, hprod⟩ := hprod
  have hdet : HasDerivAt (fun s => deriv x s*y s + x s*deriv y s) 0 t := by
    apply (hasDerivAt_const t B).congr_of_eventuallyEq
    filter_upwards [hx, hy, eventually_eventually_nhds.mpr hprod] with s hxs hys heq
    have he : x * y =ᶠ[𝓝 s] (fun r => A+B*r) := heq
    have hd := (hxs.hasDerivAt.mul hys.hasDerivAt).congr_of_eventuallyEq
      (f₁ := fun s => A+B*s) he.symm
    simpa using hd.unique ((hasDerivAt_const s A).add ((hasDerivAt_id' s).const_mul B))
  have h := hx.self_of_nhds.hasDerivAt
  have h₁ := ((h.rpow_const (p := a-1) (.inl hp.ne')).const_mul (a/2*(2-a))).mul (hxx.add hyy)
  have h₂ := ((h.rpow_const (p := a-2) (.inl hp.ne')).const_mul (a/2*(a-1))).mul hdet
  refine ((h₁.add h₂).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.add_apply]
    rw [show a-1-1 = a-3+1 by ring, show a-2-1 = a-3 by ring, Real.rpow_add_one hp.ne']
    ring
  · filter_upwards [hx, hy, h.continuousAt.eventually (lt_mem_nhds hp)] with s hs hs' hp'
    exact dbranch a x y s hp' hs hs'

/-- The odd slope for `1 < a < 2`. -/
noncomputable def sigma (a x : ℝ) :=
  a/2*(2-a)*((max x 0)^(a-1) - (max (-x) 0)^(a-1))

theorem sigma_pos_branch (a x : ℝ) (ha : 1 < a) (hx : 0 < x) :
    sigma a x = a/2*(2-a)*x^(a-1) := by
  simp [sigma, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le),
    Real.zero_rpow (sub_pos.mpr ha).ne']

theorem sigma_odd (a x : ℝ) : sigma a (-x) = - sigma a x := by
  simp only [sigma, neg_neg]
  ring

private theorem sigma_mono (a : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 2) : Monotone (sigma a) := by
  intro x y h
  have hp : 0 ≤ a/2*(2-a) := mul_nonneg (by linarith) (by linarith)
  apply mul_le_mul_of_nonneg_left _ hp
  exact sub_le_sub (Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) (by linarith))
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max (neg_le_neg h) le_rfl) (by linarith))

private theorem contraction (x y u v : ℝ) (hp : x*y = u*v)
    (hx : |y| ≤ |x|) (hu : |v| ≤ |u|) : |y-v| ≤ |x-u| := by
  have hxy : x*(y-v) = -(x-u)*v := by linarith
  have huv : u*(y-v) = -(x-u)*y := by linarith
  have hsq : (y-v)^2*(x^2+u^2) = (x-u)^2*(y^2+v^2) := by
    linarith only [congrArg (fun w : ℝ => w^2) hxy, congrArg (fun w : ℝ => w^2) huv]
  apply sq_le_sq.mp
  by_contra! h
  have hpos : 0 < y^2+v^2 := by nlinarith [sq_nonneg (y+v), sq_nonneg (x-u)]
  have hle := add_le_add (sq_le_sq.mpr hx) (sq_le_sq.mpr hu)
  linarith only [hsq, mul_lt_mul_of_pos_right h hpos, mul_le_mul_of_nonneg_left hle (sq_nonneg (y-v))]

theorem slope_product (a x y u v : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hp : x*y = u*v) (hx : |y| ≤ |x|) (hu : |v| ≤ |u|) :
    0 ≤ (sigma a x-sigma a u) * (x+y-(u+v)) := by
  have h := abs_sub_le_iff.mp (contraction x y u v hp hx hu)
  rcases le_total x u with hxu | hux
  · rw [abs_of_nonpos (sub_nonpos.mpr hxu)] at h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sigma_mono a ha ha' hxu)) (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr hux)] at h
    exact mul_nonneg (sub_nonneg.mpr (sigma_mono a ha ha' hux)) (by linarith)

/-- One unordered pair in the frame sum, before collecting squares. -/
theorem frame_nonneg (a x y u v K L : ℝ) (ha : 1 < a) (ha' : a < 2)
    (hp : x*y = u*v) (hx : |y| ≤ |x|) (hu : |v| ≤ |u|) :
    0 ≤ sigma a x*((K^2+L^2)*(x+y)-2*K*L*(u+v)) +
        sigma a u*((K^2+L^2)*(u+v)-2*K*L*(x+y)) := by
  have h₁ := slope_product a x y u v ha.le ha'.le hp hx hu
  have h₂ := slope_product a x y (-u) (-v) ha.le ha'.le (by linarith) hx (by simpa using hu)
  rw [sigma_odd] at h₂
  linarith only [mul_nonneg h₁ (sq_nonneg (K+L)), mul_nonneg h₂ (sq_nonneg (K-L))]

/-- Only the first square is automatically nonnegative on the continued branch. -/
theorem continuation_first_square (a x y u v : ℝ) (ha : 1 < a) (ha' : a < 2)
    (hp : x*y = u*v) (hx : 0 < x) (hu : 0 < u) (hy : y ≤ 0) (hv : v ≤ 0) :
    0 ≤ (sigma a x-sigma a u) * (x+y-(u+v)) := by
  rcases le_total x u with hxu | hux
  · have hyv := le_of_mul_le_mul_left (show x*y ≤ x*v by
      linarith [mul_le_mul_of_nonpos_right hxu hv]) hx
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sigma_mono a ha.le ha'.le hxu)) (by linarith)
  · have hvy := le_of_mul_le_mul_left (show u*v ≤ u*y by
      linarith [mul_le_mul_of_nonpos_right hux hy]) hu
    exact mul_nonneg (sub_nonneg.mpr (sigma_mono a ha.le ha'.le hux)) (by linarith)

end CasseseChecks
