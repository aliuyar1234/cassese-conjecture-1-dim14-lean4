module

public import Checks.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank-one convexity of the actual complementary-product background on
endomorphisms. The estimate for a frozen branch also applies to a choice
which uses the positive product regardless of modulus at negative determinant. -/

@[expose] public section

open Filter Finset Topology Matrix

namespace CasseseChecks.Shape

open SVD Exterior

noncomputable def slopes (p : ℝ) (s : Spectrum) (J : Indices → Indices) (I : Indices) :=
  sigma (alpha p) (part s (J I))

theorem mass_choice (s : Spectrum) {I J : Indices} (h : J = I ∨ J = Iᶜ) :
    part s J + part s Jᶜ = mass s I := by
  rcases h with rfl|rfl <;> simp [mass, add_comm]

private theorem sum_jet (f : Indices → ℝ → ℝ) (hf : ∀ I, TwiceAt (f I) 0) (c : ℝ) :
    deriv (deriv fun t => c * ∑ I ∈ slots, f I t) 0 =
      c * ∑ I ∈ slots, deriv (deriv (f I)) 0 := by
  have hd : deriv (fun t => c * ∑ I ∈ slots, f I t) =ᶠ[𝓝 0]
      fun t => c * ∑ I ∈ slots, deriv (f I) t := by
    have h₁ : ∀ᶠ t in 𝓝 0, ∀ I, DifferentiableAt ℝ (f I) t :=
      eventually_all.mpr fun I => (hf I).1
    filter_upwards [h₁] with t ht
    exact ((HasDerivAt.fun_sum (u := slots) (fun I _ => (ht I).hasDerivAt)).const_mul c).deriv
  have h₂ : HasDerivAt (fun t => ∑ I ∈ slots, deriv (f I) t)
      (∑ I ∈ slots, deriv (deriv (f I)) 0) 0 := HasDerivAt.fun_sum fun I _ => (hf I).2.hasDerivAt
  exact ((h₂.const_mul c).congr_of_eventuallyEq hd).deriv

/-- The lower bound on the background variation counts ordered pairs of
indices and all seven-sets. The same normalization occurs in `Jet.lower_bound`. -/
theorem frozen_bound {s : Spectrum} (hs : Chamber s) {p : ℝ} (ha : 1 < alpha p)
    (ha' : alpha p < 2) (J : Indices → Indices) (hJ : ∀ I, J I = I ∨ J I = Iᶜ)
    (hx : ∀ I, part s (J I) ≠ 0)
    (hle : ∀ I, part s (J I)*part s (J I)ᶜ ≤ part s (J I)*part s (J I)) (u v : Spectrum) :
    (slots.card : ℝ)⁻¹ * (∑ i, ∑ j, ∑ I ∈ across i j, squares s u v (slopes p s J) I i j) ≤
      4 * variation s (frozen p J) u v := by
  let x := fun I t => part (ray s u v t) (J I)
  let y := fun I t => part (ray s u v t) (J I)ᶜ
  let b := fun I t => signedBranch (alpha p) (x I t) (y I t)
  obtain ⟨d,hd⟩ : ∃ d : ℝ, ∀ t : ℝ, (diagonal s + t • vecMulVec u v).det =
      (diagonal s).det + t*d := minor_affine (diagonal s) u v id id
  have he (I) : ∀ᶠ t in 𝓝 0, x I t*y I t = (diagonal s).det + d*t := by
    refine Eventually.of_forall fun t => ?_
    rw [mul_comm d t, ← hd, ← signed_product]
    exact prod_mul_prod_compl (J I) (ray s u v t)
  have h (I) : TwiceAt (b I) 0 ∧ slopes p s J I *
      deriv (deriv fun t => mass (ray s u v t) I) 0 ≤ deriv (deriv (b I)) 0 := by
    have hm : x I + y I = fun t => mass (ray s u v t) I := funext fun _ => mass_choice _ (hJ I)
    have hn : x I 0 ≠ 0 := by simpa only [x, ray_zero hs] using hx I
    have hl : x I 0*y I 0 ≤ x I 0*x I 0 := by simpa only [x, y, ray_zero hs] using hle I
    have h₁ := scalar_estimate _ _ _ ha ha' (part_twice hs u v (J I))
      (part_twice hs u v (J I)ᶜ) hn hl (he I)
    rw [← hm]
    simpa only [slopes, b, x, y, ray_zero hs] using h₁
  rw [← pairing_identity hs, ← ray_variation hs u v (frozen_smooth p J s (fun I _ => hx I))]
  change _ ≤ 4 * deriv (deriv fun t => (slots.card : ℝ)⁻¹ * ∑ I ∈ slots, b I t) 0
  rw [sum_jet b (fun I => (h I).1), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun I _ => (h I).2)) (by positivity)) (by norm_num)

theorem takeLarger_choice (s : Spectrum) (I : Indices) :
    takeLarger s I = I ∨ takeLarger s I = Iᶜ := by unfold takeLarger; split <;> simp

theorem selected_squares {s : Spectrum} (hs : Chamber s) {p : ℝ}
    (ha : 1 < alpha p) (ha' : alpha p < 2) (I K : Indices) :
    let μ := slopes p s (takeLarger s)
    0 ≤ (μ I-μ K)*(mass s I-mass s K) ∧ 0 ≤ (μ I+μ K)*(mass s I+mass s K) := by
  let x := fun I => part s (takeLarger s I)
  let y := fun I => part s (takeLarger s I)ᶜ
  have hd (A) : x A*y A = ∏ i, s i := prod_mul_prod_compl _ _
  have hxy (A) : |y A| ≤ |x A| := (chosen hs A).2
  have hm (A) : x A+y A = mass s A := mass_choice _ (takeLarger_choice s A)
  have h₁ := slope_product _ (x I) (y I) (x K) (y K) ha.le ha'.le
    ((hd I).trans (hd K).symm) (hxy I) (hxy K)
  have h₂ := slope_product _ (x I) (y I) (-(x K)) (-(y K)) ha.le ha'.le
    (by rw [neg_mul_neg, hd, hd]) (hxy I) (by simpa using hxy K)
  rw [hm, hm] at h₁
  rw [sigma_odd, sub_neg_eq_add, ← neg_add, sub_neg_eq_add, hm, hm] at h₂
  exact ⟨h₁,h₂⟩

theorem background_test {s : Spectrum} (hs : Chamber s) {p : ℝ}
    (ha : 1 < alpha p) (ha' : alpha p < 2) : SpectralTest (background p) s := by
  obtain ⟨he,hle⟩ := contact hs p ha'.le
  refine ⟨_,he, Eventually.of_forall hle, frozen_smooth _ _ _ (fun I _ => (chosen hs I).1), ?_⟩
  intro u v
  have hn := frozen_bound hs ha ha' _ (takeLarger_choice s) (fun I => (chosen hs I).1)
    (fun I => selected_bound (chosen hs I).2) u v
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 4)
  refine le_trans (mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    sum_nonneg fun I _ => ?_)) hn
  obtain ⟨h₁,h₂⟩ := selected_squares hs ha ha' I (exchange i j I)
  exact add_nonneg (mul_nonneg h₁ (sq_nonneg _)) (mul_nonneg h₂ (sq_nonneg _))

theorem background_convex (p : ℝ) (hp : 7 < p) (hp' : p < 14) (X B : Endomorphism)
    (hb : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1) :
    ConvexOn ℝ Set.univ (fun t : ℝ => background p (signed (X + t • B))) := by
  have hc : Continuous (background p ∘ signed) :=
    background_cont.comp (f := fun A => (p, signed A)) (continuous_const.prodMk signed_continuous)
  refine convex_on_all_lines _ hc B (Dense.mono ?_ (simple_lines B hb)) X
  intro A hA t
  have ha : 1 < alpha p ∧ alpha p < 2 := by
    rw [alpha, degree, max_eq_right hp.le]; constructor <;> linarith
  exact (background_test (hA t).chamber ha.1 ha.2).line A B t (hA t) hb

end CasseseChecks.Shape
