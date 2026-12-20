module

public import Checks.Fourfold
public import Checks.SpectralTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the negative cube tests and the local curvature estimates
for the same explicit integrand, with coefficients fixed before `p`. -/

@[expose] public section

open Filter Topology
open scoped Gradient

namespace CasseseChecks

structure Coefficients where
  D : ℝ
  C₀ : ℝ
  C₁ : ℝ
  r₀ : ℝ
  τ : ℝ
  η : ℝ
  hr : 0 < r₀
  hτ : 0 < τ
  hη : 0 < η

noncomputable def Coefficients.lift (c : Coefficients) {l : ℕ} (hl : 0 < l) : LiftData l where
  h := Seed.h l c.D c.C₀ c.C₁
  d := Seed.d
  r₀ := c.r₀
  τ := c.τ
  η := c.η
  hr := c.hr
  hτ := c.hτ
  hη := c.hη
  hc := Seed.h_cont l c.D c.C₀ c.C₁
  dc := Seed.d_cont
  d_one := Seed.d_one
  shift := Seed.h_shift l c.D c.C₀ c.C₁ 1
  scale := fun t ht => Seed.h_scale hl c.D c.C₀ c.C₁ t ht.le
  vanish := fun v _ => Seed.h_axis hl c.D c.C₀ c.C₁ v

namespace Cartan

open Seed

noncomputable def middlePower (j : ℕ) (v γ : ℝ) :=
  let C := 4*v^3 - 3*v
  let c := 3*v - 3*C
  let a := -γ*(2-γ)*C
  let b := -9*C
  let D := Real.sqrt (((a-b)/2)^2 + 9*(1-γ)^2*(1-C^2))
  let u := -9*v / cartanRadius v
  let x := ((a+b)/2-c+D) / cartanRadius v
  let y := ((a+b)/2-c-D) / cartanRadius v
  4*u^j + x^j + y^j

/-- Only the two even moments are needed, so no labeling convention for
the six middle eigenvalues is required. `moment` is *not* normalized. -/
def Matches (s : Spectrum) (v γ : ℝ) : Prop :=
  Tied s ∧ s 12 = s 13 ∧ LiftData.spread s = cartanRadius v ∧
    moment 2 s = (cartanRadius v)^2 * middlePower 2 v γ ∧
    moment 24 s = (cartanRadius v)^24 * middlePower 24 v γ

theorem evaluation (c : Coefficients) {l : ℕ} (hl : 0 < l) (A : Endomorphism) (v γ : ℝ)
    (h : Matches (ordinary A) v γ) :
    (c.lift hl).h (ordinary A) = (cartanRadius v)^(14*l) * cartanProfile v γ := by
  obtain ⟨ht,he,hr,h₂,h₂₄⟩ := h
  rw [← hr] at h₂ h₂₄
  have ha : 0 ≤ middlePower 2 v γ := by unfold middlePower; dsimp only; positivity
  have hb : 0 ≤ middlePower 24 v γ := by unfold middlePower; dsimp only; positivity
  have hs : Antitone (ordinary A) := (sym_symm A).eigenvalues_antitone dim
  refine (on_ties hl c.D c.C₀ c.C₁ _ hs ht he _ _ ha hb h₂ h₂₄).trans ?_
  rw [hr]
  simp only [root, middlePower, one_pow, mul_one, cartanProfile, ← add_assoc]

theorem spectrum_matches (l : ℕ) (hl : 0 < l) (x : UnitSphere) :
    Matches (ordinary (fderiv ℝ (∇ (potential l)) x)) (angle x) (l:ℝ)⁻¹ := by
  obtain ⟨ht, he, hr, hp, h⟩ := fourfold l hl x
  have hn (j : ℕ) : moment j (ordinary (fderiv ℝ (∇ (potential l)) x)) =
      (cartanRadius (angle x))^j * middlePower j (angle x) (l:ℝ)⁻¹ := by
    rw [h]
    simp only [middlePower, div_pow]
    field_simp
  exact ⟨ht, he, hr, hn 2, hn 24⟩

end Cartan

noncomputable def candidate (c : Coefficients) {l : ℕ} (hl : 0 < l) (p : ℝ) : Endomorphism → ℝ :=
  (c.lift hl).profile p ∘ signed

/-- No curvature assumption. The same eventual lower bound on `l` works
for all choices of coefficients, but the interval of `p` may depend on them. -/
theorem negative_tests : ∀ᶠ l : ℕ in atTop, ∀ (hl : 0 < l) (c : Coefficients),
    ∀ᶠ p in 𝓝[>] (7:ℝ), NegativeTest p (candidate c hl p) := by
  filter_upwards [reduction Cartan.angle Cartan.angle_cont Cartan.angle_bound Cartan.angle_zero]
    with l h
  intro hl c
  exact h _ (c.lift hl) (Cartan.smooth l) (Cartan.scale l)
    (fun x => Cartan.evaluation c hl _ _ _ (Cartan.spectrum_matches l hl x))

/-- The local curvature condition, only on spectra with first entry one
and distinct moduli. The coefficients are chosen before `p`. -/
def CurvatureInput : Prop := ∀ᶠ l : ℕ in atTop, ∃ (hl : 0 < l) (c : Coefficients),
  ∀ᶠ p in 𝓝[>] (7:ℝ), ∀ s : Spectrum, Chamber s → s 0 = 1 →
    SpectralTest ((c.lift hl).profile p) s

/-- No arbitrary integrand, angular coordinate, Hessian seed or potential
is an input here. The same choice of coefficients works for all `p` close to 7. -/
theorem concrete_reduction (hl : CurvatureInput) : ∀ᶠ l : ℕ in atTop,
    ∃ (hpos : 0 < l) (c : Coefficients), ∀ᶠ p in 𝓝[>] (7:ℝ), Counterexample p (candidate c hpos p) := by
  filter_upwards [negative_tests,hl] with l hr h
  obtain ⟨hpos,c,htest⟩ := h
  refine ⟨hpos,c,?_⟩
  filter_upwards [hr hpos c, htest, self_mem_nhdsWithin] with p hn ht hp
  exact ⟨hn, convex_of_spectral_tests hn.2.1 ((c.lift hpos).profile_scale p (le_of_lt hp)) ht⟩

end CasseseChecks
