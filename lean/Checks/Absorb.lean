module

public import Checks.Weights
public import Checks.Orthant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the estimates for a symmetric support to signed spectra. No
upper bound on the first divided difference is required. -/

@[expose] public section

open Filter Finset Topology

namespace CasseseChecks

open Shape

structure Jet.Bounds (s : Spectrum) (h : Spectrum → ℝ) : Prop where
  copos : Jet.Copositive s h
  slope : ∀ i, -margin s ≤ (slots.card:ℝ) * Jet.first s h i
  mixed : ∀ i j, i ≠ j → (slots.card:ℝ) * Jet.second s h i j ≤ margin s
  quotient : ∀ i j, i ≠ j → -margin s ≤ (slots.card:ℝ) * Jet.minus s h i j

namespace Shape

variable {s : Spectrum} {h : Spectrum → ℝ} {μ : Indices → ℝ}

private theorem paid (hs : Chamber s) (hc : Cap s) (hr : Reserve s μ) (hh : Jet.Bounds s h)
    {i j : Fin 14} (hij : i ≠ j) :
    0 ≤ (∑ I ∈ across i j, weighted s μ i j I) + (slots.card:ℝ) *
      (min (Jet.minus s h i j) (-Jet.second s h i j) + Jet.plus s h i j) * (s i+s j)^2 := by
  let L := min (Jet.minus s h i j) (-Jet.second s h i j)
  have hm : -margin s ≤ (slots.card:ℝ)*L := by
    unfold L
    rw [mul_min_of_nonneg _ _ slots_pos.le, mul_neg]
    exact le_min (hh.quotient i j hij) (neg_le_neg (hh.mixed i j hij))
  have hd := hs.sum_pos hij
  have h₁ := mul_le_mul_of_nonneg_right hm hd.le
  have h₂ := mul_le_mul_of_nonneg_left (show s i+s j ≤ 2 by linarith [hc.le i, hc.le j])
    (show 0 ≤ margin s from div_nonneg hc.width_bounds.1 (by norm_num))
  have h₃ : 0 ≤ 4*margin s + (slots.card:ℝ)*(L*(s i+s j)+Jet.first s h i+Jet.first s h j) := by
    linarith only [hh.slope i, hh.slope j, h₁, h₂]
  apply le_trans _ (add_le_add_left (hr.second i j hij) _)
  change 0 ≤ 4*margin s*(s i+s j) + (slots.card:ℝ)*(L+Jet.plus s h i j)*(s i+s j)^2
  rw [Jet.plus, mul_assoc (slots.card:ℝ), sq, ← mul_assoc (L + _), add_mul,
    div_mul_cancel₀ _ hd.ne']
  linarith only [mul_nonneg h₃ hd.le]

private theorem absorbed (hs : Chamber s) (hc : Cap s) (hr : Reserve s μ) (hh : Jet.Bounds s h)
    (u v : Spectrum) (i j : Fin 14) :
    0 ≤ (∑ I ∈ across i j, squares s u v μ I i j) + (slots.card:ℝ) *
      ((min (Jet.minus s h i j) (-Jet.second s h i j) + Jet.plus s h i j) * (u i*v j-u j*v i)^2) := by
  by_cases hij : i = j
  · subst j
    have he : across i i = ∅ := by ext; simp [across]
    simp [he]
  let e := u i*v j-u j*v i
  have h₁ : (∑ I ∈ across i j, weighted s μ i j I)*(e/(s i+s j))^2 ≤
      ∑ I ∈ across i j, squares s u v μ I i j := by
    rw [sum_mul]
    exact sum_le_sum fun I _ => le_add_of_nonneg_left (mul_nonneg (hr.first _ _) (sq_nonneg _))
  have h₂ := mul_nonneg (paid hs hc hr hh hij) (sq_nonneg (e/(s i+s j)))
  rw [add_mul, mul_assoc (_ * _) ((s i+s j)^2), ← mul_pow, mul_div_cancel₀ _ (hs.sum_pos hij).ne',
    mul_assoc (slots.card:ℝ)] at h₂
  exact le_trans h₂ (add_le_add_left h₁ _)

theorem frozen_test {p : ℝ} (hs : Chamber s) (hc : Cap s) (ha : 1 < alpha p)
    (ha' : alpha p < 2) {J : Indices → Indices} (hJ : ∀ I, J I = I ∨ J I = Iᶜ)
    (hx : ∀ I, part s (J I) ≠ 0)
    (hle : ∀ I, part s (J I)*part s (J I)ᶜ ≤ part s (J I)*part s (J I))
    (hr : Reserve s (slopes p s J)) (hh : Jet.Bounds s h) (hd : ContDiffAt ℝ 2 h s) :
    SpectralTest (frozen p J + h) s := by
  refine SpectralTest.of_lift (g := frozen p J) (h := h) rfl (Eventually.of_forall fun _ => le_rfl)
    (frozen_smooth _ _ _ (fun I _ => hx I)) hd hh.copos ?_
  intro u v
  have hsum := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ)
    fun j _ => absorbed hs hc hr hh u v i j
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have ht := mul_nonneg (inv_nonneg.mpr slots_pos.le) hsum
  rw [mul_add, inv_mul_cancel_left₀ slots_pos.ne'] at ht
  exact le_trans ht (add_le_add_left (frozen_bound hs ha ha' J hJ hx hle u v) _)

end Shape

theorem SpectralTest.touch {F G : Spectrum → ℝ} {s : Spectrum} (ht : SpectralTest G s)
    (he : G s = F s) (hle : ∀ᶠ y in 𝓝 s, G y ≤ F y) : SpectralTest F s := by
  obtain ⟨g,h,h',hc,hv⟩ := ht
  exact ⟨g,h.trans he, h'.and hle |>.mono (fun _ hx => hx.1.trans hx.2),hc,hv⟩

end CasseseChecks
