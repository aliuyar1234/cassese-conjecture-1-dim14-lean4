module

public import Checks.SpectrumLaw
public import Checks.Raw
public import Checks.Cartan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The polar eigenvalues lie in the interval bounded by the two outer
fourfold values. Read off the actual ordered slots, including at ties. -/

public section

open Finset
open scoped Gradient RealInnerProductSpace

namespace CasseseChecks.Cartan

open Seed

private theorem lower_polar (g v r C S D : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hv : |v| ≤ 1/2) (hr : r^2 = 27*(1-v^2)) (hr' : 9/2 ≤ r)
    (hc : C = 4*v^3-3*v) (hs : C^2+S^2 = 1)
    (hd : D^2 = ((-g*(2-g)*C - -9*C)/2)^2 + 9*(1-g)^2*(1-C^2)) :
    3*v-3*C-r ≤ (-g*(2-g)*C + -9*C)/2-D := by
  let t := (r-3*v)/6
  have ht : 1/2 ≤ t := by unfold t; linarith [(abs_le.mp hv).2]
  have ht' : t ≤ 1 := by
    unfold t
    nlinarith [(abs_le.mp hv).1, sq_nonneg (1+2*v)]
  have he : C = 4*t^3 - 3*t := by
    unfold t
    linear_combination hc - (r-9*v)*hr/54
  have hs' : S^2+(4*t^3-3*t)^2 = 1 := by rw [← he, add_comm, hs]
  have h₁ := cartan_lower t S g 1 0 ht ht' hg hg' hs'
  have h₂ := cartan_lower t S g 0 1 ht ht' hg hg' hs'
  dsimp only at h₁ h₂
  rw [← he] at h₁ h₂
  let w := (-g*(2-g)*C + -9*C)/2 + 6*t+3*C
  have hw : 0 ≤ w := by unfold w; linarith only [h₁,h₂]
  have det : 0 ≤ (1-t^2)*(9*(4*t^2-1)*(4*t^2+1)+g*(2-g)*(48*t^4+9)) := by
    have hu : 0 ≤ 1-t^2 := by nlinarith
    have hv' : 0 ≤ 4*t^2-1 := by nlinarith
    have hg'' : 0 ≤ 2-g := by linarith
    positivity
  have hdw : D^2 ≤ w^2 := by
    unfold w
    rw [he] at hd ⊢
    linarith only [hd,det]
  have hd' : D ≤ w := by nlinarith
  unfold w t at hd'
  linarith only [hd']

private theorem sorted_ends (s : Spectrum) (hi lo m X Y : ℝ) (hs : Antitone s)
    (law : SpectralLaw s hi lo m X Y) (hh : lo ≤ hi)
    (hm : lo ≤ m ∧ m ≤ hi) (hX : lo ≤ X ∧ X ≤ hi) (hY : lo ≤ Y ∧ Y ≤ hi) :
    (∀ i, i ≤ (3 : Fin 14) → s i = hi) ∧ (∀ i, (10 : Fin 14) ≤ i → s i = lo) := by
  let f (t : ℝ) : ℝ := if lo ≤ t ∧ t ≤ hi then 0 else 1
  have bound (i) : lo ≤ s i ∧ s i ≤ hi := by
    have hz : (∑ j, f (s j)) = 0 := by rw [law]; simp [f, hh, hm, hX, hY]
    have h : f (s i) ≤ 0 := hz ▸ (single_le_sum (f := fun j => f (s j))
      (fun _ _ => by unfold f; split <;> norm_num) (mem_univ i))
    by_contra hn
    norm_num [f, hn] at h
  have many (v : ℝ) (hv : v = hi ∨ v = lo) :
      4 ≤ ∑ i, (if s i = v then (1:ℝ) else 0) := by
    rw [law (fun t => if t = v then 1 else 0)]
    have hp (t : ℝ) : 0 ≤ (if t = v then (1:ℝ) else 0) := by split <;> norm_num
    rcases hv with h | h
    · rw [ite_eq_left h.symm]; linarith only [hp lo, hp m, hp X, hp Y]
    · rw [ite_eq_left h.symm]; linarith only [hp hi, hp m, hp X, hp Y]
  constructor
  · intro i hi₀
    apply le_antisymm (bound i).2
    by_contra! hn
    have hb : 4 ≤ ∑ j : Fin 14, (if j < 3 then (1:ℝ) else 0) := by
      refine (many hi (.inl rfl)).trans (sum_le_sum fun j _ => ?_)
      by_cases hj : j < 3
      · rw [ite_eq_left hj]; split <;> norm_num
      have h : s j < hi := (hs (hi₀.trans (le_of_not_gt hj))).trans_lt hn
      simp [hj,h.ne]
    norm_num [Fin.sum_univ_succ] at hb
    revert hb; decide
  · intro i hi₀
    apply le_antisymm _ (bound i).1
    by_contra! hn
    have hb : 4 ≤ ∑ j : Fin 14, (if 10 < j then (1:ℝ) else 0) := by
      refine (many lo (.inr rfl)).trans (sum_le_sum fun j _ => ?_)
      by_cases hj : 10 < j
      · rw [ite_eq_left hj]; split <;> norm_num
      have h : lo < s j := hn.trans_le (hs ((le_of_not_gt hj).trans hi₀))
      simp [hj,h.ne']
    norm_num [Fin.sum_univ_succ] at hb
    revert hb; decide

private theorem fourteen (f : Fin 14 → ℝ) : (∑ i, f i) =
    f 0 + f 1 + f 2 + f 3 + (∑ i ∈ ({4,5,6,7,8,9} : Finset (Fin 14)), f i) +
      f 10 + f 11 + f 12 + f 13 := by
  norm_num [Fin.sum_univ_succ]
  ring

private theorem read_slots (s : Spectrum) (hi lo m X Y : ℝ) (hs : Antitone s)
    (law : SpectralLaw s hi lo m X Y) (hh : lo ≤ hi)
    (hm : lo ≤ m ∧ m ≤ hi) (hX : lo ≤ X ∧ X ≤ hi) (hY : lo ≤ Y ∧ Y ≤ hi) :
    Tied s ∧ s 12 = s 13 ∧ LiftData.spread s = (hi-lo)/2 ∧
      ∀ j, moment j s = 4*(m-(hi+lo)/2)^j + (X-(hi+lo)/2)^j + (Y-(hi+lo)/2)^j := by
  obtain ⟨ha,hb⟩ := sorted_ends s hi lo m X Y hs law hh hm hX hY
  have h₀ := ha 0 (by decide)
  have h₁ := ha 1 (by decide)
  have h₂ := ha 2 (by decide)
  have h₃ := ha 3 (by decide)
  have h₁₀ := hb 10 (by decide)
  have h₁₁ := hb 11 (by decide)
  have h₁₂ := hb 12 (by decide)
  have h₁₃ := hb 13 (by decide)
  refine ⟨by simp [Tied,h₀,h₁,h₂,h₃,h₁₀,h₁₁,h₁₂], h₁₂.trans h₁₃.symm, ?_, fun j => ?_⟩
  · rw [LiftData.spread, h₀,h₁,h₂,h₃,h₁₀,h₁₁,h₁₂]; ring
  have hc : mid s = (hi+lo)/2 := by
    rw [mid, high, low, h₀,h₁,h₂,h₃,h₁₀,h₁₁,h₁₂]; ring
  have h := law (fun t => (t-(hi+lo)/2)^j)
  rw [fourteen, h₀,h₁,h₂,h₃,h₁₀,h₁₁,h₁₂,h₁₃] at h
  simp only [moment, hc]
  linarith only [h]

/-- The fourfold top and bottom ties and the moments of all six middle
slots of the actual Hessian, for every exponent in the construction. -/
theorem fourfold (l : ℕ) (hl : 0 < l) (x : UnitSphere) :
    let s := ordinary (fderiv ℝ (∇ (potential l)) x)
    let v := angle x
    let C := 4*v^3-3*v
    let g := (l:ℝ)⁻¹
    let A := -g*(2-g)*C
    let B := -9*C
    let c := 3*v-3*C
    let D := Real.sqrt (((A-B)/2)^2 + 9*(1-g)^2*(1-C^2))
    Tied s ∧ s 12 = s 13 ∧ LiftData.spread s = cartanRadius v ∧ 0 < cartanRadius v ∧
      ∀ j, moment j s = 4*(-9*v)^j + ((A+B)/2-c+D)^j + ((A+B)/2-c-D)^j := by
  let s := ordinary (fderiv ℝ (∇ (potential l)) x)
  let v := angle x
  let C := 4*v^3-3*v
  let g := (l:ℝ)⁻¹
  let r := cartanRadius v
  let q := (2-g)*C
  let c := 3*v-3*C
  let A := -g*(2-g)*C
  let B := -9*C
  let t := (A+B)/2
  let D := Real.sqrt (((A-B)/2)^2 + 9*(1-g)^2*(1-C^2))
  have hx : ⟪(x:Space), (x:Space)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]
  obtain ⟨u,S,p⟩ := plane x hx
  have hc : cubic x = C := by
    have hr := Real.sin_three_mul (Real.arcsin (cubic x)/3)
    rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0), Real.sin_arcsin (by nlinarith [p.circle])
      (by nlinarith [p.circle])] at hr
    unfold C v angle
    linarith only [hr]
  have pp : Plane x u C S := hc ▸ p
  have hg : 0 ≤ g := by unfold g; positivity
  have hg' : g ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hl)
  have hv : |v| ≤ 1/2 := angle_bound x
  have hv' : v^2 ≤ 1/4 := by nlinarith [(abs_le.mp hv).1, (abs_le.mp hv).2]
  have hr : r^2 = 27*(1-v^2) := Real.sq_sqrt (by linarith)
  have hr' : 9/2 ≤ r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have hd : D^2 = ((A-B)/2)^2 + 9*(1-g)^2*(1-C^2) :=
    Real.sq_sqrt (by have : 0 ≤ 1-C^2 := by nlinarith [pp.circle]
                     positivity)
  have hd' : 0 ≤ D := Real.sqrt_nonneg _
  have lo : c-r ≤ t-D := lower_polar g v r C S D hg hg' hv hr hr' rfl pp.circle hd
  have hi : t+D ≤ c+r := by
    have hi := lower_polar g (-v) r (-C) S D hg hg' (by rwa [abs_neg]) (by rwa [neg_sq])
      hr' (by unfold C; ring) (by rw [neg_sq]; exact pp.circle)
      (by unfold A B at hd; linarith only [hd])
    unfold t A B c
    linarith only [hi]
  have hm : q+c-r ≤ q-6*v-3*C ∧ q-6*v-3*C ≤ q+c+r := by
    unfold c; constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2]
  have law := pp.law l g v r D rfl rfl hr hd
  have hs : Antitone s := (sym_symm _).eigenvalues_antitone dim
  obtain ⟨h₁,h₂,h₃,h₄⟩ := read_slots s (q+c+r) (q+c-r) (q-6*v-3*C) (q+t+D) (q+t-D)
    hs law (by linarith) hm (by constructor <;> linarith) (by constructor <;> linarith)
  refine ⟨h₁,h₂,h₃.trans (by change _ = r; ring), show 0 < r by linarith, fun j => ?_⟩
  rw [h₄, show q-6*v-3*C-((q+c+r)+(q+c-r))/2 = -9*v by unfold c; ring,
    show q+t+D-((q+c+r)+(q+c-r))/2 = t-c+D by ring,
    show q+t-D-((q+c+r)+(q+c-r))/2 = t-c-D by ring]

end CasseseChecks.Cartan
