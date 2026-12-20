module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Second variation of an affine matrix in moving left and right frames.
    We use one row each of the two orthogonal frames. -/

@[expose] public section

open Filter Topology

namespace CasseseChecks

def TwiceAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t

section Product
variable {f g : ℝ → ℝ} {t : ℝ}

theorem second_mul (hf : TwiceAt f t) (hg : TwiceAt g t) :
    HasDerivAt (deriv (f*g)) (deriv (deriv f) t * g t + 2 * deriv f t * deriv g t +
      f t * deriv (deriv g) t) t := by
  have h₁ := hf.2.hasDerivAt.mul hg.1.self_of_nhds.hasDerivAt
  have h₂ := hf.1.self_of_nhds.hasDerivAt.mul hg.2.hasDerivAt
  refine ((h₁.add h₂).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [hf.1, hg.1] with s hs hs' using deriv_mul hs hs'

private theorem TwiceAt.mul (hf : TwiceAt f t) (hg : TwiceAt g t) : TwiceAt (f*g) t :=
  ⟨(hf.1.and hg.1).mono fun _ h => h.1.mul h.2, (second_mul hf hg).differentiableAt⟩

end Product

variable {ι : Type*} [Fintype ι] {t : ℝ}

private theorem affine_sum (f : ι → ℝ → ℝ) (hf : ∀ j, TwiceAt (f j) t) (a b : ℝ)
    (he : ∀ᶠ s in 𝓝 t, (∑ j, f j s) = a + b*s) :
    (∑ j, deriv (f j) t) = b ∧ (∑ j, deriv (deriv (f j)) t) = 0 := by
  have h : (fun s => ∑ j, deriv (f j) s) =ᶠ[𝓝 t] fun _ => b := by
    have hdiff : ∀ᶠ s in 𝓝 t, ∀ j, DifferentiableAt ℝ (f j) s :=
      eventually_all.mpr fun j => (hf j).1
    filter_upwards [hdiff, eventually_eventually_nhds.mpr he] with s hs hs'
    have hd : HasDerivAt (fun r => ∑ j, f j r) (∑ j, deriv (f j) s) s :=
      HasDerivAt.fun_sum fun j _ => (hs j).hasDerivAt
    have ha := ((hasDerivAt_const s a).add ((hasDerivAt_id' s).const_mul b))
    simpa using hd.unique (ha.congr_of_eventuallyEq hs')
  have hd : HasDerivAt (fun r => ∑ j, deriv (f j) r) (∑ j, deriv (deriv (f j)) t) t :=
    HasDerivAt.fun_sum fun j _ => (hf j).2.hasDerivAt
  exact ⟨h.self_of_nhds, hd.unique ((hasDerivAt_const t b).congr_of_eventuallyEq h)⟩

variable [DecidableEq ι]

/-- A smooth orthogonal frame equal to the identity at `t`. -/
structure Frame (u : ι → ι → ℝ → ℝ) (t : ℝ) : Prop where
  reg : ∀ i j, TwiceAt (u i j) t
  initial : ∀ i j, u i j t = if j = i then 1 else 0
  orthogonal : ∀ i j, ∀ᶠ s in 𝓝 t, (∑ k, u i k s * u j k s) = if j = i then 1 else 0

theorem Frame.skew {u : ι → ι → ℝ → ℝ} (hu : Frame u t) (i j : ι) :
    deriv (u j i) t = -deriv (u i j) t := by
  have h := (affine_sum (fun k => u i k * u j k)
    (fun k => (hu.reg i k).mul (hu.reg j k)) (if j = i then 1 else 0) 0
    (by simpa using hu.orthogonal i j)).1
  have hprod (k : ι) := deriv_mul (hu.reg i k).1.self_of_nhds (hu.reg j k).1.self_of_nhds
  simp_rw [hprod, hu.initial] at h
  simp only [Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  linarith

private theorem unit_row (i : ι) (u : ι → ℝ → ℝ) (hu : ∀ j, TwiceAt (u j) t)
    (hu₀ : ∀ j, u j t = if j = i then 1 else 0)
    (hunit : ∀ᶠ s in 𝓝 t, (∑ j, u j s * u j s) = 1) :
    deriv (u i) t = 0 ∧ deriv (deriv (u i)) t = -∑ j, (deriv (u j) t)^2 := by
  obtain ⟨h₁,h₂⟩ := affine_sum (fun j => u j * u j) (fun j => (hu j).mul (hu j)) 1 0
    (by simpa using hunit)
  have hfirst (j : ι) : deriv (u j * u j) t = if j = i then 2*deriv (u i) t else 0 := by
    rw [deriv_mul (hu j).1.self_of_nhds (hu j).1.self_of_nhds, hu₀]
    split
    · subst j; ring
    · ring
  have hsecond (j : ι) : deriv (deriv (u j * u j)) t =
      (if j = i then 2*deriv (deriv (u i)) t else 0) + 2*(deriv (u j) t)^2 := by
    rw [(second_mul (hu j) (hu j)).deriv, hu₀]
    split
    · subst j; ring
    · ring
  simp_rw [hfirst] at h₁
  simp_rw [hsecond] at h₂
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum] at h₁ h₂
  constructor <;> linarith

/-- If the diagonal entry of `U diag(ξ) Vᵀ` is affine and the two frame rows
are unit vectors starting at the same coordinate vector, then `ξᵢ''` has the
following exact expression. This works with signed, repeated or zero `ξⱼ`. -/
theorem frame_second (i : ι) (u v ξ : ι → ℝ → ℝ) (a b : ℝ)
    (hu : ∀ j, TwiceAt (u j) t) (hv : ∀ j, TwiceAt (v j) t) (hξ : ∀ j, TwiceAt (ξ j) t)
    (hu₀ : ∀ j, u j t = if j = i then 1 else 0) (hv₀ : ∀ j, v j t = if j = i then 1 else 0)
    (hU : ∀ᶠ s in 𝓝 t, (∑ j, u j s * u j s) = 1)
    (hV : ∀ᶠ s in 𝓝 t, (∑ j, v j s * v j s) = 1)
    (ha : ∀ᶠ s in 𝓝 t, (∑ j, u j s * v j s * ξ j s) = a + b*s) :
    deriv (deriv (ξ i)) t = ∑ j, (((deriv (u j) t)^2 + (deriv (v j) t)^2)*ξ i t -
      2*deriv (u j) t*deriv (v j) t*ξ j t) := by
  obtain ⟨hud, hu₂⟩ := unit_row i u hu hu₀ hU
  obtain ⟨hvd, hv₂⟩ := unit_row i v hv hv₀ hV
  have h := (affine_sum (fun j => u j * v j * ξ j)
    (fun j => ((hu j).mul (hv j)).mul (hξ j)) a b ha).2
  have hd (j : ι) : deriv (deriv (u j * v j * ξ j)) t =
      (if j = i then (deriv (deriv (u i)) t + deriv (deriv (v i)) t)*ξ i t +
        deriv (deriv (ξ i)) t else 0) + 2*deriv (u j) t*deriv (v j) t*ξ j t := by
    rw [(second_mul ((hu j).mul (hv j)) (hξ j)).deriv, (second_mul (hu j) (hv j)).deriv,
      deriv_mul (hu j).1.self_of_nhds (hv j).1.self_of_nhds, Pi.mul_apply, hu₀, hv₀]
    split
    · subst j; rw [hud, hvd]; ring
    · ring
  simp_rw [hd] at h
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), hu₂, hv₂] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
  linarith only [h]

end CasseseChecks
