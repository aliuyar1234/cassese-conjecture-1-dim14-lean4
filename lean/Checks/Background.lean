module

public import Checks.Frames
public import Checks.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combining the scalar and moving-frame calculations. The hypotheses below
    are the line data supplied by the oriented singular value decomposition
    in the paper. No ordering is assumed at times other than the contact. -/

@[expose] public section

open Filter Topology

namespace CasseseChecks

noncomputable def signedBranch (a x y : ℝ) := (1-a/2)*|x|^a + (a/2)*(x*y)*|x|^(a-2)

section Scalar
variable {x y : ℝ → ℝ} {t : ℝ}

private theorem TwiceAt.neg (hx : TwiceAt x t) : TwiceAt (-x) t := by
  refine ⟨hx.1.mono fun _ hs => hs.neg, ?_⟩
  rw [deriv.neg']
  exact hx.2.neg

theorem sum_second (hx : TwiceAt x t) (hy : TwiceAt y t) :
    HasDerivAt (deriv (x+y)) (deriv (deriv x) t + deriv (deriv y) t) t := by
  apply (hx.2.hasDerivAt.add hy.2.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [hx.1, hy.1] with s hs hs' using deriv_add hs hs'

private theorem positive_estimate (a A B : ℝ) (ha : 1 < a) (ha' : a < 2)
    (hx : TwiceAt x t) (hy : TwiceAt y t) (hp : 0 < x t) (hle : y t ≤ x t)
    (hprod : ∀ᶠ s in 𝓝 t, x s * y s = A+B*s) :
    let b := fun s => signedBranch a (x s) (y s)
    TwiceAt b t ∧ sigma a (x t) * (deriv (deriv x) t + deriv (deriv y) t) ≤ deriv (deriv b) t := by
  have hpos := hx.1.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)
  have he : (fun s => signedBranch a (x s) (y s)) =ᶠ[𝓝 t] fun s => branch a (x s) (y s) := by
    filter_upwards [hpos] with s hs
    simp only [signedBranch, abs_of_pos hs, branch]
  have hd := (branch_second a x y t _ _ hp hx.1 hy.1 hx.2.hasDerivAt hy.2.hasDerivAt
    ⟨A, B, hprod⟩).congr_of_eventuallyEq he.deriv
  refine ⟨⟨?_, hd.differentiableAt⟩, ?_⟩
  · filter_upwards [hx.1, hy.1, hpos, eventually_eventually_nhds.mpr he] with s hs hs' hs₀ he'
    have h₁ := hs.rpow_const (p := a) (.inl (ne_of_gt hs₀))
    have h₂ := hs.rpow_const (p := a-2) (.inl (ne_of_gt hs₀))
    exact ((h₁.const_mul (1-a/2)).add (((hs.mul hs').const_mul (a/2)).mul h₂)).congr_of_eventuallyEq he'
  · rw [hd.deriv, sigma_pos_branch a _ ha hp]
    have hxy := sub_nonneg.mpr hle
    have h₁ := sub_pos.mpr ha
    have h₂ := sub_pos.mpr ha'
    exact le_add_of_nonneg_left (by positivity)

theorem scalar_estimate (a A B : ℝ) (ha : 1 < a) (ha' : a < 2)
    (hx : TwiceAt x t) (hy : TwiceAt y t) (hp : x t ≠ 0) (hle : x t * y t ≤ x t * x t)
    (hprod : ∀ᶠ s in 𝓝 t, x s * y s = A+B*s) :
    let b := fun s => signedBranch a (x s) (y s)
    TwiceAt b t ∧ sigma a (x t) * deriv (deriv (x+y)) t ≤ deriv (deriv b) t := by
  rw [(sum_second hx hy).deriv]
  rcases hp.lt_or_gt with hneg | hpos
  · have hn := positive_estimate a A B ha ha' hx.neg hy.neg (neg_pos.mpr hneg)
      (le_of_mul_le_mul_left (by simpa using hle) (neg_pos.mpr hneg)) (by simpa using hprod)
    have he : (fun s => signedBranch a ((-x) s) ((-y) s)) = fun s => signedBranch a (x s) (y s) := by
      simp [signedBranch]
    rw [he, Pi.neg_apply, sigma_odd, show deriv (-x) = -deriv x from deriv.neg',
      show deriv (-y) = -deriv y from deriv.neg', deriv.neg, deriv.neg, ← neg_add, neg_mul_neg] at hn
    exact hn
  · exact positive_estimate a A B ha ha' hx hy hpos (le_of_mul_le_mul_left hle hpos) hprod

end Scalar

theorem selected_bound {x y : ℝ} (h : |y| ≤ |x|) : x*y ≤ x*x := by
  apply (le_abs_self _).trans
  rw [abs_mul, ← sq, ← sq_abs x, sq]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Nonnegative second variation of the sum of the selected branches, for
every smooth family of complementary pairs with common affine product and
affine diagonal entries in the original coordinates. The average divides by
a positive constant. This theorem does not assume the frame curvature formula. -/
theorem complementary_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a t A B : ℝ) (ha : 1 < a) (ha' : a < 2) (x y : ι → ℝ → ℝ)
    (u v : ι → ι → ℝ → ℝ) (hu : Frame u t) (hv : Frame v t)
    (hx : ∀ i, TwiceAt (x i) t) (hy : ∀ i, TwiceAt (y i) t)
    (hprod : ∀ i, ∀ᶠ s in 𝓝 t, x i s * y i s = A+B*s)
    (hp : ∀ i, x i t ≠ 0) (hle : ∀ i, |y i t| ≤ |x i t|)
    (haff : ∀ i, ∃ c d : ℝ, ∀ᶠ s in 𝓝 t,
      (∑ j, u i j s * v i j s * (x j s + y j s)) = c+d*s) :
    0 ≤ deriv (deriv (fun s => ∑ i, signedBranch a (x i s) (y i s))) t := by
  let ξ := fun i => x i + y i
  let b := fun i s => signedBranch a (x i s) (y i s)
  let K := fun i j => deriv (u i j) t
  let L := fun i j => deriv (v i j) t
  let H := fun i j => sigma a (x i t) *
    (((K i j)^2+(L i j)^2)*ξ i t - 2*K i j*L i j*ξ j t)
  have hs (i : ι) := scalar_estimate a A B ha ha' (hx i) (hy i) (hp i) (selected_bound (hle i)) (hprod i)
  have hξ (i : ι) : TwiceAt (ξ i) t :=
    ⟨((hx i).1.and (hy i).1).mono fun _ h => h.1.add h.2,
      (sum_second (hx i) (hy i)).differentiableAt⟩
  have hrow (i : ι) : ∑ j, H i j ≤ deriv (deriv (b i)) t := by
    obtain ⟨c,d,h⟩ := haff i
    have hframe := frame_second i (u i) (v i) ξ c d (hu.reg i) (hv.reg i) hξ
      (hu.initial i) (hv.initial i) (by simpa using hu.orthogonal i i)
      (by simpa using hv.orthogonal i i) h
    unfold H K L
    rw [← Finset.mul_sum, ← hframe]
    exact (hs i).2
  have hpairs (i j : ι) : 0 ≤ H i j + H j i := by
    have h := frame_nonneg a _ _ _ _ (K i j) (L i j) ha ha'
      ((hprod i).self_of_nhds.trans (hprod j).self_of_nhds.symm) (hle i) (hle j)
    dsimp only [H, K, L, ξ, Pi.add_apply]
    rw [hu.skew i j, hv.skew i j]
    dsimp only [K, L] at h
    linarith only [h]
  have hsum : 0 ≤ ∑ i, ∑ j, H i j := by
    have h : 0 ≤ ∑ i, ∑ j, (H i j + H j i) := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hpairs i j
    simp_rw [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm (f := fun i j => H j i)] at h
    linarith only [h]
  have hd : deriv (fun s => ∑ i, b i s) =ᶠ[𝓝 t] fun s => ∑ i, deriv (b i) s := by
    have hd₁ : ∀ᶠ s in 𝓝 t, ∀ i, DifferentiableAt ℝ (b i) s :=
      eventually_all.mpr fun i => (hs i).1.1
    filter_upwards [hd₁] with s h using (HasDerivAt.fun_sum fun i _ => (h i).hasDerivAt).deriv
  have hd₂ : HasDerivAt (fun s => ∑ i, deriv (b i) s) (∑ i, deriv (deriv (b i)) t) t :=
    HasDerivAt.fun_sum fun i _ => (hs i).1.2.hasDerivAt
  change 0 ≤ deriv (deriv (fun s => ∑ i, b i s)) t
  rw [(hd₂.congr_of_eventuallyEq hd).deriv]
  exact hsum.trans (Finset.sum_le_sum fun i _ => hrow i)

end CasseseChecks
