module

public import Checks.SingularJets
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

/-! For a homogeneous profile only a scalar test in the normalized open
chamber remains. The Hessian of the support is taken before normalization. -/

@[expose] public section

open Filter Topology Matrix

namespace CasseseChecks

noncomputable def variation (s : Spectrum) (g : Spectrum → ℝ) (u v : Spectrum) :=
  fderiv ℝ (fderiv ℝ g) s (u*v) (u*v) +
    fderiv ℝ g s (SVD.acceleration s (vecMulVec u v))

def SpectralTest (F : Spectrum → ℝ) (s : Spectrum) : Prop :=
  ∃ g : Spectrum → ℝ, g s = F s ∧ (∀ᶠ y in 𝓝 s, g y ≤ F y) ∧
    ContDiffAt ℝ 2 g s ∧ ∀ u v : Spectrum, 0 ≤ variation s g u v

theorem variation_chain {d : ℝ → Spectrum} {g : Spectrum → ℝ} {t : ℝ} {u v : Spectrum}
    (hc : ContDiffAt ℝ 2 d t) (hd : HasDerivAt d (u*v) t)
    (hd' : HasDerivAt (deriv d) (SVD.acceleration (d t) (vecMulVec u v)) t)
    (hg : ContDiffAt ℝ 2 g (d t)) :
    HasDerivAt (deriv (g ∘ d)) (variation (d t) g u v) t := by
  have hD := (hg.fderiv_right (m := 1) (by decide)).differentiableAt_one.hasFDerivAt
  have h := (hD.comp_hasDerivAt t hd).clm_apply hd'
  rw [hd.deriv] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hc.eventually (by simp), hc.continuousAt.tendsto.eventually
    (hg.eventually (by simp))] with r hr hgr
  exact ((hgr.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r
    (hr.differentiableAt (by decide)).hasDerivAt).deriv

theorem SpectralTest.line {F : Spectrum → ℝ} (A B : Endomorphism) (t : ℝ)
    (ha : Simple (A + t • B)) (hb : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1)
    (ht : SpectralTest F (signed (A + t • B))) :
    LowerTestAt (fun r : ℝ => F (signed (A + r • B))) t := by
  let d := fun r : ℝ => signed (A + r • B)
  obtain ⟨hc,u,v,hd,hd'⟩ := SVD.singular_jets A B t ha hb
  change SpectralTest F (d t) at ht
  obtain ⟨g,he,hle,hg,hpos⟩ := ht
  exact ⟨g ∘ d, variation (d t) g u v, he, hc.continuousAt.tendsto.eventually hle,
    ((hg.comp t hc).eventually (by simp)).mono (fun _ h => h.differentiableAt (by decide)),
    variation_chain hc hd hd' hg, hpos u v⟩

private theorem scale_simple (A : Endomorphism) (ha : Simple A) (r : ℝ) (hr : 0 < r) :
    Simple (r • A) := by
  have h (i : Fin 14) : |signed (r • A) i| = (r • A).toLinearMap.singularValues i := by
    unfold signed
    split <;> simp only [abs_neg, abs_of_nonneg ((r • A).toLinearMap.singularValues_nonneg _)]
  intro i j he
  change (r • A).toLinearMap.singularValues i = (r • A).toLinearMap.singularValues j at he
  rw [← h, ← h, signed_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    abs_mul, abs_mul, abs_abs] at he
  exact ha.chamber.1.injective (mul_left_cancel₀ (abs_pos.mpr hr.ne').ne' he)

/-- Normalization scales the *entire* line by a constant fixed at contact. -/
theorem convex_of_spectral_tests {F : Spectrum → ℝ} {p : ℝ}
    (hc : Continuous (F ∘ signed)) (hf : ∀ r : ℝ, 0 ≤ r → ∀ s, F (r • s) = r^p * F s)
    (ht : ∀ s, Chamber s → s 0 = 1 → SpectralTest F s) (X B : Endomorphism)
    (hb : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1) :
    ConvexOn ℝ Set.univ (fun t : ℝ => F (signed (X + t • B))) := by
  refine convex_on_all_lines _ hc B ?_ X
  refine Dense.mono ?_ (simple_lines B hb)
  intro A hA t
  let r := (signed (A + t • B) 0)⁻¹
  have hp := (hA t).chamber.2 0 (by decide)
  have hr : 0 < r := inv_pos.mpr hp
  have he (u : ℝ) : r • A + u • r • B = r • (A + u • B) := by
    rw [smul_add, smul_comm u r]
  have ha : Simple (r • A + t • r • B) := by rw [he]; exact scale_simple _ (hA t) r hr
  have hb' : Module.finrank ℝ (LinearMap.range (r • B).toLinearMap) = 1 := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.range_smul _ r hr.ne', hb]
  have h₀ : signed (r • A + t • r • B) 0 = 1 := by
    rw [he, signed_smul, abs_of_pos hr, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  have h := (ht _ ha.chamber h₀).line _ _ _ ha hb'
  simp_rw [he, signed_smul, abs_of_pos hr, hf r hr.le] at h
  obtain ⟨g,a,hg,hle,hd,hd',hpos⟩ := h
  have hpow : 0 < r^p := by positivity
  refine ⟨fun u => (r^p)⁻¹ * g u, (r^p)⁻¹ * a, ?_, ?_,
    hd.mono (fun _ h => h.const_mul _), ?_, mul_nonneg (by positivity) hpos⟩
  · simp only [hg, inv_mul_cancel_left₀ hpow.ne', Function.comp_apply]
  · filter_upwards [hle] with u hu using (inv_mul_le_iff₀ hpow).mpr hu
  · apply (hd'.const_mul (r^p)⁻¹).congr_of_eventuallyEq
    filter_upwards [hd] with u hu using (hu.hasDerivAt.const_mul _).deriv

end CasseseChecks
