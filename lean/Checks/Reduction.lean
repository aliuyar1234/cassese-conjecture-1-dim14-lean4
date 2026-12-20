module

public import Checks.Annulus
public import Checks.Cartan
public import Checks.Lines
public import Checks.Local
public import Checks.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Derive a strict cube test from the angular formula independently
of rank-one convexity. The concrete angular formula is proved in `Concrete`. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient NNReal

namespace CasseseChecks

local notation "Id₁₄" => ContinuousLinearMap.id ℝ Space

/-- The symmetries and a strict negative test, with no convexity hypothesis.
The test is defined on the whole space and vanishes outside the open cube. -/
def NegativeTest (p : ℝ) (f : Endomorphism → ℝ) : Prop :=
  1 < p ∧ Continuous f ∧
  (∀ (t : ℝ) (A : Endomorphism), f (t • A) = |t|^p * f A) ∧
  (∀ (U V : Space ≃ₗᵢ[ℝ] Space), LinearMap.det U.toLinearMap = 1 →
    LinearMap.det V.toLinearMap = 1 → ∀ A : Endomorphism,
      f ((U : Endomorphism).comp (A.comp (V : Endomorphism))) = f A) ∧
  ∃ (u : Space → Space) (L : ℝ≥0), LipschitzWith L u ∧
    (∀ x, (¬ ∀ i, x i ∈ Ioo (0:ℝ) 1) → u x = 0) ∧
    (∫ x in {x : Space | ∀ i, x i ∈ Icc (0:ℝ) 1}, f (fderiv ℝ u x)) < 0

def Counterexample (p : ℝ) (f : Endomorphism → ℝ) : Prop :=
  NegativeTest p f ∧
  ∀ A B : Endomorphism, Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1 →
    ConvexOn ℝ univ (fun t : ℝ => f (A + t • B))

local notation "σ" => Measure.toSphere (volume : Measure Space)

private theorem local_expansion {l : ℕ} (L : LiftData l) :
    ∀ᶠ B : Endomorphism in 𝓝 0, B.toLinearMap.IsSymmetric →
       L.profile 7 (signed (Id₁₄ + B)) - 1 = deltaSeven (signed (Id₁₄ + B)) +
         L.τ * L.weight (signed (Id₁₄ + B)) * L.h (ordinary B) := by
  have hsc : Continuous (fun B => signed (Id₁₄ + B)) :=
    signed_continuous.comp (continuous_const.add continuous_id)
  have ht := hsc.tendsto 0
  rw [add_zero, signed_identity] at ht
  filter_upwards [ht.eventually L.profile_seven,
    (continuous_norm.tendsto (0:Endomorphism)).eventually (gt_mem_nhds (by simp : ‖(0:Endomorphism)‖ < 1))]
    with B h hnorm
  intro hB
  rw [h, signed_add_identity B hB (near_identity B hB hnorm.le), L.shift]

-- Use the profile identities instead of unfolding the norm of all fourteen
-- singular values during unification of the two continuity statements.
attribute [local irreducible] LiftData.profile in
/-- From the pointwise angular identity to strict failure on the cube.
Neither the sign of an integral nor the existence of a compact test is an assumption. -/
theorem reduction (u : UnitSphere → ℝ) (hu : Continuous u) (hb : ∀ x, |u x| ≤ 1/2)
    (hz : ∃ x, u x = 0) :
    ∀ᶠ l : ℕ in atTop, ∀ (Φ : Space → ℝ) (L : LiftData l),
      (∀ x ≠ 0, ContDiffAt ℝ 2 Φ x) →
      (∀ r : ℝ, 0 < r → ∀ x, Φ (r • x) = r^(2-(l:ℝ)⁻¹)*Φ x) →
      (∀ x : UnitSphere, L.h (ordinary (fderiv ℝ (∇ Φ) x)) =
        (cartanRadius (u x))^(14*l) * cartanProfile (u x) (l:ℝ)⁻¹) →
      ∀ᶠ p in 𝓝[>] (7:ℝ), NegativeTest p (L.profile p ∘ signed) := by
  filter_upwards [cartan_negative σ u hu hb hz, eventually_gt_atTop (0:ℕ)] with l hraw hl
  intro Φ L hdΦ hΦ hang
  let H := L.h ∘ ordinary
  have hc : Continuous H := L.hc.comp ordinary_continuous
  have h₀ : H 0 = 0 := by
    have hz : ordinary 0 = 0 := by
      simpa only [zero_smul ℝ (A := Endomorphism), zero_smul ℝ (A := Spectrum)] using
        ordinary_smul 0 le_rfl 0
    have h : L.h 1 = 0 := Shape.axis_one ▸ L.vanish 1 (by norm_num)
    rw [show H 0 = L.h (ordinary 0) from rfl, hz, ← L.shift 0]
    simp only [Pi.zero_apply, add_zero]
    exact h
  have hh (t : ℝ) (ht : 0 < t) (A : Endomorphism) : H (t • A) = t^(14*l) * H A := by
    simp only [H, Function.comp_apply, ordinary_smul t ht.le, L.scale t ht]
  simp_rw [← hang] at hraw
  let k := 14*l
  have hk : (l:ℝ)⁻¹ * k = 14 := by
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    unfold k
    push_cast
    field_simp
  obtain ⟨v,hd,hs,hsym,hneg⟩ := cutoff_test H hc h₀ hk hh Φ hdΦ hΦ hraw
  let F := fun p => L.profile p ∘ signed
  have hP : Continuous (Function.uncurry F) :=
    L.profile_cont.comp (continuous_fst.prodMk (signed_continuous.comp continuous_snd))
  have he : ∀ᶠ p in 𝓝[>] (7:ℝ), (∀ (r : ℝ), 0 ≤ r → ∀ A, F p (r • A) = r^p * F p A) ∧
      (∀ x ≠ 0, F p (mirror x) = 1-p/7) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    change 7 < p at hp
    constructor
    · intro r hr A
      simp only [F, Function.comp_apply, signed_smul, abs_of_nonneg hr, L.profile_scale p hp.le r hr]
    · intro x hx
      simp only [F, Function.comp_apply, signed_mirror x hx]
      exact L.profile_mirror p hp.le
  have hi (p : ℝ) : F p Id₁₄ = 1 := by
    simp only [F, Function.comp_apply, signed_identity]
    exact L.profile_one p
  let W := fun B => L.weight (signed (Id₁₄ + B))
  have hw : Continuous W := L.weight_cont.comp (signed_continuous.comp (continuous_const.add continuous_id))
  have hw₀ : W 0 = 1 := by unfold W; rw [add_zero, signed_identity]; exact L.weight_one
  have hu := local_to_cube (fun S : slots => project S) (fun _ => (slots.card : ℝ)⁻¹)
    v hd hs H W hc hw h₀ hw₀ hneg L.τ L.hτ k F hP hi he
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp (local_expansion L)
  obtain ⟨K,_,hD⟩ := ((hs.fderiv ℝ).isCompact_range
    (hd.continuous_fderiv one_ne_zero)).isBounded.exists_pos_norm_lt
  have hlim : Tendsto (fun t : ℝ => ‖t‖ * K) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => ‖t‖ * K) := by fun_prop
    simpa using h.tendsto 0
  have htest := hu (by
    filter_upwards [self_mem_nhdsWithin,
      (hlim.eventually (gt_mem_nhds (lt_min hε one_pos))).filter_mono nhdsWithin_le_nhds]
      with t ht htx
    intro x
    have hsmall : ‖t • fderiv ℝ v x‖ < min ε 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hD _ (mem_range_self x)).le (norm_nonneg t)).trans_lt htx
    have hsym' : (t • fderiv ℝ v x).toLinearMap.IsSymmetric := (hsym x).smul (by simp)
    have h := hb _ (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (lt_min_iff.mp hsmall).1))
      hsym'
    rw [seven_identity _ hsym' (lt_min_iff.mp hsmall).2.le, ordinary_smul t (le_of_lt ht),
      L.scale t ht] at h
    simp_rw [ContinuousLinearMap.comp_smul] at h
    refine h.trans ?_
    congr 1
    simp only [W, H, Function.comp_apply, k]
    ring)
  filter_upwards [self_mem_nhdsWithin, htest] with p hp htest'
  change 7 < p at hp
  have hf : Continuous (F p) := hP.comp (continuous_const.prodMk continuous_id)
  refine ⟨lt_trans (by norm_num : (1:ℝ) < 7) hp, hf, ?_, ?_, htest'⟩
  · intro t A
    simp only [Function.comp_apply, signed_smul, L.profile_scale p hp.le _ (abs_nonneg t)]
  · intro U V hU hV A
    simp only [Function.comp_apply, signed_rotations U V hU hV]

end CasseseChecks
