module

public import Checks.Boundary
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Positivity

/-! The null integral at the identity and the choice of the two small parameters.
We use change of variables, so that the test need only be C¹. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace CasseseChecks

local notation "Id₁₄" => ContinuousLinearMap.id ℝ Space

private theorem preserves_support (v : Space → Space) {K : ℝ≥0} (hv : LipschitzWith K v)
    (t : ℝ) (ht : ‖t‖₊ * K < 1) :
    let Φ := fun x => x + t • v x
    Function.Injective Φ ∧ Φ '' tsupport v = tsupport v := by
  let Φ := fun x => x + t • v x
  have hc (y : Space) : ContractingWith (‖t‖₊ * K) (fun x => y - t • v x) := by
    refine ⟨ht, ?_⟩
    simpa using (LipschitzWith.const y).sub ((lipschitzWith_smul t).comp hv)
  have he (x y : Space) : Function.IsFixedPt (fun z => y - t • v z) x ↔ Φ x = y :=
    sub_eq_iff_eq_add.trans eq_comm
  have hinj : Function.Injective Φ := fun x y h =>
    (hc (Φ y)).fixedPoint_unique' ((he x _).mpr h) ((he y _).mpr rfl)
  have hoff (x : Space) (hx : x ∉ tsupport v) : Φ x = x := by
    simp [Φ, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨hinj, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra h
    exact h (show Φ x ∈ tsupport v by rw [show Φ x = x from hinj (hoff (Φ x) h)]; exact hx)
  · intro hy
    let x := ContractingWith.fixedPoint _ (hc y)
    have hxy : Φ x = y := (he x y).mp (hc y).fixedPoint_isFixedPt
    refine ⟨x, ?_, hxy⟩
    by_contra hx
    exact hx ((hxy.symm.trans (hoff x hx)) ▸ hy)

/-- Cancellation for any compactly supported vector field, for small amplitudes
of either sign. Positivity of the Jacobian and injectivity are proved here. -/
theorem determinant_cancellation (v : Space → Space) (hd : ContDiff ℝ 1 v)
    (hs : HasCompactSupport v) :
    ∀ᶠ t in 𝓝 (0:ℝ), Integrable (fun x => (Id₁₄ + t • fderiv ℝ v x).det - 1) ∧
      (∫ x, (Id₁₄ + t • fderiv ℝ v x).det - 1) = 0 := by
  have hdv := hd.continuous_fderiv one_ne_zero
  obtain ⟨K,hK,hD⟩ := ((hs.fderiv ℝ).isCompact_range hdv).isBounded.exists_pos_norm_lt
  have hv : LipschitzWith ⟨K,hK.le⟩ v :=
    lipschitzWith_of_nnNorm_fderiv_le (hd.differentiable one_ne_zero) fun x =>
      NNReal.coe_le_coe.mp (hD _ (mem_range_self x)).le
  have hI : (Id₁₄).det = 1 := LinearMap.det_id
  have hdet : Continuous (fun A : Endomorphism => A.det) := ContinuousLinearMap.continuous_det
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp
    (hdet.continuousAt.eventually (lt_mem_nhds (show 0 < (Id₁₄).det by rw [hI]; exact one_pos)))
  have hlim : Tendsto (fun t : ℝ => ‖t‖ * K) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => ‖t‖ * K) := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [hlim.eventually (gt_mem_nhds hε), hlim.eventually (gt_mem_nhds one_pos)]
    with t ht ht'
  obtain ⟨hinj,himage⟩ := preserves_support v hv t (NNReal.coe_lt_coe.mp ht')
  let J := fun x => (Id₁₄ + t • fderiv ℝ v x).det
  have hj (x : Space) : 0 < J x := by
    apply he
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hD _ (mem_range_self x)).le (norm_nonneg t)).trans_lt ht
  have hc : Continuous J := hdet.comp (continuous_const.add (hdv.const_smul t))
  have hoff (x : Space) (hx : x ∉ tsupport v) : J x - 1 = 0 := by
    unfold J
    rw [fderiv_of_notMem_tsupport ℝ hx, smul_zero (A := Endomorphism) t, add_zero, hI, sub_self]
  have hder (x : Space) : HasFDerivAt (fun y => y + t • v y) (Id₁₄ + t • fderiv ℝ v x) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).fun_add
      (((hd.differentiable one_ne_zero) x).hasFDerivAt.fun_const_smul t)
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume hs.isCompact.measurableSet
    (fun x _ => (hder x).hasFDerivWithinAt) hinj.injOn (fun _ => (1:ℝ))
  simp only [himage, smul_eq_mul, mul_one] at hcv
  change (∫ _x in tsupport v, (1:ℝ)) = ∫ x in tsupport v, |J x| at hcv
  simp_rw [fun x => abs_of_pos (hj x)] at hcv
  change Integrable (fun x => J x - 1) ∧ (∫ x, J x - 1) = 0
  refine ⟨(hc.sub continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.intro' hs.isCompact hs.isCompact.isClosed hoff), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    integral_sub (hc.continuousOn.integrableOn_compact hs.isCompact)
      (integrableOn_const hs.isCompact.measure_ne_top), hcv, sub_self]

/-- With `P i` the coordinate projection onto a subset of seven axes, the
determinant in this sum is the corresponding principal minor of `I + t Dv`.
The cancellation holds for arbitrary linear maps and real coefficients. -/
theorem projected_cancellation {ι : Type*} [Fintype ι] (P : ι → Endomorphism) (c : ι → ℝ)
    (v : Space → Space) (hd : ContDiff ℝ 1 v) (hs : HasCompactSupport v) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let G := fun x => ∑ i, c i * ((Id₁₄ + t • (P i).comp (fderiv ℝ v x)).det - 1)
      Integrable G ∧ (∫ x, G x) = 0 := by
  let g := fun t i x => c i * ((Id₁₄ + (t:ℝ) • (P i).comp (fderiv ℝ v x)).det - 1)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Integrable (g t i) ∧ (∫ x, g t i x) = 0 := by
    apply eventually_all.mpr
    intro i
    have hder (x : Space) : fderiv ℝ (P i ∘ v) x = (P i).comp (fderiv ℝ v x) :=
      ((P i).comp_hasFDerivAt ((hd.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h := determinant_cancellation (P i ∘ v) ((P i).contDiff.comp hd)
      (hs.comp_left (P i).map_zero)
    simp_rw [hder] at h
    filter_upwards [h] with t ht
    exact ⟨ht.1.const_mul _, by unfold g; rw [integral_const_mul, ht.2, mul_zero]⟩
  filter_upwards [he] with t ht
  have hi := fun i (_ : i ∈ Finset.univ) => (ht i).1
  change Integrable (fun x => ∑ i, g t i x) ∧ (∫ x, ∑ i, g t i x) = 0
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun i _ => (ht i).2

/-- The local expansion at degree seven, a strict seed test and the endpoint
identities suffice. The order of selection is first `t`, then `p`, then the
truncation radius. No rate of continuity in the degree is required. -/
theorem local_to_cube {ι : Type*} [Fintype ι] (P : ι → Endomorphism) (c : ι → ℝ)
    (v : Space → Space) (hd : ContDiff ℝ 1 v) (hs : HasCompactSupport v)
    (H W : Endomorphism → ℝ) (hc : Continuous H) (hw : Continuous W)
    (h₀ : H 0 = 0) (hw₀ : W 0 = 1) (hneg : (∫ x, H (fderiv ℝ v x)) < 0)
    (τ : ℝ) (hτ : 0 < τ) (k : ℕ) (F : ℝ → Endomorphism → ℝ)
    (hF : Continuous (Function.uncurry F)) (hi : ∀ p, F p Id₁₄ = 1)
    (hend : ∀ᶠ p in 𝓝[>] (7:ℝ), (∀ (r : ℝ), 0 ≤ r → ∀ A, F p (r • A) = r^p * F p A) ∧
      (∀ x ≠ 0, F p (mirror x) = 1-p/7))
    (hprofile : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x,
      F 7 (Id₁₄ + t • fderiv ℝ v x) - 1 =
        (∑ i, c i * ((Id₁₄ + t • (P i).comp (fderiv ℝ v x)).det - 1)) +
        τ * t^k * (W (t • fderiv ℝ v x) * H (fderiv ℝ v x))) :
    ∀ᶠ p in 𝓝[>] (7:ℝ), ∃ (u : Space → Space) (L : ℝ≥0), LipschitzWith L u ∧
      (∀ x, (¬ ∀ i, x i ∈ Ioo (0:ℝ) 1) → u x = 0) ∧
      (∫ x in {x : Space | ∀ i, x i ∈ Icc (0:ℝ) 1}, F p (fderiv ℝ u x)) < 0 := by
  have hdv := hd.continuous_fderiv one_ne_zero
  let g := fun (t : ℝ) x => W (t • fderiv ℝ v x) * H (fderiv ℝ v x)
  have hgc : Continuous (Function.uncurry g) :=
    (hw.comp (continuous_fst.smul (hdv.comp continuous_snd))).mul (hc.comp (hdv.comp continuous_snd))
  have off (t : ℝ) (x : Space) (hx : x ∉ tsupport v) : g t x = 0 := by
    unfold g
    rw [fderiv_of_notMem_tsupport ℝ hx, h₀, mul_zero]
  have hcont : Continuous (fun t => ∫ x, g t x) := continuousOn_univ.mp
    (continuousOn_integral_of_compact_support hs.isCompact hgc.continuousOn (fun t x _ => off t x))
  have hgneg : (∫ x, g 0 x) < 0 := by
    simpa only [g, zero_smul ℝ (A := Endomorphism), hw₀, one_mul] using hneg
  have hsmall := (hcont.tendsto 0).eventually (gt_mem_nhds hgneg)
  have hex : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ (∫ x, F 7 (Id₁₄ + t • fderiv ℝ v x) - 1) < 0 := by
    filter_upwards [self_mem_nhdsWithin, hprofile, hsmall.filter_mono nhdsWithin_le_nhds,
      (projected_cancellation P c v hd hs).filter_mono nhdsWithin_le_nhds] with t ht he hneg' hG
    have hgi : Integrable (g t) :=
      (hgc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro' hs.isCompact hs.isCompact.isClosed (off t))
    refine ⟨ht, ?_⟩
    simp_rw [he]
    rw [integral_add hG.1 (hgi.const_mul (τ * t^k)), hG.2, zero_add, integral_const_mul]
    exact mul_neg_of_pos_of_neg (mul_pos hτ (pow_pos ht k)) hneg'
  obtain ⟨t,_,ht⟩ := hex.exists
  let J := fun (p : ℝ) x => F p (Id₁₄ + t • fderiv ℝ v x) - 1
  have hJ : Continuous (Function.uncurry J) :=
    (hF.comp (continuous_fst.prodMk (continuous_const.add
      ((hdv.comp continuous_snd).const_smul t)))).sub continuous_const
  have hlim : Continuous (fun p => ∫ x, J p x) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support hs.isCompact hJ.continuousOn
    intro p x _ hx
    unfold J
    rw [fderiv_of_notMem_tsupport ℝ hx, smul_zero (A := Endomorphism) t, add_zero, hi, sub_self]
  filter_upwards [self_mem_nhdsWithin, hend,
    ((hlim.tendsto 7).eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds] with p hp he hlt
  apply zero_boundary_transfer p hp (F p) (hF.comp (continuous_const.prodMk continuous_id))
    he.1 (hi p) he.2 (t • v) (hd.const_smul t) (hs.comp_left (g := fun x => t • x) (smul_zero t))
  simp_rw [fderiv_const_smul_field, Pi.smul_apply]
  exact hlt

end CasseseChecks
