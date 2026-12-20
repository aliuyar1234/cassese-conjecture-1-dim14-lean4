module

public import Checks.Concentration
public import Checks.Seed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The explicit angular integrand in the manuscript. The coordinate is
`v = sin (θ - π/6)`, so `cos (3θ) = 4v³ - 3v`. The measure need not have
any particular angular distribution. -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace CasseseChecks

noncomputable def cartanRadius (v : ℝ) := Real.sqrt (27*(1-v^2))

/-- The four identical normalized middle slots and the two eigenvalues
of the shifted polar block, centered and divided by the half-spread. -/
noncomputable def cartanProfile (v γ : ℝ) :=
  let C := 4*v^3 - 3*v
  let c := 3*v - 3*C
  let a := -γ*(2-γ)*C
  let b := -9*C
  let D := Real.sqrt (((a-b)/2)^2 + 9*(1-γ)^2*(1-C^2))
  let u := -9*v / cartanRadius v
  let x := ((a+b)/2-c+D) / cartanRadius v
  let y := ((a+b)/2-c-D) / cartanRadius v
  ((1/3)^12 + 4*u^24 + x^24 + y^24) ^ ((12:ℝ)⁻¹) - 3/5 + (4*u^2 + x^2 + y^2)/200

private theorem radius_cont : Continuous cartanRadius := by unfold cartanRadius; fun_prop

private theorem profile_cont (z : ℝ × ℝ) (h : |z.1| ≤ 1/2) :
    ContinuousAt (fun w : ℝ × ℝ => cartanProfile w.1 w.2) z := by
  have hr : cartanRadius z.1 ≠ 0 := by
    apply (Real.sqrt_pos_of_pos _).ne'
    nlinarith [(abs_le.mp h).1, (abs_le.mp h).2]
  dsimp only [cartanProfile, cartanRadius]
  fun_prop (disch := first | exact hr | positivity | right; norm_num)

private theorem origin_sign : cartanProfile 0 0 < -(1/5) := by
  have h : ((3:ℝ) / Real.sqrt 27)^2 = 1/3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h' : ((3:ℝ) / Real.sqrt 27)^24 = (1/3)^12 := by rw [← h, ← pow_mul]
  have h₃ : Real.sqrt 9 = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold cartanProfile cartanRadius
  norm_num [h₃, neg_div, h, h']
  rw [Even.neg_pow (by decide : Even 24), h']
  convert cartan_center (1/3) (by norm_num) le_rfl using 1
  ring_nf

/-- Strict angular negativity for the actual profile and powers `14*l`.
For the application `Ω` is the unit sphere, `μ` surface measure and `v`
the scaled middle eigenvalue of the traceless Hermitian input. -/
theorem cartan_negative {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (v : Ω → ℝ) (hv : Continuous v) (hb : ∀ x, |v x| ≤ 1/2)
    (hz : ∃ x, v x = 0) :
    ∀ᶠ l : ℕ in atTop,
      (∫ x, (cartanRadius (v x))^(14*l) * cartanProfile (v x) (l:ℝ)⁻¹ ∂μ) < 0 := by
  let f := fun w : ℝ × ℝ => cartanProfile w.1 w.2
  have hf : ContinuousAt f (0,0) := profile_cont _ (by norm_num)
  have hneg : f (0,0) < -(1/10) := origin_sign.trans (by norm_num)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually (gt_mem_nhds hneg))
  let δ := min (1/2) (ε/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_left _ _
  have hdε : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  have hs : 0 ≤ 27*(1-δ^2) := by nlinarith
  let a := cartanRadius δ
  have ha : a < cartanRadius 0 := Real.sqrt_lt_sqrt hs (by nlinarith)
  let b := (a + cartanRadius 0)/2
  have hab : a < b := by unfold b; linarith
  have hb' : b < cartanRadius 0 := by unfold b; linarith
  let r := cartanRadius ∘ v
  have hr : Continuous r := radius_cont.comp hv
  let V := {x | b < r x}
  have hop : IsOpen V := isOpen_lt continuous_const hr
  obtain ⟨x₀,h₀⟩ := hz
  have hx₀ : x₀ ∈ V := by change b < cartanRadius (v x₀); rwa [h₀]
  have hpos : 0 < μ.real V := ENNReal.toReal_pos (hop.measure_pos μ ⟨x₀,hx₀⟩).ne'
    (measure_ne_top _ _)
  have hcont : ContinuousOn f (Icc (-(1/2):ℝ) (1/2) ×ˢ Icc (0:ℝ) 1) :=
    fun z h => (profile_cont z (abs_le.mpr h.1)).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine angular_negative μ r (fun l x => cartanProfile (v x) (l:ℝ)⁻¹) a b (1/10) (max M 0) V
    (Real.sqrt_nonneg _) hab (by norm_num) (le_max_right _ _) (fun _ => Real.sqrt_nonneg _)
    hop.measurableSet hpos (fun _ hx => le_of_lt hx) ?_ ?_
  · have hl : Tendsto (fun l : ℕ => (l:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [hl.eventually (gt_mem_nhds hd)] with l hl'
    intro x
    have hl₀ : 0 ≤ (l:ℝ)⁻¹ := by positivity
    constructor
    · have hm := hM (v x, (l:ℝ)⁻¹) ⟨abs_le.mp (hb x), hl₀, by dsimp; linarith⟩
      exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
    intro hx
    have hx' := (Real.sqrt_lt_sqrt_iff hs).mp hx
    have hδ : |v x| < δ := by
      rw [← abs_of_pos hd, ← sq_lt_sq]
      linarith only [hx']
    apply le_of_lt (he (v x, (l:ℝ)⁻¹) _)
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hl₀]
    exact max_lt (hδ.trans hdε) (hl'.trans hdε)
  · exact Eventually.of_forall fun l =>
      ((hr.pow _).mul (show Continuous (fun x => cartanProfile (v x) (l:ℝ)⁻¹) from
        continuous_iff_continuousAt.mpr fun x => (profile_cont (v x, (l:ℝ)⁻¹) (hb x)).comp
          (f := fun y => (v y, (l:ℝ)⁻¹)) (hv.prodMk continuous_const).continuousAt)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)

end CasseseChecks
