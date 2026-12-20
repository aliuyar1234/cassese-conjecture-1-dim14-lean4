module

public import Checks.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change back to the original scalar coordinates and the weights in `Control`. -/

@[expose] public section

open Filter Finset Topology

namespace CasseseChecks.Seed

open Jet LiftData

variable {s : Spectrum} {f : Scalar}

theorem pull_smooth (s : Spectrum) : ContDiff ℝ 2 (pull s) := by unfold pull; fun_prop

private theorem pull_apply (s y : Spectrum) (i : Fin 14) :
    fderiv ℝ (pull s) y (basis i) = (factor (ratio s) i / spread s) • basis i := by
  have he : pull s = fun z j => (factor (ratio s) j / spread s) * (z j-mid s) := by
    ext; unfold pull; ring
  rw [he,(hasFDerivAt_pi.mpr (fun j => ((hasFDerivAt_apply (𝕜 := ℝ) j y).sub_const
    (mid s)).const_mul (factor (ratio s) j / spread s))).fderiv]
  ext j
  by_cases hij : j = i <;> simp [basis,hij]

private theorem composed_first {y : Spectrum} (h : DifferentiableAt ℝ f (pull s y)) (i : Fin 14) :
    first y (f ∘ pull s) i = factor (ratio s) i / spread s * first (pull s y) f i := by
  change lin _ _ (basis i) = _
  rw [lin,fderiv_comp _ h ((pull_smooth s).differentiable (by decide) y),
    ContinuousLinearMap.comp_apply,pull_apply,map_smul,smul_eq_mul]; rfl

private theorem composed_second (h : ContDiffAt ℝ 2 f (node s).2) (i j : Fin 14) :
    second s (f ∘ pull s) i j = factor (ratio s) i / spread s * (factor (ratio s) j / spread s) *
      second (node s).2 f i j := by
  have hp := (pull_smooth s).contDiffAt (x := s)
  have he : (fun y => first y (f ∘ pull s) j) =ᶠ[𝓝 s]
      fun y => (factor (ratio s) j / spread s) * first (pull s y) f j := by
    filter_upwards [hp.continuousAt.tendsto.eventually (h.eventually (by simp))] with y hy
    exact composed_first (hy.differentiableAt (by decide)) j
  have hd := first_diff h j
  rw [← first_first (h.comp s hp),first,he.fderiv_eq]
  refine (lin_scale (hd.comp s (hp.differentiableAt (by decide))) _ (basis i)).trans ?_
  change _ * first s ((fun y => first y f j) ∘ pull s) i = _
  rw [composed_first (s := s) hd]
  change _ * (_ * first (node s).2 (fun y => first y f j) i) = _
  rw [first_first h]
  ring

theorem change_first (h : ContDiffAt ℝ 2 f (node s).2) (B : ℝ) (i : Fin 14) :
    first s (fun y => B*f (pull s y)) i = B * (factor (ratio s) i / spread s) * first (node s).2 f i := by
  have hd := h.differentiableAt (by decide)
  refine (lin_scale (hd.comp s ((pull_smooth s).differentiable (by decide) s)) _ (basis i)).trans ?_
  exact (congrArg (B * ·) (composed_first hd i)).trans (mul_assoc ..).symm

theorem change_second (h : ContDiffAt ℝ 2 f (node s).2) (B : ℝ) (i j : Fin 14) :
    second s (fun y => B*f (pull s y)) i j =
      B/spread s^2 * factor (ratio s) i * factor (ratio s) j * second (node s).2 f i j := by
  refine (bil_scale (h.comp s (pull_smooth s).contDiffAt) B (basis i) (basis j)).trans ?_
  change B * second s (f ∘ pull s) i j = _
  rw [composed_second h]; ring

theorem change_quot (hs : Site s) (h : ContDiffAt ℝ 2 f (node s).2) (B : ℝ) (i j : Fin 14) :
    minus s (fun y => B*f (pull s y)) i j =
      B/spread s^2 * factor (ratio s) i * factor (ratio s) j * quot (node s) f i j := by
  by_cases he : i = j
  · subst i; simp [minus,quot_diag]
  have hi := (hs.factors i).1
  have hj := (hs.factors j).1
  have hr := hs.pos
  have hn := sub_ne_zero.mpr (hs.chamber.sorted.injective.ne he)
  rw [minus,change_first h,change_first h,quot,jump,Site.separate]
  change _ = _ * ((factor (ratio s) i * _ - factor (ratio s) j * _) / _)
  field_simp

theorem change_curv (hs : Site s) (h : ContDiffAt ℝ 2 f (node s).2) (B : ℝ) (w : Spectrum) :
    form (coeff s (fun y => B*f (pull s y))) w =
      B/spread s^2 * testForm (node s) f (fun i => factor (ratio s) i * w i) := by
  rw [testForm,← form_bil,← form_add]
  simp only [form,coeff,change_second h,change_quot hs h,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Site.small (hs : Site s) {l : ℕ} (hl : 0 < l) :
    unitSize l s / spread s ^ 2 ≤ width s ^ 2 := by
  have hr := hs.pos
  have ht := hs.ht
  have hrw := hs.cap.range_spread.1
  have hu := hs.cap.width_bounds.2
  have hq : height s ≤ 2 := by
    apply hs.sizes.2.1.trans
    rw [down,hs.cap.top]; linarith only [(abs_le.mp (hs.cap.bound 13)).1]
  have hlow : spread s ^ 9 ≤ spread s := pow_le_of_le_one hr.le (by linarith) (by decide)
  have h₁ : spread s ^ 13 * height s ≤ spread s ^ 4 := by
    rw [show 13 = 4+9 from rfl, pow_add,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul hlow hq ht.le hr.le).trans
      (by linarith))
  have h₂ := pow_le_pow_of_le_one hr.le (show spread s ≤ 1 by linarith) (show 0 ≤ 4 by decide)
  rw [pow_zero] at h₂
  refine (div_le_iff₀ (by positivity : 0 < spread s ^ 2)).mpr ?_
  refine (pow_le_of_le_one (by positivity) (h₁.trans h₂) hl.ne').trans (h₁.trans ?_)
  rw [show 4 = 2+2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (by linarith) _) (by positivity)

theorem Model.control {l : ℕ} (hl : 0 < l) (hs : Site s) {C a : ℝ}
    (hC : 0 < C) (ha : 0 < a) (ha' : a ≤ 1) (m : Model l s C a f) :
    ∃ A g, Control s (576*C/a) A g ∧ g s = f s ∧ (∀ᶠ y in 𝓝 s, g y ≤ f y) := by
  obtain ⟨g,hg,hc⟩ := m
  let B := unitSize l s
  let M := B/spread s^2
  have hB : 0 < B := hs.size_pos _
  have hr := hs.pos
  have hM : 0 < M := by unfold M; positivity
  have hW := hs.chamber.width_pos
  have hrw : spread s ≤ width s := by linarith only [hs.cap.range_spread.1,hr]
  have he : 576*C/a*(a*M/64) = 9*C*M := by field_simp; ring
  have hu (i j : Fin 14) : M * factor (ratio s) i * factor (ratio s) j * C ≤ 9*C*M := by
    have hi := (hs.factors i).1
    linarith only [mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (mul_nonneg hM.le hi.le) (hs.factors j).2.1).trans
        (mul_le_of_le_one_right hM.le (hs.factors i).2.1)) hC.le, mul_pos hC hM]
  refine ⟨a*M/64,fun y => B*g (pull s y),?_,hc.value,hc.under⟩
  refine ⟨contDiffAt_const.mul (hg.smooth.comp s (pull_smooth s).contDiffAt),
    ⟨by positivity,?_⟩,?_,fun i => ?_,fun i j _ => ?_,fun i j _ => ?_,fun w hw => ?_⟩
  · exact le_trans (by linarith only [hM,mul_le_of_le_one_left hM.le ha'] : a*M/64 ≤ M)
      (hs.small hl)
  · rw [he,abs_mul,abs_of_pos hB]
    refine (mul_le_mul_of_nonneg_left hg.val hB.le).trans ?_
    have hm : M * spread s^2 = B := div_mul_cancel₀ _ (by positivity)
    linarith only [congrArg (· * C) hm, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrw 2)
      (show 0 ≤ C*M by positivity),show 0 ≤ C*M*width s^2 by positivity]
  · have hi := (hs.factors i).1
    rw [he,change_first hg.smooth,abs_mul,abs_of_pos (by positivity : 0 < B * (_ / spread s))]
    refine (mul_le_mul_of_nonneg_left (hg.grad i) (by positivity)).trans ?_
    have hm : B*(factor (ratio s) i/spread s)*C = C*M*(spread s * factor (ratio s) i) := by
      unfold M; field_simp
    rw [hm]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hrw (hs.factors i).2.2.1 hi.le hW.le)
      (show 0 ≤ C*M by positivity)]
  · rw [he,change_second hg.smooth]
    exact (mul_le_mul_of_nonneg_left (abs_le.mp (hg.hess i j)).2
      (mul_nonneg (mul_nonneg hM.le (hs.factors i).1.le) (hs.factors j).1.le)).trans (hu i j)
  · rw [he,change_quot hs hg.smooth]
    exact (neg_le_neg (hu i j)).trans ((mul_neg _ _).symm.le.trans
      (mul_le_mul_of_nonneg_left (hg.div i j)
        (mul_nonneg (mul_nonneg hM.le (hs.factors i).1.le) (hs.factors j).1.le)))
  · change _ ≤ form _ w
    rw [change_curv hs hg.smooth]
    have hv (i) := mul_nonneg (hs.factors i).1.le (hw i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg.general _ hv) hM.le)
    have hx : (∑ i, weight s i * w i) ≤ 8*(∑ i, factor (ratio s) i * w i) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hs.factors i).2.2.2 (hw i)
    have hn := sum_nonneg (s := univ) (fun i _ =>
      mul_nonneg (weight_bounds hs.chamber hs.cap i).1.le (hw i))
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hx 2) (mul_pos ha hM).le]

end CasseseChecks.Seed
