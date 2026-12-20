module

public import Checks.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full signed profile, parametrized by the two symmetric spectral
functions `h` and `d` from the manuscript. The algebraic conditions here
do not imply curvature. The remaining check in `CurvatureInput` is
on this *specific* profile, not on an unspecified homogeneous integrand. -/

@[expose] public section

open Filter Set Topology

namespace CasseseChecks

open Shape

structure LiftData (l : ℕ) where
  h : Spectrum → ℝ
  d : Spectrum → ℝ
  r₀ : ℝ
  τ : ℝ
  η : ℝ
  hr : 0 < r₀
  hτ : 0 < τ
  hη : 0 < η
  hc : Continuous h
  dc : Continuous d
  d_one : d 1 = 1
  shift : ∀ s : Spectrum, h (fun i => 1 + s i) = h s
  scale : ∀ t : ℝ, 0 < t → ∀ s, h (t • s) = t^(14*l) * h s
  vanish : ∀ v, |v| ≤ 1 → h (axis v) = 0

namespace LiftData

variable {l : ℕ} (L : LiftData l)

noncomputable def spread (s : Spectrum) :=
  ((s 0 + s 1 + s 2 + s 3)/4 - (s 10 + s 11 + s 12)/3)/2

noncomputable def mix (w x y : ℝ) := w*x + (1-w)*y

noncomputable def perturb (p : ℝ) (s : Spectrum) :=
  L.τ * (max (1/2) (L.d s))^(degree p - ((14*l:ℕ):ℝ)) * L.h s

/-- In the thin tube the branches coincide for `0 ≤ s 13 ≤ 1/2`:
there the product excluding slot 13 wins and the perturbation is nonnegative. -/
noncomputable def inside (p : ℝ) (s : Spectrum) :=
  mix (min 1 (max 0 (2*s 13))) (background p s + L.perturb p s)
    (max (background p s) (continued p s + L.perturb p s))

/-- The weight is one up to half the tube radius, zero outside. On the
overlap in the manuscript, both arguments of `mix` equal `outside`. -/
noncomputable def shape (p : ℝ) (s : Spectrum) :=
  let e := outside L.η p s
  mix (min 1 (max 0 (2-2*spread s/L.r₀))) (max (L.inside p s) e) e

/-- The pi norm of an ordered signed spectrum is its first entry. Below
degree seven the parameter is clamped, which only extends the domain. -/
noncomputable def profile (p : ℝ) (s : Spectrum) :=
  ‖s‖^(degree p) * L.shape p (‖s‖⁻¹ • s)

private theorem perturb_cont : Continuous (fun z : ℝ × Spectrum => L.perturb z.1 z.2) := by
  have hd : Continuous (fun z : ℝ × Spectrum => max (1/2) (L.d z.2)) :=
    continuous_const.max (L.dc.comp continuous_snd)
  exact (continuous_const.mul (hd.rpow (by unfold degree; fun_prop)
    (fun z => .inl (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)))))).mul
      (L.hc.comp continuous_snd)

private theorem inside_cont : Continuous (fun z : ℝ × Spectrum => L.inside z.1 z.2) := by
  have hw : Continuous (fun z : ℝ × Spectrum => min 1 (max 0 (2*z.2 13))) := by fun_prop
  exact (hw.mul (background_cont.add L.perturb_cont)).add ((continuous_const.sub hw).mul
    (background_cont.max (continued_cont.add L.perturb_cont)))

private theorem shape_cont : Continuous (fun z : ℝ × Spectrum => L.shape z.1 z.2) := by
  have hw : Continuous (fun z : ℝ × Spectrum => min 1 (max 0 (2-2*spread z.2/L.r₀))) := by
    unfold spread; fun_prop
  have he := outside_cont L.η
  exact (hw.mul (L.inside_cont.max he)).add ((continuous_const.sub hw).mul he)

theorem profile_cont : Continuous (fun z : ℝ × Spectrum => L.profile z.1 z.2) := by
  have hp : Continuous (fun z : ℝ × Spectrum => ‖z.2‖^(degree z.1)) :=
    continuous_snd.norm.rpow (by unfold degree; fun_prop) (fun _ => .inr (degree_pos _))
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,s⟩
  by_cases hs : s = 0
  · subst s
    obtain ⟨M,hM⟩ := ((isCompact_Icc (a := p-1) (b := p+1)).prod
      (isCompact_closedBall (0 : Spectrum) 1)).exists_bound_of_continuousOn L.shape_cont.continuousOn
    have ht := (hp.mul (continuous_const (y := M))).tendsto (p,0)
    simp only [Pi.mul_apply, norm_zero, Real.zero_rpow (degree_pos p).ne', zero_mul] at ht
    have hI : ∀ᶠ z : ℝ × Spectrum in 𝓝 (p,0), z.1 ∈ Icc (p-1) (p+1) :=
      (continuous_fst.tendsto (p,0)).eventually (Icc_mem_nhds (by dsimp; linarith) (by dsimp; linarith))
    have he : L.profile p 0 = 0 := by simp [profile, Real.zero_rpow (degree_pos p).ne']
    rw [ContinuousAt, he]
    refine squeeze_zero_norm' (a := fun z => ‖z.2‖^(degree z.1)*M) ?_ ht
    filter_upwards [hI] with z hz
    have hunit : ‖z.2‖⁻¹ • z.2 ∈ Metric.closedBall (0 : Spectrum) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      by_cases h : ‖z.2‖ = 0
      · simp [h]
      · exact (inv_mul_cancel₀ h).le
    rw [profile, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM (z.1, ‖z.2‖⁻¹ • z.2) ⟨hz,hunit⟩) (by positivity)
  · let f := fun z : ℝ × Spectrum => (z.1, ‖z.2‖⁻¹ • z.2)
    have h : ContinuousAt f (p,s) := by unfold f; fun_prop (disch := simp [hs])
    have hg := (L.shape_cont.continuousAt (x := f (p,s))).comp h
    exact (hp.continuousAt (x := (p,s))).mul hg

theorem profile_scale (p : ℝ) (hp : 7 ≤ p) (r : ℝ) (hr : 0 ≤ r) (s : Spectrum) :
    L.profile p (r • s) = r^p * L.profile p s := by
  have hd : degree p = p := max_eq_right hp
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [profile, Real.zero_rpow (degree_pos p).ne', Real.zero_rpow (show p ≠ 0 by linarith)]
  have he : ‖r • s‖⁻¹ • r • s = ‖s‖⁻¹ • s := by
    rw [norm_smul, Real.norm_of_nonneg hr, mul_inv_rev, mul_smul, inv_smul_smul₀ h.ne']
  rw [profile, he, norm_smul, Real.norm_of_nonneg hr, hd, Real.mul_rpow hr (norm_nonneg _),
    profile, hd, mul_assoc]

private theorem inside_axis (p v : ℝ) (hv : |v| ≤ 1) :
    L.inside p (axis v) = 1-alpha p/2 + alpha p/2*v := by
  simp only [inside, perturb, L.vanish v hv, mul_zero, add_zero, background_axis p v hv,
    continued_axis, max_self, mix]
  ring

private theorem spread_axis (v : ℝ) : spread (axis v) = 0 := by norm_num [spread, axis]

/-- The entire affine segment survives both maxima. Its endpoints give the
identity and reflection values needed for inversion. -/
theorem profile_axis (p v : ℝ) (hv : |v| ≤ 1) :
    L.profile p (axis v) = 1-alpha p/2 + alpha p/2*v := by
  have ha : 1 ≤ alpha p := by
    unfold alpha degree
    linarith [le_max_left (7:ℝ) p]
  have hw : 0 ≤ (1+v)/2 := by linarith [(abs_le.mp hv).1]
  have hpow := Real.rpow_le_self_of_le_one hw (by linarith [(abs_le.mp hv).2]) ha
  have h : outside L.η p (axis v) ≤ 1-alpha p/2 + alpha p/2*v := by
    rw [outside_axis _ _ _ hv]
    have hm := mul_nonneg (sub_nonneg.mpr ha) hw
    have h₀ : 0 ≤ alpha p - 1 + alpha p * ((1+v)/2) - ((1+v)/2)^(alpha p)/4 := by
      linarith only [hm, hpow, hw, ha]
    linarith only [mul_nonneg L.hη.le h₀]
  simp only [profile, axis_norm v hv, Real.one_rpow, inv_one, one_smul, one_mul, shape,
    spread_axis, L.inside_axis p v hv, max_eq_left h, mix]
  norm_num

theorem profile_one (p : ℝ) : L.profile p 1 = 1 := by
  rw [← axis_one, L.profile_axis p 1 (by norm_num)]; ring

theorem profile_mirror (p : ℝ) (hp : 7 ≤ p) : L.profile p (axis (-1)) = 1-p/7 := by
  rw [L.profile_axis p (-1) (by norm_num), alpha, degree, max_eq_right hp]; ring

private theorem near_one : ∀ᶠ s : Spectrum in 𝓝 1,
    L.shape 7 s = background 7 s + L.perturb 7 s := by
  have hgap : outside L.η 7 1 < L.inside 7 1 := by
    rw [← axis_one, outside_axis _ _ _ (by norm_num), L.inside_axis _ _ (by norm_num)]
    norm_num [alpha, degree]; linarith [L.hη]
  have hr : spread 1 < L.r₀/2 := by rw [← axis_one, spread_axis]; linarith [L.hr]
  have hc : Continuous spread := by unfold spread; fun_prop
  have ht : Tendsto (fun s : Spectrum => ((7:ℝ),s)) (𝓝 1) (𝓝 (7,1)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he := ((outside_cont L.η).continuousAt.tendsto.comp ht).eventually_lt
    (L.inside_cont.continuousAt.tendsto.comp ht) hgap
  filter_upwards [he, (hc.tendsto _).eventually (gt_mem_nhds hr),
    ((continuous_apply (13 : Fin 14)).tendsto (1 : Spectrum)).eventually
      (lt_mem_nhds (by norm_num : 1/2 < (1 : Spectrum) 13))] with s hs h₁ h₂
  have h₃ : 1 ≤ max 0 (2-2*spread s/L.r₀) := by
    apply le_trans _ (le_max_right _ _)
    have : 2*spread s/L.r₀ ≤ 1 := (div_le_iff₀ L.hr).mpr (by linarith)
    linarith
  have h₄ : 1 ≤ max 0 (2*s 13) := le_trans (by linarith) (le_max_right _ _)
  change outside L.η 7 s < L.inside 7 s at hs
  simp only [shape, max_eq_left hs.le, min_eq_left h₃, mix, one_mul, sub_self, zero_mul, add_zero]
  simp only [inside, min_eq_left h₄, mix, one_mul, sub_self, zero_mul, add_zero]

/-- The positive factor that multiplies `h` at degree seven. The clamp on
the norm is immaterial near the identity and makes the weight global. -/
noncomputable def weight (s : Spectrum) :=
  let r := max (1/2) ‖s‖
  r^7 * (max (1/2) (L.d (r⁻¹ • s)))^(degree 7 - ((14*l:ℕ):ℝ)) * (r⁻¹)^(14*l)

theorem weight_cont : Continuous L.weight := by
  let r := fun s : Spectrum => max (1/2) ‖s‖
  have hr : Continuous r := by unfold r; fun_prop
  have hi : Continuous (fun s => (r s)⁻¹) := hr.inv₀ (fun _ => ne_of_gt (by unfold r; positivity))
  have hd := L.dc.comp (hi.smul continuous_id)
  exact ((hr.pow 7).mul ((continuous_const.max hd).rpow_const
    (fun _ => .inl (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)))))).mul
      (hi.pow (14*l))

theorem weight_one : L.weight 1 = 1 := by norm_num [weight, L.d_one]

theorem profile_seven : ∀ᶠ s : Spectrum in 𝓝 1,
    L.profile 7 s - 1 = deltaSeven s + L.τ * L.weight s * L.h s := by
  have hh : Tendsto (fun s : Spectrum => ‖s‖⁻¹ • s) (𝓝 1) (𝓝 1) := by
    have h : ContinuousAt (fun s : Spectrum => ‖s‖⁻¹ • s) 1 := by fun_prop (disch := simp)
    simpa using h.tendsto
  have hp : ∀ᶠ s : Spectrum in 𝓝 1, ∀ i, 0 < s i := eventually_all.mpr fun i =>
    ((continuous_apply i).tendsto (1 : Spectrum)).eventually (lt_mem_nhds (by simp))
  filter_upwards [hp, hh.eventually L.near_one,
    (continuous_norm.tendsto (1 : Spectrum)).eventually (lt_mem_nhds (by norm_num : 1/2 < ‖(1 : Spectrum)‖))]
    with s hs he h₀
  have hr : 0 < ‖s‖ := by linarith
  have hdeg : ‖s‖^(degree 7) = ‖s‖^7 := by norm_num [degree]
  rw [profile, hdeg, he, ← background_seven s hs ‖s‖ hr, perturb, L.scale _ (inv_pos.mpr hr), weight]
  simp only [max_eq_right h₀.le]
  ring

end LiftData
end CasseseChecks
