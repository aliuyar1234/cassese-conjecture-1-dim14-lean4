module

public import Checks.Unscale
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Operator-norm and determinant part of the exterior formula. Differentiate
the first signed value along the actual ray, then use normalization at contact. -/

@[expose] public section

open Filter Finset Topology

namespace CasseseChecks.Shape

open SVD

theorem scaled_second (a : ℝ) (x : ℝ → ℝ) :
    deriv (deriv fun t => a*x t) 0 = a * deriv (deriv x) 0 := by
  rw [show deriv (fun t => a*x t) = fun t => a * deriv x t from
    funext fun _ => deriv_const_mul_field a, deriv_const_mul_field]

private theorem unit_power (x : ℝ → ℝ) (hx : ContDiffAt ℝ 2 x 0) (h : x 0 = 1) (a : ℝ) :
    deriv (fun t => x t^a) 0 = deriv x 0 * a ∧
    deriv (deriv fun t => x t^a) 0 = deriv (deriv x) 0 * a + a*(a-1)*(deriv x 0)^2 := by
  have hn := h.trans_ne one_ne_zero
  obtain ⟨hd,h₂⟩ := twice hx
  have he : deriv (fun t => x t^a) =ᶠ[𝓝 0] fun t => deriv x t * a * x t^(a-1) := by
    filter_upwards [hd, hx.continuousAt.eventually_ne hn] with t ht ht'
    exact (ht.hasDerivAt.rpow_const (.inl ht')).deriv
  have hd' := (h₂.hasDerivAt.mul_const a).fun_mul
    (hd.self_of_nhds.hasDerivAt.rpow_const (p := a-1) (.inl hn))
  rw [he.deriv_eq, hd'.deriv, he.self_of_nhds]
  simp only [h, Real.one_rpow]
  constructor <;> ring

noncomputable def P (η p : ℝ) := p * ca η p
noncomputable def Q (η p : ℝ) := (14-p) * cb η p

variable {s : Spectrum} (hs : Chamber s) (hc : Cap s)

include hs in
theorem base_smooth (η p : ℝ) : ContDiffAt ℝ 2 (base η p) s := by
  have h := contDiffAt_apply (n := 2) ℝ (fun _ => ℝ) 0 s
  have hn := (hs.2 0 (by decide)).ne'
  exact (contDiffAt_const.mul (h.rpow_const_of_ne hn)).add
    ((contDiffAt_const.mul (part_smooth s univ)).mul (h.rpow_const_of_ne hn))

theorem part_remove (s : Spectrum) (i : Fin 14) :
    s i * part s (univ.erase i) = part s univ := mul_prod_erase _ _ (mem_univ i)

include hs hc in
theorem strict_one {i : Fin 14} (hi : i ≠ 0) : |s i| < 1 := by
  simpa [hc.top] using hs.1 (show (0:Fin 14) < i by omega)

include hs hc in
private theorem one_pair (u v : Spectrum) (A B : ℝ) (i : Fin 14) (hi : i ≠ 0) :
    (A-B*part s univ)*pairAccel s u v 0 i - 2*B*(u 0*v 0)*(part s (univ.erase i)*(u i*v i)) =
      mixed A B (s i) (part s (univ.erase i)) (u 0*v i) (u i*v 0) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (strict_one hs hc hi)
  have hm : 0 < 1-s i := sub_pos.mpr h₂
  have hp : 0 < 1+s i := by linarith
  rw [mixed, ← part_remove s i, pairAccel, hc.top, show 1-s i^2 = (1-s i)*(1+s i) by ring]
  field_simp
  ring

include hs hc in
theorem base_variation (η p : ℝ) (u v : Spectrum) :
    variation s (base η p) u v =
      ((p-1)*P η p+(14-p-1)*Q η p*part s univ)*(u 0*v 0)^2 +
      ∑ i ∈ univ.erase 0, mixed (P η p) (Q η p) (s i) (part s (univ.erase i)) (u 0*v i) (u i*v 0) := by
  let x := fun t => ray s u v t 0
  let D := fun t => part (ray s u v t) univ
  have hx := contDiffAt_pi.mp (ray_jets hs u v).1 0
  have hx₀ : x 0 = 1 := by rw [show x 0 = s 0 from congrFun (ray_zero hs u v) 0, hc.top]
  have hx₁ : deriv x 0 = u 0*v 0 := (hasDerivAt_pi.mp (ray_jets hs u v).2.1 0).deriv
  have hx₂ : deriv (deriv x) 0 = ∑ i ∈ univ.erase 0, pairAccel s u v 0 i := by
    rw [coordinate_second hs u v 0, sum_erase_eq_sub (mem_univ 0)]
    simp [pairAccel]
  have hd₀ : D 0 = part s univ := by simp only [D, ray_zero hs]
  have hd₁ : deriv D 0 = part s univ * (u 0*v 0) +
      ∑ i ∈ univ.erase 0, part s (univ.erase i)*(u i*v i) := by
    have he := part_remove s 0
    rw [hc.top, one_mul] at he
    rw [part_deriv hs u v univ, ← add_sum_erase _ _ (mem_univ 0), he]
  have hd₂ : deriv (deriv D) 0 = 0 := by rw [part_second hs u v univ]; simp
  have hx' (a : ℝ) : ContDiffAt ℝ 2 (fun t => x t^a) 0 :=
    hx.rpow_const_of_ne (hx₀.trans_ne one_ne_zero)
  have hd : ContDiffAt ℝ 2 D 0 := (part_smooth _ univ).comp 0 (ray_jets hs u v).1
  have hsum := sum_second (twice (contDiffAt_const (c := ca η p) |>.mul (hx' p)))
    (twice (contDiffAt_const (c := cb η p) |>.mul (hd.mul (hx' (p-14)))))
  have hm := second_mul (twice hd) (twice (hx' (p-14)))
  have he (i) (hi : i ∈ univ.erase 0) := one_pair hs hc u v (P η p) (Q η p) i (mem_erase.mp hi).1
  rw [← ray_variation hs u v (base_smooth hs _ _), ← sum_congr rfl he, sum_sub_distrib,
    ← mul_sum, ← mul_sum]
  have heq : base η p ∘ ray s u v = (fun t => ca η p*x t^p) +
      (fun t => cb η p * (D t*x t^(p-14))) := by
    funext t
    exact congrArg (_ + ·) (mul_assoc (cb η p) (D t) (x t^(p-14)))
  rw [show (D * fun t => x t^(p-14)) = (fun t => D t*x t^(p-14)) from rfl] at hm
  rw [heq, hsum.deriv, scaled_second, scaled_second, hm.deriv, hd₂, hd₁, hd₀,
    (unit_power x hx hx₀ p).2, (unit_power x hx hx₀ (p-14)).1,
    (unit_power x hx hx₀ (p-14)).2, hx₁, hx₂, hx₀, Real.one_rpow, P, Q]
  ring

end CasseseChecks.Shape
