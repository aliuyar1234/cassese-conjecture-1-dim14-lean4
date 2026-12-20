module

public import Checks.Chart
public import Checks.Frames
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The acceleration of the actual signed singular values on a line.
The symmetric and skew terms have different denominators. -/

@[expose] public section

open Finset Filter Matrix NormedSpace Topology
open scoped Matrix.Norms.Operator

namespace CasseseChecks.SVD

open Exterior

noncomputable def acceleration (s : Spectrum) (H : Mat) : Spectrum := fun i =>
  ∑ j ∈ univ.erase i, ((H i j+H j i)^2 / (2*(s i-s j)) + (H i j-H j i)^2 / (2*(s i+s j)))

private theorem acceleration_eq {s : Spectrum} (hs : Chamber s) (H : Mat) (i : Fin 14) :
    (∑ j, (((turn s H i j)^2 + (other s H i j)^2)*s i -
      2*turn s H i j*other s H i j*s j)) = acceleration s H i := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have hu : turn s H i i = 0 := by simp [turn_apply]
  have hv : other s H i i = 0 := by simp [other_apply]
  simp only [hu, hv, zero_pow (by decide : 2 ≠ 0), zero_add, zero_mul, mul_zero, sub_zero]
  refine sum_congr rfl fun j hj => ?_
  have hd := hs.sq_ne (mem_erase.mp hj).1
  have hm : s i - s j ≠ 0 := sub_ne_zero.mpr fun h => hd (by rw [h])
  have hp : s i + s j ≠ 0 := fun h => hd (by rw [eq_neg_of_add_eq_zero_right h, neg_sq])
  have hn := sub_ne_zero.mpr hd
  rw [turn_apply, other_apply]
  field_simp
  ring

theorem twice {g : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ 2 g t) : TwiceAt g t :=
  ⟨(h.eventually (by simp)).mono (fun _ h => h.differentiableAt (by decide)),
    (h.derivWithin (m := 1) (by decide)).differentiableAt_one⟩

private theorem chart_frame {X : ℝ → Mat} {H : Mat} {t : ℝ} (hx : X t = 0)
    (hc : ContDiffAt ℝ 2 X t) (hd : HasDerivAt X H t)
    (T : Mat →L[ℝ] Mat) (ht : ∀ x, star (T x) = -T x) :
    let U := fun i j r => exp (T (X r)) i j
    Frame U t ∧ (∀ i j, deriv (U i j) t = T H i j) ∧
      ∀ᶠ r in 𝓝 t, exp (T (X r)) ∈ specialOrthogonalGroup (Fin 14) ℝ := by
  let f := fun r => exp (T (X r))
  have hs : ContDiffAt ℝ 2 (fun Y => exp (T Y)) (X t) := by rw [hx]; exact smoothTurn T
  have hf : ContDiffAt ℝ 2 f t := hs.comp t hc
  have hf' : HasDerivAt f (T H) t := (turn_deriv T).comp_hasDerivAt_of_eq t hd hx.symm
  have hnear := (show Tendsto X (𝓝 t) (𝓝 0) by rw [← hx]; exact hc.continuousAt).eventually
    (rotate_near T ht)
  let entry := fun i j : Fin 14 => (entryLinearMap ℝ ℝ i j (m := Fin 14) (n := Fin 14)).toContinuousLinearMap
  refine ⟨⟨fun i j => twice ((entry i j).contDiff.contDiffAt.comp t hf), ?_, ?_⟩,
    fun i j => ((entry i j).hasFDerivAt.comp_hasDerivAt t hf').deriv, hnear⟩
  · intro i j
    simp only [hx, map_zero, exp_zero, Matrix.one_apply, eq_comm]
  · intro i j
    filter_upwards [hnear] with r hr
    have hh := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp hr).1
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, eq_comm] using congrArg (· i j) hh

private theorem identify {s : Spectrum} (hs : Chamber s) (U V : Mat)
    (hu : U ∈ specialOrthogonalGroup (Fin 14) ℝ) (hv : V ∈ specialOrthogonalGroup (Fin 14) ℝ) :
    signed (asMap (U * diagonal s * Vᵀ)) = s := by
  obtain ⟨h₁,h₂⟩ := mem_specialOrthogonalGroup_iff.mp hv
  have hvt : Vᵀ ∈ specialOrthogonalGroup (Fin 14) ℝ := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_,
      (det_transpose V).trans h₂⟩
    rw [transpose_transpose]
    exact (mem_orthogonalGroup_iff' _ _).mp h₁
  obtain ⟨L,hL,hU⟩ := as_rotation _ hu
  obtain ⟨R,hR,hV⟩ := as_rotation _ hvt
  rw [Matrix.mul_assoc, as_product, as_product, ← hU, ← hV, signed_rotations _ _ hL hR,
    signed_diagonal hs]

theorem diagonal_jets {s : Spectrum} (hs : Chamber s) (H : Mat) (t : ℝ) :
    let d := fun r : ℝ => signed (asMap (diagonal s + (r-t) • H))
    ContDiffAt ℝ 2 d t ∧ HasDerivAt d (diag H) t ∧ HasDerivAt (deriv d) (acceleration s H) t := by
  let d := fun r : ℝ => signed (asMap (diagonal s + (r-t) • H))
  obtain ⟨X,hx,hc,hd,he⟩ := inverse_line hs H t
  let y := fun r => s + diag (X r)
  have hyt : y t = s := by simp [y, hx]
  let D := (diagLinearMap (Fin 14) ℝ ℝ).toContinuousLinearMap
  have hy : ContDiffAt ℝ 2 y t := contDiffAt_const.add (D.contDiff.contDiffAt.comp t hc)
  have hy' : HasDerivAt y (diag H) t := (D.hasFDerivAt.comp_hasDerivAt t hd).const_add s
  let U := fun i j r => exp (turn s (X r)) i j
  let V := fun i j r => exp (other s (X r)) i j
  obtain ⟨hu,hu',hu₀⟩ := chart_frame hx hc hd (turn s) (turn_skew s)
  obtain ⟨hv,hv',hv₀⟩ := chart_frame hx hc hd (other s) (other_skew s)
  have heq : d =ᶠ[𝓝 t] y := by
    have hn : Tendsto y (𝓝 t) (𝓝 s) := hyt ▸ hy.continuousAt.tendsto
    filter_upwards [hn.eventually hs.near, hu₀, hv₀, he] with r hr h₁ h₂ h₃
    unfold d; rw [← h₃]
    exact identify hr _ _ h₁ h₂
  refine ⟨hy.congr_of_eventuallyEq heq, hy'.congr_of_eventuallyEq heq, ?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ heq.deriv
  apply hasDerivAt_pi.mpr
  intro i
  have hreg := fun j => twice (contDiffAt_pi.mp hy j)
  have hslope : (fun r => deriv y r i) =ᶠ[𝓝 t] deriv (fun r => y r i) := by
    filter_upwards [hy.eventually (by simp)] with r hr
    exact (hasDerivAt_pi.mp (hr.differentiableAt (by decide)).hasDerivAt i).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ hslope
  have ha : ∀ᶠ r in 𝓝 t, (∑ j, U i j r * V i j r * y r j) = (s i-t*H i i) + H i i*r := by
    filter_upwards [he] with r hr
    have h := congrArg (· i i) hr
    rw [Matrix.mul_apply, Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] at h
    simp only [mul_diagonal, transpose_apply] at h
    refine (sum_congr rfl fun j _ => show U i j r * V i j r * y r j =
      U i j r * y r j * V i j r by ring).trans ?_
    exact h.trans (by ring)
  have h := frame_second i (U i) (V i) (fun j r => y r j) _ _ (hu.reg i) (hv.reg i) hreg
    (hu.initial i) (hv.initial i) (by simpa using hu.orthogonal i i)
    (by simpa using hv.orthogonal i i) ha
  simp only [U, V, hyt, hu', hv'] at h
  exact (hreg i).2.hasDerivAt.congr_deriv (h.trans (acceleration_eq hs H i))

/-- A zero signed last value causes no exceptional case in this formula. -/
theorem singular_jets (A B : Endomorphism) (t : ℝ) (ha : Simple (A + t • B))
    (hb : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1) :
    let d := fun r : ℝ => signed (A + r • B)
    ContDiffAt ℝ 2 d t ∧ ∃ u v : Spectrum, HasDerivAt d (u*v) t ∧
      HasDerivAt (deriv d) (acceleration (d t) (vecMulVec u v)) t := by
  let d := fun r : ℝ => signed (A + r • B)
  obtain ⟨u,v,h⟩ := pencil _ _ ha hb
  have hd : (fun r : ℝ => signed (asMap (diagonal (d t) + (r-t) • vecMulVec u v))) = d := by
    funext r
    unfold d
    rw [← h, add_assoc, ← _root_.add_smul t (r-t) B, show t+(r-t) = r by ring]
  have hj := diagonal_jets (s := d t) ha.chamber (vecMulVec u v) t
  dsimp only at hj
  rw [hd] at hj
  exact ⟨hj.1,u,v,hj.2⟩

end CasseseChecks.SVD
