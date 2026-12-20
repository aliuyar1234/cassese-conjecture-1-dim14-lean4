module

public import Checks.Lift
public import Checks.SpectralTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift a smooth lower support from symmetric to arbitrary rank-one
directions. In the final bound the difference quotient only needs a lower
bound. In particular positive jumps at collisions are harmless. -/

@[expose] public section

open Filter Finset Topology Matrix

namespace CasseseChecks

namespace Jet

variable (s : Spectrum) (g : Spectrum → ℝ)

noncomputable def first (i : Fin 14) := fderiv ℝ g s (Pi.single i (1:ℝ))
noncomputable def second (i j : Fin 14) :=
  fderiv ℝ (fderiv ℝ g) s (Pi.single i (1:ℝ)) (Pi.single j (1:ℝ))

-- On the diagonal `minus` is zero; `plus` only multiplies a zero square.
noncomputable def minus (i j : Fin 14) := (first s g i - first s g j)/(s i-s j)
noncomputable def plus (i j : Fin 14) := (first s g i + first s g j)/(s i+s j)
noncomputable def coeff (i j : Fin 14) := second s g i j + minus s g i j

def Copositive : Prop := ∀ w : Spectrum, (∀ i, 0 ≤ w i) →
  0 ≤ ∑ i, ∑ j, coeff s g i j * w i * w j

private theorem linear (L : Spectrum →L[ℝ] ℝ) (x : Spectrum) :
    L x = ∑ i, L (Pi.single i (1:ℝ)) * x i := by
  conv => lhs; rw [← univ_sum_single x, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

private theorem quadratic (w : Spectrum) :
    fderiv ℝ (fderiv ℝ g) s w w = ∑ i, ∑ j, second s g i j * w i * w j := by
  conv =>
    lhs
    rw [← univ_sum_single w, map_sum (fderiv ℝ (fderiv ℝ g) s), _root_.sum_apply, univ_sum_single w]
  refine sum_congr rfl fun i _ => ?_
  rw [linear]
  refine sum_congr rfl fun j _ => ?_
  have he : (Pi.single i (w i) : Spectrum) = w i • Pi.single i (1:ℝ) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [he, map_smul, smul_apply, smul_eq_mul, mul_comm (w i)]
  rfl

private noncomputable def row (u v : Spectrum) (i j : Fin 14) :=
  first s g i * ((u i*v j + u j*v i)^2/(2*(s i-s j)) + (u i*v j-u j*v i)^2/(2*(s i+s j)))

private theorem pairing (u v : Spectrum) (i j : Fin 14) :
    2 * (row s g u v i j + row s g u v j i) =
      4 * (minus s g i j * (u i*v i) * (u j*v j)) +
        (minus s g i j + plus s g i j) * (u i*v j-u j*v i)^2 := by
  unfold row minus plus
  rw [← neg_sub (s i) (s j), add_comm (s j) (s i)]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_neg]
  ring

/-- Second variation in scalar coordinates. Every sum counts ordered pairs. -/
theorem expansion (u v : Spectrum) :
    4 * variation s g u v =
      4 * (∑ i, ∑ j, coeff s g i j * (u i*v i) * (u j*v j)) +
      ∑ i, ∑ j, (minus s g i j + plus s g i j) * (u i*v j-u j*v i)^2 := by
  have h : fderiv ℝ g s (SVD.acceleration s (vecMulVec u v)) =
      ∑ i, ∑ j, row s g u v i j := by
    rw [linear]
    refine sum_congr rfl fun i _ => ?_
    simp only [SVD.acceleration, vecMulVec_apply, sum_erase_eq_sub (mem_univ i),
      sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, div_zero, add_zero,
      sub_zero, mul_sum, row, first]
  have hr : 4 * (∑ i, ∑ j, row s g u v i j) =
      ∑ i, ∑ j, 2 * (row s g u v i j + row s g u v j i) := by
    simp only [← mul_sum, sum_add_distrib]
    rw [sum_comm (f := fun i j => row s g u v j i)]
    ring
  rw [variation, h, quadratic, mul_add, hr]
  simp only [pairing, coeff, Pi.mul_apply, add_mul, sum_add_distrib, ← mul_sum]
  ring

noncomputable def skewBound (u v : Spectrum) :=
  ∑ i, ∑ j, (min (minus s g i j) (-second s g i j) + plus s g i j) * (u i*v j-u j*v i)^2

theorem lower_bound (h : Copositive s g) (u v : Spectrum) :
    skewBound s g u v ≤ 4 * variation s g u v := by
  have hi (i j : Fin 14) : min (minus s g i j) (-second s g i j) + plus s g i j =
      (minus s g i j + plus s g i j) - max (coeff s g i j) 0 := by
    unfold coeff
    rcases le_total (minus s g i j) (-second s g i j) with hl|hl
    · rw [min_eq_left hl, max_eq_right (by linarith)]; ring
    · rw [min_eq_right hl, max_eq_left (by linarith)]; ring
  rw [expansion]
  simp only [skewBound, hi, sub_mul, sum_sub_distrib]
  linarith only [skew_loss (coeff s g) u v h]

end Jet

theorem variation_add {s : Spectrum} {g h : Spectrum → ℝ}
    (hg : ContDiffAt ℝ 2 g s) (hh : ContDiffAt ℝ 2 h s) (u v : Spectrum) :
    variation s (g+h) u v = variation s g u v + variation s h u v := by
  have he : fderiv ℝ (g+h) =ᶠ[𝓝 s] fderiv ℝ g + fderiv ℝ h := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with x hx hy
    exact fderiv_add (hx.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  rw [variation, he.fderiv_eq, he.self_of_nhds, fderiv_add
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt_one
    (hh.fderiv_right (m := 1) (by decide)).differentiableAt_one]
  simp only [variation, Pi.add_apply, _root_.add_apply]
  ring

/-- `g` is the active background branch, `h` the homogeneous perturbation
including its amplitude. Only the symmetric sign test remains for `h`, plus
control of its skew coefficients by `g`. -/
theorem SpectralTest.of_lift {F g h : Spectrum → ℝ} {s : Spectrum}
    (he : g s + h s = F s) (hle : ∀ᶠ y in 𝓝 s, g y + h y ≤ F y)
    (hg : ContDiffAt ℝ 2 g s) (hh : ContDiffAt ℝ 2 h s) (hpos : Jet.Copositive s h)
    (hdom : ∀ u v, 0 ≤ 4 * variation s g u v + Jet.skewBound s h u v) : SpectralTest F s := by
  refine ⟨g+h, he, hle, hg.add hh, fun u v => ?_⟩
  rw [variation_add hg hh]
  linarith only [hdom u v, Jet.lower_bound s h hpos u v]

end CasseseChecks
