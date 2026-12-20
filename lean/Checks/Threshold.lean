module

public import Checks.Question
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise lower bound at a row reflection. This checks the original
question unconditionally for odd dimensions and degrees up to `d/2`.
The reflection value in the proposed example saturates the bound. -/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology

namespace CasseseChecks

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℝ

noncomputable def flipRow (i : Fin d) : M := diagonal fun j => if j = i then -1 else 1

private theorem flip_det (i : Fin d) : (flipRow i).det = -1 := by
  simp [flipRow, det_diagonal]

private theorem flip_orth (i : Fin d) : flipRow i ∈ orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff, flipRow, diagonal_transpose, diagonal_mul_diagonal]
  convert (diagonal_one (n := Fin d) (α := ℝ)) using 2
  funext j
  split <;> norm_num

private theorem flip_twice (i : Fin d) (A : M) : flipRow i * (flipRow i * A) = A := by
  have h := (mem_orthogonalGroup_iff _ _).mp (flip_orth i)
  rw [show (flipRow i)ᵀ = flipRow i by simp [flipRow]] at h
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

private noncomputable def shrink (S : Finset (Fin d)) (t : ℝ) (A : M) : M :=
  diagonal (fun j => if j ∈ S then t else 1) * A

section

variable (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
  (hl : ∀ A B : Matrix (Fin d) (Fin d) ℝ, B.rank = 1 → ConvexOn ℝ univ (fun t : ℝ => f (A + t • B)))
  (ho : ∀ U V : Matrix (Fin d) (Fin d) ℝ, U ∈ specialOrthogonalGroup (Fin d) ℝ →
    V ∈ specialOrthogonalGroup (Fin d) ℝ → ∀ A, f (U * A * V) = f A)

include hl in
private theorem one_row (A : M) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    f (shrink {i} t A) ≤ (1+t)/2*f A + (1-t)/2*f (flipRow i * A) := by
  let B := vecMulVec (fun j => if j = i then (1:ℝ) else 0) (A i)
  have hB : ConvexOn ℝ univ (fun z : ℝ => f (A - B + z • B)) := by
    rcases (show B.rank ≤ 1 from rank_vecMulVec_le _ _).eq_or_lt with h | h
    · exact hl (A-B) B h
    have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [rank_eq_finrank_range_toLin B (Pi.basisFun ℝ _) (Pi.basisFun ℝ _),
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff] at hz
    simp only [hz, sub_zero, smul_zero, add_zero]
    exact convexOn_const _ convex_univ
  have he (z : ℝ) : A - B + z • B = shrink {i} z A := by
    ext j k
    by_cases hj : j = i <;> simp [shrink, B, diagonal_mul, vecMulVec_apply, hj]
  have hc := hB.2 (mem_univ (1:ℝ)) (mem_univ (-1:ℝ))
    (show 0 ≤ (1+t)/2 by linarith) (show 0 ≤ (1-t)/2 by linarith) (by ring)
  simp only [smul_eq_mul, show (1+t)/2*1 + (1-t)/2*(-1) = t by ring, he] at hc
  simpa [shrink, flipRow] using hc

include hl ho in
/-- Separate convexity interpolates the sign choices. The parity of the
number of negative rows is the only sign information that survives. -/
theorem reflection_interpolation (A : M) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2*f (t • A) ≤ f A + f (flipRow i * A) + t^d*(f A - f (flipRow i * A)) := by
  have hpair (j k : Fin d) (B : M) : f (flipRow j * (flipRow k * B)) = f B := by
    have hs : flipRow j * flipRow k ∈ specialOrthogonalGroup (Fin d) ℝ := by
      rw [mem_specialOrthogonalGroup_iff, det_mul, flip_det, flip_det]
      exact ⟨(orthogonalGroup _ ℝ).mul_mem (flip_orth j) (flip_orth k), by norm_num⟩
    simpa only [Matrix.mul_one, Matrix.mul_assoc] using ho _ 1 hs (one_mem _) B
  have hi (S : Finset (Fin d)) (B : M) : 2*f (shrink S t B) ≤
      f B + f (flipRow i * B) + t^S.card*(f B - f (flipRow i * B)) := by
    induction S using Finset.induction_on generalizing B with
    | empty => simp [shrink]; linarith
    | @insert j S hj ih =>
      have h₁ : shrink {j} t (shrink S t B) = shrink (insert j S) t B := by
        ext k l
        by_cases h : k = j <;> simp [shrink, diagonal_mul, h, hj]
      have h₂ : flipRow j * shrink S t B = shrink S t (flipRow j * B) := by
        ext k l
        simp only [shrink, flipRow, diagonal_mul]
        ring
      have h₃ : f (flipRow j * B) = f (flipRow i * B) := by
        simpa only [flip_twice] using hpair j i (flipRow i * B)
      have h := one_row f hl (shrink S t B) j t ht ht'
      rw [h₁, h₂] at h
      have h' := ih (flipRow j * B)
      rw [hpair, h₃] at h'
      rw [Finset.card_insert_of_notMem hj, pow_succ]
      linarith only [h, mul_le_mul_of_nonneg_left (ih B) (show 0 ≤ 1+t by linarith),
        mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ht')]
  have he : shrink Finset.univ t A = t • A := by ext; simp [shrink, diagonal_mul]
  simpa only [he, Finset.card_univ, Fintype.card_fin] using hi Finset.univ A

include hl ho in
/-- At the identity, with `d=14` and `f 1 = 1`, this reads `1-p/7 ≤ f J`. -/
theorem reflection_bound {p : ℝ} (hp : 1 < p)
    (hh : ∀ (t : ℝ) (B : M), f (t • B) = |t|^p * f B) (A : M) (i : Fin d) :
    ((d : ℝ)-2*p)*f A ≤ d*f (flipRow i * A) := by
  let b := f (flipRow i * A)
  let F := fun t : ℝ => 2*f A*t^p - (f A + b + t^d*(f A - b))
  have he : F 1 = 0 := by simp [F]; ring
  have hd : HasDerivAt F (2*f A*p-d*(f A-b)) 1 := by
    have hr := (hasDerivAt_id' (1:ℝ)).rpow_const (.inr hp.le)
    simpa [F] using (hr.const_mul (2*f A)).fun_sub
      (((hasDerivAt_pow d (1:ℝ)).mul_const (f A-b)).const_add (f A+b))
  have h : 0 ≤ 2*f A*p-d*(f A-b) := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
    have hx : 0 < t := ht'
    have hy : t < 1 := ht
    have hb := reflection_interpolation f hl ho A i t hx.le hy.le
    rw [hh, abs_of_pos hx] at hb
    rw [slope_def_field, he, sub_zero]
    exact div_nonneg_of_nonpos (by unfold F b; linarith only [hb]) (sub_nonpos.mpr hy.le)
  change ((d : ℝ)-2*p)*f A ≤ d*b
  linarith only [h]

end

/-- The original assertion in every odd dimension and in the full range
`p ≤ d/2`. In the odd case this uses homogeneity at `-1`. -/
theorem claim_odd_or_low {p : ℝ} (hd : 2 ≤ d) (hp : 1 < p) (hr : Odd d ∨ 2*p ≤ d) :
    Claim d p := by
  intro f hl hh ho Q u L hu hb
  let i : Fin d := ⟨0, by omega⟩
  have hp₀ := zero_lt_one.trans hp
  have hbound := reflection_bound f hl ho hp hh
  have hpos (A : M) : 0 ≤ f A := by
    have h := hbound (flipRow i * A) i
    rw [flip_twice] at h
    rcases hr with ho' | hd'
    · have hmem : -flipRow i ∈ specialOrthogonalGroup (Fin d) ℝ := by
        rw [mem_specialOrthogonalGroup_iff, det_neg, Fintype.card_fin, ho'.neg_one_pow, flip_det,
          mem_orthogonalGroup_iff, transpose_neg, neg_mul_neg]
        exact ⟨(mem_orthogonalGroup_iff _ _).mp (flip_orth i), by norm_num⟩
      have he := ho _ 1 hmem (one_mem _) A
      rw [Matrix.mul_one, Matrix.neg_mul, ← neg_one_smul ℝ, hh, abs_neg, abs_one,
        Real.one_rpow, one_mul] at he
      rw [he] at h
      exact nonneg_of_mul_nonneg_left (by linarith only [h] : 0 ≤ f A * p) hp₀
    · have h' := mul_le_mul_of_nonneg_left (hbound A i) (sub_nonneg.mpr hd')
      have h'' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d : (0:ℝ) ≤ d)
      have hdp : 0 < (d : ℝ) - p := by linarith
      exact nonneg_of_mul_nonneg_left (by linarith only [h',h''] : 0 ≤ f A * (p*(d-p)))
        (mul_pos hp₀ hdp)
  exact integral_nonneg fun _ => hpos _

end CasseseChecks
