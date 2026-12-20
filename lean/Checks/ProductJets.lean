module

public import Checks.Switches
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compute the product derivatives directly from the signed-value jets.
Pairs of indices both in the product cancel, just as for the determinant.
This scalar alternative to exterior frames does not divide by a last value. -/

@[expose] public section

open Filter Finset Topology Matrix

namespace CasseseChecks.SVD

open Exterior Shape

noncomputable def ray (s u v : Spectrum) (t : ℝ) :=
  signed (asMap (diagonal s + t • vecMulVec u v))

variable {s : Spectrum} (hs : Chamber s) (u v : Spectrum)

include hs in
theorem ray_zero : ray s u v 0 = s := by simp [ray, signed_diagonal hs]

include hs in
theorem ray_jets : ContDiffAt ℝ 2 (ray s u v) 0 ∧ HasDerivAt (ray s u v) (u*v) 0 ∧
    HasDerivAt (deriv (ray s u v)) (acceleration s (vecMulVec u v)) 0 := by
  unfold ray
  simpa only [sub_zero, diag_vecMulVec] using diagonal_jets hs (vecMulVec u v) 0

include hs in
theorem ray_variation {g : Spectrum → ℝ} (hg : ContDiffAt ℝ 2 g s) :
    deriv (deriv (g ∘ ray s u v)) 0 = variation s g u v := by
  obtain ⟨hc,hd,hd'⟩ := ray_jets hs u v
  have h := (variation_chain hc hd (by rw [ray_zero hs]; exact hd')
    (g := g) (by rw [ray_zero hs]; exact hg)).deriv
  rwa [ray_zero hs] at h

noncomputable def pairAccel (s u v : Spectrum) (i j : Fin 14) :=
  (u i*v j+u j*v i)^2/(2*(s i-s j)) + (u i*v j-u j*v i)^2/(2*(s i+s j))

include hs in
private theorem cancel (i j : Fin 14) (hij : i ≠ j) :
    s j * pairAccel s u v i j + s i * pairAccel s u v j i = -2*(u i*v i)*(u j*v j) := by
  have h := hs.sq_ne hij
  have hm : s i-s j ≠ 0 := sub_ne_zero.mpr fun he => h (by rw [he])
  have hp : s i+s j ≠ 0 := fun he => h (by rw [eq_neg_of_add_eq_zero_right he, neg_sq])
  unfold pairAccel
  rw [← neg_sub (s i) (s j), add_comm (s j) (s i)]
  field_simp
  ring

include hs in
theorem coordinate_second (i : Fin 14) :
    deriv (deriv fun t => ray s u v t i) 0 = ∑ j, pairAccel s u v i j := by
  obtain ⟨hc,_,hd⟩ := ray_jets hs u v
  have he : deriv (fun t => ray s u v t i) =ᶠ[𝓝 0] fun t => deriv (ray s u v) t i := by
    filter_upwards [hc.eventually (by simp)] with t ht
    exact (hasDerivAt_pi.mp (ht.differentiableAt (by decide)).hasDerivAt i).deriv
  rw [he.deriv_eq, (hasDerivAt_pi.mp hd i).deriv]
  simp [acceleration, pairAccel, vecMulVec_apply, sum_erase_eq_sub (mem_univ i)]

include hs in
theorem part_twice (I : Finset (Fin 14)) : TwiceAt (fun t => part (ray s u v t) I) 0 :=
  twice ((part_smooth _ I).comp 0 (ray_jets hs u v).1)

include hs in
theorem part_deriv (I : Finset (Fin 14)) :
    deriv (fun t => part (ray s u v t) I) 0 = ∑ i ∈ I, part s (I.erase i) * (u i*v i) := by
  have hd := (ray_jets hs u v).2.1
  have h := HasDerivAt.fun_finsetProd (u := I) (f := fun i t => ray s u v t i)
    (f' := u*v) (fun i _ => hasDerivAt_pi.mp hd i)
  simpa only [part, ray_zero hs, smul_eq_mul, Pi.mul_apply] using h.deriv

include hs in
theorem part_second (I : Finset (Fin 14)) :
    deriv (deriv fun t => part (ray s u v t) I) 0 =
      ∑ i ∈ I, ∑ j ∈ Iᶜ, part s (I.erase i) * pairAccel s u v i j := by
  induction I using Finset.induction_on with
  | empty => simp [part]
  | @insert a I ha ih =>
    have he : (fun t => part (ray s u v t) (insert a I)) =
        (fun t => ray s u v t a) * (fun t => part (ray s u v t) I) := by
      ext; simp [part, ha]
    have h := (ray_jets hs u v).1
    have h₁ := (hasDerivAt_pi.mp (ray_jets hs u v).2.1 a).deriv
    have h₂ := second_mul (twice (contDiffAt_pi.mp h a)) (part_twice hs u v I)
    rw [he, h₂.deriv, coordinate_second hs, h₁, part_deriv hs, ih, ray_zero hs, Pi.mul_apply,
      sum_insert ha, erase_insert ha, compl_insert, ← sum_add_sum_compl I,
      sum_erase_eq_sub (mem_compl.mpr ha), add_mul, sum_mul]
    have ha' := mem_compl.mpr ha
    have hself : pairAccel s u v a a = 0 := by simp [pairAccel]
    rw [hself, mul_zero, sub_zero]
    rw [← mul_sum Iᶜ, mul_sum I _ (2*(u a*v a)), mul_sum I _ (s a)]
    have heq (i) (hi : i ∈ I) :
        pairAccel s u v a i * part s I + 2*(u a*v a)*(part s (I.erase i)*(u i*v i)) +
        s a*(∑ j ∈ Iᶜ, part s (I.erase i)*pairAccel s u v i j) =
        ∑ j ∈ Iᶜ.erase a, part s ((insert a I).erase i)*pairAccel s u v i j := by
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have he₀ : part s I = s i * part s (I.erase i) := (mul_prod_erase _ _ hi).symm
      have he₁ : part s ((insert a I).erase i) = s a * part s (I.erase i) := by
        rw [erase_insert_of_ne hai]; exact prod_insert (fun h => ha (mem_of_mem_erase h))
      simp only [he₁, mul_assoc (s a), ← mul_sum, sum_erase_eq_sub ha', he₀]
      linarith only [congrArg (fun w => part s (I.erase i) * w) (cancel hs u v a i hai)]
    have hsum := sum_congr rfl heq
    rw [sum_add_distrib, sum_add_distrib] at hsum
    rw [← hsum]
    ring

end CasseseChecks.SVD
