module

public import Checks.Pencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Density of translates with no repeated singular value anywhere on the
line. The proof uses only rank one, not differentiable manifold charts. -/

@[expose] public section

open Filter Topology InnerProductSpace Set
open scoped RealInnerProductSpace

namespace CasseseChecks
namespace Pencil

private noncomputable def good (B : Endomorphism) := closure {A : Endomorphism | ∀ t : ℝ, Simple (A + t • B)}

private theorem pass (A B M : Endomorphism)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), A + t • M ∈ good B) : A ∈ good B := by
  have hc : Continuous (fun t : ℝ => A + t • M) := by fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have hh : A + (0:ℝ) • M ∈ good B := isClosed_closure.mem_of_tendsto ht h
  rwa [zero_smul ℝ (A := Endomorphism), add_zero] at hh

private noncomputable def proj (e : Space) : Endomorphism :=
  ContinuousLinearMap.id ℝ Space - rankOne ℝ e e

private theorem split (e : Space) (he : ⟪e,e⟫ = 1) (x y : Space) :
    ⟪x,y⟫ = ⟪proj e x, proj e y⟫ + ⟪e,x⟫ * ⟪e,y⟫ := by
  change ⟪x,y⟫ = ⟪x - ⟪e,x⟫ • e, y - ⟪e,y⟫ • e⟫ + _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, he,
    real_inner_comm x e]
  ring

private theorem proj_self (e : Space) (he : ⟪e,e⟫ = 1) : proj e e = 0 := by
  change e - ⟪e,e⟫ • e = 0
  rw [he, one_smul, sub_self]

private theorem range_unit (B : Endomorphism)
    (hB : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1) :
    ∃ e : Space, ⟪e,e⟫ = 1 ∧ ∀ x, proj e (B x) = 0 := by
  obtain ⟨v,hv,h⟩ := finrank_eq_one_iff'.mp hB
  let u := (v : Space)
  have hu : u ≠ 0 := fun he => hv (Subtype.ext he)
  let e := ‖u‖⁻¹ • u
  have he : ⟪e,e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) hu, one_pow]
  refine ⟨e,he,fun x => ?_⟩
  obtain ⟨r,hr⟩ := h ⟨B x, x, rfl⟩
  have h' : r • u = B x := congrArg Subtype.val hr
  have h'' : ‖u‖ • e = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  rw [← h', ← h'', map_smul, map_smul, proj_self _ he, smul_zero, smul_zero]

private def Diag (e : Space) (A : Endomorphism) (q : ONB) (d : Spectrum) : Prop :=
  ∀ i j, ⟪proj e (A (q i)), proj e (A (q j))⟫ = if i = j then d i else 0

private theorem good_of_row (e : Space) (he : ⟪e,e⟫ = 1) (A B : Endomorphism)
    (hB : ∀ x, proj e (B x) = 0) (q : ONB) (d : Spectrum) (hd : Function.Injective d)
    (hA : Diag e A q d) (hrow : ∀ i, ⟪e,A (q i)⟫ ≠ 0) : A ∈ good B := by
  let M := (rankOne ℝ e e).comp A
  let a : Spectrum := fun i => ⟪e,A (q i)⟫
  let b : Spectrum := fun i => ⟪e,B (q i)⟫
  have hlim : Tendsto (fun r : ℝ => 1+r) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun r : ℝ => 1+r) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with r hr using lt_add_of_pos_right _ hr
  apply pass A B M
  filter_upwards [hlim.eventually (regular_scalings d a b hrow)] with r hr
  apply subset_closure
  intro t
  apply simple_of_gram _ q d _ hd (hr t)
  let T := A + r • M + t • B
  have hproj (x) : proj e (T x) = proj e (A x) := by
    simp [T, M, hB, proj_self e he]
  have heq (i : Fin 14) : ⟪e,T (q i)⟫ = (1+r)*a i + t*b i := by
    simp only [T, M, a, b, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, rankOne_apply, inner_add_right, real_inner_smul_right, he]
    ring
  intro i j
  rw [split e he, hproj, hproj, hA i j, heq, heq]

private theorem good_of_diag (e : Space) (he : ⟪e,e⟫ = 1) (A B : Endomorphism)
    (hB : ∀ x, proj e (B x) = 0) (q : ONB) (d : Spectrum) (hd : Function.Injective d)
    (hA : Diag e A q d) : A ∈ good B := by
  let M := rankOne ℝ e (∑ i, q i)
  have hM (i : Fin 14) : M (q i) = e := by simp [M, q.inner_eq_ite]
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ⟪e,A (q i)⟫ + r ≠ 0 := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases h : ⟪e,A (q i)⟫ = 0
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [h, zero_add]; exact (show 0 < r from hr).ne'
    have hc : Continuous (fun r : ℝ => ⟪e,A (q i)⟫ + r) := by fun_prop
    exact (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (eventually_ne_nhds (by simpa))
  apply pass A B M
  filter_upwards [h] with r hr
  apply good_of_row e he _ B hB q d hd
  · intro i j
    simpa only [add_apply, smul_apply, hM, map_add,
      map_smul, proj_self e he, smul_zero, add_zero] using hA i j
  · intro i
    simpa only [add_apply, smul_apply, hM,
      inner_add_right, real_inner_smul_right, he, mul_one] using hr i

private theorem split_values (d : Spectrum) (h₀ : ∀ i j, d i = 0 → d j = 0 → i = j) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Function.Injective fun i => (1+r*(i.val:ℝ))^2 * d i := by
  change ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j : Fin 14, (1+r*(i.val:ℝ))^2 * d i =
    (1+r*(j.val:ℝ))^2 * d j → i = j
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  by_cases hij : d i = d j
  · filter_upwards [self_mem_nhdsWithin] with r hr
    intro hs
    by_cases hj : d j = 0
    · exact h₀ _ _ (hij.trans hj) hj
    rw [hij] at hs
    have h := mul_right_cancel₀ hj hs
    have hr' : 0 < r := hr
    have h' : 1+r*(i.val:ℝ) = 1+r*(j.val:ℝ) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp h
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hr'.ne' (add_left_cancel h'))
  have hc (i : Fin 14) : Continuous (fun r : ℝ => (1+r*(i.val:ℝ))^2 * d i) := by fun_prop
  have hn := (((hc i).tendsto 0).sub ((hc j).tendsto 0)).eventually_ne
    (b₂ := 0) (by simpa using sub_ne_zero.mpr hij)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with r hr he using
    False.elim (hr (sub_eq_zero.mpr he))

private theorem good_of_injective (e : Space) (he : ⟪e,e⟫ = 1) (A B : Endomorphism)
    (hB : ∀ x, proj e (B x) = 0) (hin : Function.Injective A) : A ∈ good B := by
  let C := ((proj e).comp A).toLinearMap
  let H := C.isSymmetric_adjoint_comp_self
  let q := H.eigenvectorBasis dim
  let d := H.eigenvalues dim
  have hg : Diag e A q d := by
    intro i j
    change ⟪C (q i), C (q j)⟫ = _
    have hi : LinearMap.adjoint C (C (q i)) = d i • q i := H.apply_eigenvectorBasis dim i
    rw [← LinearMap.adjoint_inner_left, hi, real_inner_smul_left, q.inner_eq_ite]
    split <;> simp
  have hk (i) (hi : d i = 0) : A (q i) = ⟪e,A (q i)⟫ • e := by
    have h : proj e (A (q i)) = 0 := inner_self_eq_zero.mp (by rw [hg i i, ite_eq_left rfl, hi])
    exact sub_eq_zero.mp h
  have h₀ (i j) (hi : d i = 0) (hj : d j = 0) : i = j := by
    by_contra hn
    have h : ⟪e,A (q j)⟫ • q i = ⟪e,A (q i)⟫ • q j := by
      apply hin
      rw [map_smul, map_smul]
      exact (congrArg (⟪e,A (q j)⟫ • ·) (hk i hi)).trans
        ((smul_comm _ _ e).trans (congrArg (⟪e,A (q i)⟫ • ·) (hk j hj).symm))
    have hj' := hk j hj
    rw [no_pair q i j hn _ _ h, zero_smul] at hj'
    exact q.orthonormal.ne_zero j (hin (by rw [hj', map_zero]))
  let M := ∑ i : Fin 14, (i.val:ℝ) • rankOne ℝ (q i) (q i)
  have hM (i : Fin 14) : M (q i) = (i.val:ℝ) • q i := by
    simp [M, sum_apply, q.inner_eq_ite, ite_smul]
  apply pass A B (A.comp M)
  filter_upwards [split_values d h₀] with r hr
  apply good_of_diag e he _ B hB q _ hr
  have hproj (i : Fin 14) : proj e ((A + r • A.comp M) (q i)) =
      (1+r*(i.val:ℝ)) • proj e (A (q i)) := by
    simp [hM, add_smul, mul_smul]
  intro i j
  rw [hproj, hproj, real_inner_smul_left, real_inner_smul_right, hg i j]
  split
  · rename_i heq; subst j; ring
  · ring

theorem all_good (A B : Endomorphism) (hB : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1) :
    A ∈ closure {T : Endomorphism | ∀ t : ℝ, Simple (T + t • B)} := by
  obtain ⟨e,he,hproj⟩ := range_unit B hB
  let P := (-A.toLinearMap).charpoly
  have hv : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ P.roots.toFinset, r ≠ x := by
    refine (Finset.eventually_all _).mpr fun x _ => ?_
    by_cases hx : x = 0
    · subst x
      filter_upwards [self_mem_nhdsWithin] with r hr using (show 0 < r from hr).ne'
    exact (eventually_ne_nhds (Ne.symm hx)).filter_mono nhdsWithin_le_nhds
  apply pass A B (ContinuousLinearMap.id ℝ Space)
  filter_upwards [hv] with r hr
  apply good_of_injective e he _ _ hproj
  apply (LinearMap.ker_eq_bot (f := (A + r • ContinuousLinearMap.id ℝ Space).toLinearMap)).mp
  by_contra h
  apply hr r _ rfl
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    Polynomial.IsRoot, LinearMap.eval_charpoly, sub_neg_eq_add, add_comm]
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h

end Pencil

theorem simple_lines (B : Endomorphism) (hB : Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1) :
    Dense {A | ∀ t : ℝ, Simple (A + t • B)} := fun A => Pencil.all_good A B hB

end CasseseChecks
