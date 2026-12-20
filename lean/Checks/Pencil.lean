module

public import Checks.Rotations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A diagonal Gram matrix plus a single row. With a generic choice of
the initial row, *every* point of the ensuing matrix line is simple. -/

@[expose] public section

open Filter Topology Finset
open scoped RealInnerProductSpace

namespace CasseseChecks

def Simple (A : Endomorphism) : Prop :=
  Function.Injective fun i : Fin 14 => A.toLinearMap.singularValues i

namespace Pencil

abbrev ONB := OrthonormalBasis (Fin 14) ℝ Space

/-- At a pole `d i`, a repeated eigenvalue for `diag d + z zᵀ` requires
both `z i = 0` and equality to one in the secular sum. The `i`th summand
is zero by Lean's convention for division by zero. -/
def Regular (d z : Spectrum) : Prop := ∀ i, z i = 0 → (∑ j, z j ^ 2 / (d i - d j)) ≠ 1

private theorem fiber (d z : Spectrum) (hd : Function.Injective d) (hr : Regular d z) (a : ℝ) :
    ∃ v : Spectrum, ∀ x : Spectrum,
      (∀ i, (a-d i)*x i = z i * (∑ j, z j * x j)) → ∃ r : ℝ, ∀ i, x i = r * v i := by
  by_cases h : ∃ i, a = d i
  · obtain ⟨i,rfl⟩ := h
    refine ⟨fun j => if j = i then 1 else 0, fun x hx => ?_⟩
    let b := ∑ j, z j * x j
    have h₀ : b = 0 := by
      by_contra hn
      have hi : z i = 0 := (mul_eq_zero.mp (by simpa using (hx i).symm : z i * b = 0)).resolve_right hn
      have hterm (j : Fin 14) : z j * x j = z j^2 / (d i - d j) * b := by
        by_cases hij : i = j
        · subst j; simp [hi]
        have hne := sub_ne_zero.mpr (hd.ne hij)
        field_simp
        linarith only [congrArg (fun w => z j * w) (hx j)]
      apply hr i hi
      apply mul_right_cancel₀ hn
      rw [sum_mul, one_mul]
      exact (sum_congr rfl (fun j _ => (hterm j).symm))
    refine ⟨x i, fun j => ?_⟩
    by_cases hj : j = i
    · subst j; simp
    have h' : (d i - d j)*x j = z j * b := hx j
    rw [h₀, mul_zero] at h'
    simpa [hj] using (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (hd.ne (Ne.symm hj)))
  · refine ⟨fun i => z i / (a - d i), fun x hx => ⟨∑ j, z j * x j, fun i => ?_⟩⟩
    have hne := sub_ne_zero.mpr (show a ≠ d i from fun hi => h ⟨i,hi⟩)
    field_simp
    linarith only [hx i]

theorem no_pair (u : ONB) (i j : Fin 14) (h : i ≠ j) (r s : ℝ)
    (he : r • u i = s • u j) : r = 0 := by
  simpa [real_inner_smul_right, u.inner_eq_ite, h] using congrArg (fun x => ⟪u i, x⟫) he

theorem simple_of_gram (T : Endomorphism) (q : ONB) (d z : Spectrum)
    (hd : Function.Injective d) (hr : Regular d z)
    (hg : ∀ i j, ⟪T (q i), T (q j)⟫ = (if i = j then d i else 0) + z i * z j) : Simple T := by
  let H := T.toLinearMap.isSymmetric_adjoint_comp_self
  let u := H.eigenvectorBasis dim
  let a := H.eigenvalues dim
  have he (k i : Fin 14) : (a k - d i)*⟪q i, u k⟫ = z i * (∑ j, z j * ⟪q j, u k⟫) := by
    have h₁ : ⟪T (q i), T (u k)⟫ = a k * ⟪q i, u k⟫ := by
      have hk : LinearMap.adjoint T.toLinearMap (T (u k)) = a k • u k := H.apply_eigenvectorBasis dim k
      change ⟪T.toLinearMap (q i), T (u k)⟫ = _
      rw [← LinearMap.adjoint_inner_right, hk, real_inner_smul_right]
    have h₂ : ⟪T (q i), T (u k)⟫ = d i * ⟪q i, u k⟫ + z i * (∑ j, z j * ⟪q j, u k⟫) := by
      calc
        _ = ⟪T (q i), T (∑ j, ⟪q j, u k⟫ • q j)⟫ := by rw [q.sum_repr']
        _ = ∑ j, ((if i = j then d i * ⟪q j, u k⟫ else 0) + z i * (z j * ⟪q j, u k⟫)) := by
          rw [map_sum, inner_sum]
          apply sum_congr rfl
          intro j _
          rw [map_smul, real_inner_smul_right, hg]
          split <;> ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
    linarith only [h₁,h₂]
  intro i j h
  change T.toLinearMap.singularValues i = T.toLinearMap.singularValues j at h
  have ha : a i = a j := by
    rw [show a i = _ from (T.toLinearMap.sq_singularValues_fin dim i).symm,
      show a j = _ from (T.toLinearMap.sq_singularValues_fin dim j).symm, h]
  obtain ⟨v,hv⟩ := fiber d z hd hr (a j)
  obtain ⟨r,h₁⟩ := hv (fun k => ⟪q k, u i⟫) (by rw [← ha]; exact he i)
  obtain ⟨s,h₂⟩ := hv (fun k => ⟪q k, u j⟫) (he j)
  let w := ∑ k, v k • q k
  have hu (k : Fin 14) (t : ℝ) (hk : ∀ b, ⟪q b, u k⟫ = t * v b) : u k = t • w := by
    unfold w
    simpa only [hk, smul_sum, mul_smul] using (q.sum_repr' (u k)).symm
  have hi := hu i r h₁
  have hj := hu j s h₂
  by_contra hn
  have hs := no_pair u i j hn s r (by rw [hi, hj, smul_comm s r])
  rw [hs, zero_smul] at hj
  exact u.orthonormal.ne_zero j hj

/-- For a fixed diagonal and a nonzero initial coordinate in each slot,
there are at most finitely many forbidden scalings of the initial row. -/
theorem regular_scalings (d a b : Spectrum) (ha : ∀ i, a i ≠ 0) :
    ∀ᶠ r in 𝓝[>] (1:ℝ), ∀ t : ℝ, Regular d (fun j => r*a j + t*b j) := by
  let z := fun i j => a j - a i / b i * b j
  let K := fun i => ∑ j, z i j ^ 2 / (d i - d j)
  have h : ∀ᶠ r in 𝓝[>] (1:ℝ), ∀ i, r^2 * K i ≠ 1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases he : K i = 1
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [he, mul_one]
      exact (one_lt_pow₀ (show 1 < r from hr) (by decide : (2:ℕ) ≠ 0)).ne'
    have ht : Continuous (fun x : ℝ => x^2*K i) := by fun_prop
    exact (ht.continuousWithinAt (x := 1) (s := Set.Ioi 1)).eventually
      (eventually_ne_nhds (by simpa using he))
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr'
  have hr₀ : r ≠ 0 := (zero_lt_one.trans (show 1 < r from hr')).ne'
  intro t i hzero
  dsimp only at hzero ⊢
  have hb : b i ≠ 0 := by
    intro hbi
    rw [hbi, mul_zero, add_zero] at hzero
    exact mul_ne_zero hr₀ (ha i) hzero
  have ht : t = -(r*a i/b i) := by field_simp; linarith only [hzero]
  have he : ∑ j, (r*a j + t*b j)^2 / (d i - d j) = r^2 * K i := by
    unfold K
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ht]
    unfold z
    ring
  rw [he]
  exact hr i

end Pencil
end CasseseChecks
