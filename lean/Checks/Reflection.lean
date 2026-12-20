module

public import Checks.Gram
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform positive curvature of the minor term close to a reflection.
The important bound is uniform over directions and over degrees tending to one. -/

@[expose] public section

open Filter Finset Matrix Metric Topology

namespace CasseseChecks.Exterior

private theorem changed {ι : Type*} [Fintype ι] [DecidableEq ι] (s u v : ι → ℝ) (j : ι)
    (hs : ∀ i ≠ j, s i ≠ 0) (hu : u j ≠ 0) (hv : v j ≠ 0)
    (hz : ∀ i ≠ j, u i = 0 ∨ s j = 0) :
    (diagonal s + vecMulVec u v).det ≠ (diagonal s).det := by
  let M := diagonal s
  let c := fun i => if i = j then (0:ℝ) else -u i / u j
  have he : (M.updateRow j (M j + u j • v)).det = (diagonal s + vecMulVec u v).det := by
    apply det_eq_of_forall_row_eq_smul_add_const c j (by simp [c])
    intro i k
    by_cases hi : i = j
    · subst i; simp [M, c, vecMulVec_apply]
    rw [updateRow_ne hi]
    by_cases hk : j = k
    · subst k
      rcases hz i hi with h | h <;> simp [M, c, vecMulVec_apply, hi, h]
      field_simp
      ring
    simp [M, c, vecMulVec_apply, hi, hk]
    field_simp
    ring
  rw [← he, det_updateRow_add, updateRow_eq_self]
  intro h
  have hdet : (M.updateRow j (u j • v)).det = 0 := add_eq_left.mp h
  obtain ⟨x,hx,hzero⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hoff (i) (hi : i ≠ j) : x i = 0 := by
    have heq := congrFun hzero i
    simp only [mulVec, updateRow_ne hi, Pi.zero_apply] at heq
    change (diagonal s *ᵥ x) i = 0 at heq
    rw [mulVec_diagonal] at heq
    exact (mul_eq_zero.mp heq).resolve_left (hs i hi)
  apply hx
  funext i
  by_cases hi : i = j
  · subst i
    have heq := congrFun hzero j
    simp only [mulVec, updateRow_self, dotProduct, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at heq
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hk => by rw [hoff k hk, mul_zero])] at heq
    exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero hu hv)
  exact hoff i hi

/-- At an invertible diagonal matrix every nonzero rank-one direction
changes a seven-minor. Replace a column index `j` by a row index `i` to
detect a nonzero off-diagonal entry `u i * v j`. -/
theorem leading_pos (s u v : Spectrum) (hs : ∀ i, s i ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < leading (diagonal s) (vecMulVec u v) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨i,hi,hij⟩ : ∃ i, u i ≠ 0 ∧ (i = j → ∀ a ≠ j, u a = 0) := by
    by_cases h : ∃ i, i ≠ j ∧ u i ≠ 0
    · obtain ⟨i,h₁,h₂⟩ := h
      exact ⟨i,h₂,fun he => (h₁ he).elim⟩
    push Not at h
    exact ⟨j, fun hz => hu (funext fun a => if ha : a = j then ha.symm ▸ hz else h a ha), fun _ => h⟩
  let omitted := ({i} : Finset (Fin 14)).erase j
  have hsub : ({j} : Finset (Fin 14)) ⊆ omittedᶜ := by simp [omitted]
  have hsize : 7 ≤ omittedᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have h : omitted.card ≤ 1 := (card_le_card (erase_subset _ _)).trans (card_singleton i).le
    omega
  obtain ⟨S,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hsub (by simp) hsize
  let a : S := ⟨j,h₁ (mem_singleton_self _)⟩
  have him (k : S) (h : i = k.val) : i = j := by
    by_contra hn
    exact (mem_compl.mp (h₂ k.prop)) (h ▸ mem_erase.mpr ⟨hn, mem_singleton_self i⟩)
  let p : S → Fin 14 := fun k => if k = a then i else k.val
  let d : S → ℝ := fun k => if p k = k.val then s k else 0
  have hp : p a = i := by simp [p]
  have he : (diagonal s).submatrix p Subtype.val = diagonal d := by
    ext k l
    by_cases h : k = l
    · subst k; simp [diagonal_apply, d]; split <;> simp_all only
    have hkl : p k ≠ l.val := by
      by_cases hk : k = a
      · subst k
        rw [hp]
        exact fun heq => h (Subtype.ext ((him l heq).symm.trans heq))
      simp [p, hk, show k.val ≠ l.val from mt Subtype.ext h]
    simp [hkl, h]
  have hg : entry (diagonal s + vecMulVec u v) S p ≠ entry (diagonal s) S p := by
    change ((diagonal s).submatrix p Subtype.val + vecMulVec (u ∘ p) (v ∘ Subtype.val)).det ≠
      ((diagonal s).submatrix p Subtype.val).det
    rw [he]
    refine changed d (u ∘ p) (v ∘ Subtype.val) a (fun k hk => by simp [d, p, hk, hs])
      (by simp [hp, hi]) hj ?_
    intro k hk
    by_cases h : i = j
    · left; simpa [p, hk] using hij h k.val (fun e => hk (Subtype.ext e))
    · right; simp [d, hp, show i ≠ a.val from h]
  unfold leading
  refine mul_pos (inv_pos.mpr (mul_pos (by norm_num) Shape.slots_pos))
    (sum_pos' (fun _ _ => by positivity) ⟨S, mem_slots.mpr h₃, ?_⟩)
  exact div_pos (sum_pos' (fun _ _ => sq_nonneg _) ⟨p,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hg)⟩)
    (by positivity)

noncomputable def reflection : Mat := diagonal (Shape.axis (-1))

private theorem leading_cont : Continuous (Function.uncurry leading) := by
  unfold Function.uncurry leading
  refine continuous_const.mul (continuous_finsetSum _ fun S _ => ?_)
  refine (continuous_finsetSum _ (fun p _ => ?_)).div_const _
  exact (((continuous_fst.add continuous_snd).matrix_submatrix p Subtype.val).matrix_det.sub
    (continuous_fst.matrix_submatrix p Subtype.val).matrix_det).pow 2

attribute [local irreducible] leading in
/-- Uniformity for unit Euclidean factors, that is, unit Frobenius norm. -/
theorem leading_near : ∃ c > (0:ℝ), ∀ᶠ A in 𝓝 reflection, ∀ u v : Space,
    ‖u‖ = 1 → ‖v‖ = 1 → c ≤ leading A (vecMulVec u.ofLp v.ofLp) := by
  let f := fun (A : Mat) (z : Space × Space) => leading A (vecMulVec z.1.ofLp z.2.ofLp)
  have hc : Continuous (Function.uncurry f) := by
    have ht : Continuous (fun u : Space => u.ofLp) := PiLp.continuous_ofLp _ _
    have hv : Continuous (fun z : Mat × Space × Space => vecMulVec z.2.1.ofLp z.2.2.ofLp) :=
      (ht.comp (continuous_fst.comp continuous_snd)).matrix_vecMulVec
        (ht.comp (continuous_snd.comp continuous_snd))
    exact leading_cont.comp (continuous_fst.prodMk hv)
  have hp (u : Space) (hu : u ∈ sphere 0 1) : u.ofLp ≠ 0 := by
    intro h
    have : u = 0 := by ext i; exact congrFun h i
    simp [this] at hu
  have hK := (isCompact_sphere (0:Space) 1).prod (isCompact_sphere (0:Space) 1)
  have h : Continuous (f reflection) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨c,hc₀,hc₁⟩ := hK.exists_forall_le' h.continuousOn (a := (0:ℝ)) (fun z hz =>
    leading_pos (Shape.axis (-1)) _ _ (fun i => by simp [Shape.axis]; split <;> norm_num)
      (hp _ hz.1) (hp _ hz.2))
  refine ⟨c/2, by positivity, ?_⟩
  have he := hK.eventually_forall_of_forall_eventually (x₀ := reflection)
    (P := fun A z => c/2 < f A z) (fun z hz => (hc.tendsto (reflection,z)).eventually
      (lt_mem_nhds ((half_lt_self hc₀).trans_le (hc₁ z hz))))
  filter_upwards [he] with A hA
  intro u v hu hv
  exact (hA (u,v) ⟨mem_sphere_zero_iff_norm.mpr hu, mem_sphere_zero_iff_norm.mpr hv⟩).le

private theorem quadratic_power (a b c α : ℝ) (hc : 0 < c) (hα : 1 ≤ α) (h₂ : α ≤ 2)
    (h : ∀ t : ℝ, 0 ≤ c + t*b + t^2*a) :
    α*(α-1)*c^(α/2-1)*a ≤ deriv (deriv fun t : ℝ => (c + t*b + t^2*a)^(α/2)) 0 := by
  let Q := fun t : ℝ => c + t*b + t^2*a
  have hq (x : ℝ) : HasDerivAt Q (b+2*x*a) x := by
    simpa [Q] using (((hasDerivAt_id' x).mul_const b).const_add c).fun_add
      (((hasDerivAt_id' x).fun_pow 2).mul_const a)
  have h₀ : Q 0 = c := by simp [Q]
  have hn : Q 0 ≠ 0 := h₀.trans_ne hc.ne'
  have he : (deriv fun t => Q t ^ (α/2)) =ᶠ[𝓝 0]
      fun t => (b+2*t*a)*(α/2)*Q t ^ (α/2-1) := by
    filter_upwards [(hq 0).continuousAt.eventually_ne hn] with t ht
    exact ((hq t).rpow_const (.inl ht)).deriv
  have hd := (((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const a).const_add b).mul_const (α/2)).fun_mul
    ((hq 0).rpow_const (p := α/2-1) (.inl hn))
  have hdisc : b^2 ≤ 4*a*c := sub_nonpos.mp (discrim_le_zero (a := a) (b := b) (c := c)
    (fun t => by linarith only [h t]))
  have hr : c^(α/2-1) = c^(α/2-1-1)*c := by
    rw [Real.rpow_sub_one hc.ne' (α/2-1), div_mul_cancel₀ _ hc.ne']
  change _ ≤ deriv (deriv fun t => Q t ^ (α/2)) 0
  rw [he.deriv_eq, hd.deriv]
  simp only [h₀, hr]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hα)
    (sub_nonneg.mpr h₂)) (Real.rpow_pos_of_pos hc (α/2-1-1)).le) (sub_nonneg.mpr hdisc)]

/-- The coefficient of `t²` controls the curvature even if the first
derivative is large, because the squared norm is nonnegative on the whole line. -/
theorem psi_curvature (A : Mat) (u v : Spectrum) (α : ℝ) (hα : 1 ≤ α) (h₂ : α ≤ 2)
    (hp : 0 < psi A) :
    α*(α-1)*psi A^(α-2)*leading A (vecMulVec u v) ≤
      deriv (deriv fun t : ℝ => psi (A + t • vecMulVec u v)^α) 0 := by
  obtain ⟨b,hb⟩ := psi_line A u v
  have hn (B : Mat) : 0 ≤ psi B := Real.sqrt_nonneg _
  have he : (fun t : ℝ => psi (A + t • vecMulVec u v)^α) =
      fun t : ℝ => (psi A^2 + t*b + t^2*leading A (vecMulVec u v))^(α/2) := by
    funext t
    rw [← hb, ← Real.rpow_natCast_mul (hn _)]
    rw [show (↑(2:ℕ):ℝ)*(α/2) = α by push_cast; ring]
  have h := quadratic_power (leading A (vecMulVec u v)) b (psi A^2) α (by positivity) hα h₂
    (fun t => by rw [← hb]; exact sq_nonneg _)
  rw [← Real.rpow_natCast_mul hp.le, show (↑(2:ℕ):ℝ)*(α/2-1) = α-2 by push_cast; ring] at h
  rwa [he]

end CasseseChecks.Exterior
