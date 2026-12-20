module

public import Checks.WeightedJets
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compactification of the labelled chamber. The affine change of coordinates
is frozen at the point of contact, including its last-slot factor `ω = 1/z`. -/

@[expose] public section

open Filter Finset Topology

namespace CasseseChecks.Seed

open LiftData

section Compact

variable {E : Type} [TopologicalSpace E] {K : Set E}

/-- A penalty that is nonnegative on a compact set suffices if the
unpenalized expression is strictly positive on its zero set. -/
theorem dominate (hK : IsCompact K) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x ∈ K, 0 ≤ f x) (hp : ∀ x ∈ K, f x = 0 → 0 < g x) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ x ∈ K, c ≤ g x + C*f x := by
  have he := hK.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun t x => t < g x ∨ t*(t-g x) < f x) (by
      intro x hx
      rcases (hn x hx).eq_or_lt with h | h
      · exact ((continuous_fst.tendsto _).eventually_lt ((hg.comp continuous_snd).tendsto _)
          (hp x hx h.symm)).mono fun _ hy => .inl hy
      · have ht : Continuous (fun z : ℝ × E => z.1*(z.1-g z.2)) :=
          continuous_fst.mul (continuous_fst.sub (hg.comp continuous_snd))
        exact ((ht.tendsto _).eventually_lt ((hf.comp continuous_snd).tendsto _)
          (by simpa using h)).mono fun _ hy => .inr hy)
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds he)).exists
  refine ⟨t⁻¹,by positivity,t,ht,fun x hx => ?_⟩
  rcases ht' x hx with h|h
  · exact h.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn x hx)))
  · rw [← sub_le_iff_le_add', le_inv_mul_iff₀ ht]
    exact h.le

theorem floor_near (hK : IsCompact K) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x ∈ K, 0 ≤ f x) (hp : ∀ x ∈ K, f x = 0 → 0 < g x) :
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ x ∈ K, f x ≤ δ → c ≤ g x := by
  obtain ⟨C,hC,c,hc,h⟩ := dominate hK hf hg hn hp
  exact ⟨c/2/C, by positivity,c/2,by positivity,fun x hx hh => by
    linarith only [h x hx, (le_div_iff₀ hC).mp hh]⟩

theorem uniform_bound {ι : Type} [Finite ι] (hK : IsCompact K) {f : ι → E → ℝ}
    (hf : ∀ i, Continuous (f i)) : ∃ C > (0:ℝ), ∀ x ∈ K, ∀ i, |f i x| ≤ C := by
  have he : ∀ᶠ C in atTop, ∀ i, ∀ x ∈ K, |f i x| ≤ C := by
    refine Filter.eventually_all.mpr fun i => ?_
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hf i).continuousOn
    exact (eventually_ge_atTop C).mono fun _ h x hx => (Real.norm_eq_abs _).symm.le.trans
      ((hC x hx).trans h)
  obtain ⟨C,h,h'⟩ := ((eventually_gt_atTop 0).and he).exists
  exact ⟨C,h,fun x hx i => h' i x hx⟩

end Compact

abbrev Node := ℝ × Spectrum

noncomputable def factor (ω : ℝ) (i : Fin 14) := if i = 13 then ω else 1
noncomputable def sep (p : Node) (i j : Fin 14) := p.2 i * factor p.1 j - p.2 j * factor p.1 i

theorem factor_cont (i : Fin 14) : Continuous (fun ω => factor ω i) := by
  unfold factor; split <;> fun_prop

theorem sep_cont (i j : Fin 14) : Continuous (fun p => sep p i j) := by
  unfold sep; have := factor_cont i; have := factor_cont j; fun_prop

structure Box (p : Node) : Prop where
  left : 0 ≤ p.1
  right : p.1 ≤ 1
  bound : ∀ i, |p.2 i| ≤ 8
  top : high p.2 = 1
  bot : low p.2 = -1
  last : p.2 13 = -1
  order : ∀ i j, i < j → 0 ≤ sep p i j

theorem compact_box : IsCompact {p | Box p} := by
  refine ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Spectrum) 8)).of_isClosed_subset ?_ ?_
  · have he : {p | Box p} = {p : Node | 0 ≤ p.1} ∩ ({p : Node | p.1 ≤ 1} ∩
        ((⋂ i, {p : Node | |p.2 i| ≤ 8}) ∩ ({p : Node | high p.2 = 1} ∩
        ({p : Node | low p.2 = -1} ∩ ({p : Node | p.2 13 = -1} ∩
          ⋂ i, ⋂ j, ⋂ (_ : i < j), {p | 0 ≤ sep p i j}))))) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h => ⟨h.left,h.right,h.bound,h.top,h.bot,h.last,h.order⟩,
        fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩
    rw [he]
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter ((isClosed_iInter fun i =>
        isClosed_le (by fun_prop) continuous_const).inter ((isClosed_eq (by unfold high; fun_prop)
        continuous_const).inter ((isClosed_eq (by unfold low; fun_prop) continuous_const).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter ?_)))))
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (sep_cont i j)
  · intro p hp
    have h : Box p := hp
    refine ⟨⟨h.left,h.right⟩,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => h.bound i)

abbrev Simplex (w : Spectrum) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

theorem compact_simplex : IsCompact {w | Simplex w} := by
  refine (isCompact_closedBall (0 : Spectrum) 1).of_isClosed_subset ?_ ?_
  · have he : {w | Simplex w} = (⋂ i, {w : Spectrum | 0 ≤ w i}) ∩
        {w : Spectrum | ∑ i, w i = 1} := by ext; simp [Simplex]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rintro w ⟨hw,h⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw i), ← h]
    exact single_le_sum (f := w) (fun i _ => hw i) (mem_univ _)

variable {p : Node}

theorem Box.ordered (h : Box p) {i j : Fin 14} (hi : i ≤ j) (hj : j ≠ 13) :
    p.2 j ≤ p.2 i := by
  rcases hi.eq_or_lt with rfl|hij
  · exact le_rfl
  simpa [sep,factor,hj,show i ≠ 13 by omega] using h.order i j hij

theorem Box.spread (h : Box p) : LiftData.spread p.2 = 1 := by
  change (high p.2-low p.2)/2 = _; rw [h.top,h.bot]; norm_num

theorem Box.mid (h : Box p) : Seed.mid p.2 = 0 := by rw [Seed.mid,h.top,h.bot]; norm_num

noncomputable def height (s : Spectrum) := mid s - s 13
noncomputable def ratio (s : Spectrum) := spread s / height s
noncomputable def pull (s y : Spectrum) (i : Fin 14) :=
  factor (ratio s) i * (y i - mid s) / spread s
noncomputable def node (s : Spectrum) : Node := (ratio s,pull s s)
noncomputable def unitSize (l : ℕ) (s : Spectrum) := (spread s ^ 13 * height s)^l

structure Site (s : Spectrum) : Prop where
  chamber : Chamber s
  cap : Cap s

namespace Site

variable {s : Spectrum} (h : Site s)

include h

theorem pos : 0 < spread s := by linarith only [h.chamber.width_pos,h.cap.range_spread.2]

theorem sizes : spread s ≤ height s ∧ height s ≤ down s 13 ∧ down s 13 ≤ 9*height s := by
  have hr := h.cap.range_spread.2
  have hl := h.cap.sorted (show (12:Fin 14) ≤ 13 by decide)
  have h₀ := h.cap.sorted (show (0:Fin 14) ≤ 1 by decide)
  have h₁ := h.cap.sorted (show (1:Fin 14) ≤ 2 by decide)
  have h₂ := h.cap.sorted (show (2:Fin 14) ≤ 3 by decide)
  have h₃ := h.cap.sorted (show (3:Fin 14) ≤ 10 by decide)
  have h₄ := h.cap.sorted (show (10:Fin 14) ≤ 11 by decide)
  have h₅ := h.cap.sorted (show (11:Fin 14) ≤ 12 by decide)
  unfold width spread at hr
  unfold height mid high low down spread
  constructor
  · linarith only [hl,h₄,h₅]
  constructor
  · linarith only [h₀,h₁,h₂,h₃,h₄,h₅]
  · linarith only [hr,hl,h₀,h₁,h₂,h₃,h₄,h₅]

theorem ht : 0 < height s := h.pos.trans_le h.sizes.1
theorem rat : 0 < ratio s := div_pos h.pos h.ht
theorem rat_le : ratio s ≤ 1 := (div_le_one h.ht).mpr h.sizes.1

theorem factors (i : Fin 14) : 0 < factor (ratio s) i ∧ factor (ratio s) i ≤ 1 ∧
    factor (ratio s) i ≤ 9*weight s i ∧ weight s i ≤ 8*factor (ratio s) i := by
  by_cases hi : i = 13
  · subst i; simp only [factor, ite_true, weight]
    have ht := h.ht
    have hd := ht.trans_le h.sizes.2.1
    refine ⟨h.rat,h.rat_le,?_,?_⟩
    · rw [ratio, ← mul_div_assoc, div_le_div_iff₀ ht hd]
      linarith only [mul_le_mul_of_nonneg_left h.sizes.2.2 h.pos.le,
        mul_le_mul_of_nonneg_right h.cap.range_spread.1 ht.le, mul_pos h.pos ht]
    · rw [ratio, ← mul_div_assoc, div_le_div_iff₀ hd ht]
      linarith only [mul_le_mul_of_nonneg_left h.sizes.2.1 h.pos.le,
        mul_le_mul_of_nonneg_right h.cap.range_spread.2 ht.le]
  · norm_num [factor,weight,hi]

omit h in
theorem separate (i j : Fin 14) : sep (node s) i j =
    factor (ratio s) i * factor (ratio s) j * (s i-s j)/spread s := by
  simp only [sep,node,pull]; ring

theorem strict {i j : Fin 14} (hij : i < j) : 0 < sep (node s) i j := by
  rw [separate]
  exact div_pos (mul_pos (mul_pos (h.factors i).1 (h.factors j).1)
    (sub_pos.mpr (h.chamber.sorted hij))) h.pos

theorem box : Box (node s) := by
  have hr := h.pos
  have ht := h.ht
  have he : (node s).2 13 = -1 := by
    simp only [node,pull,factor,ite_true,ratio,show s 13-mid s = -height s from (neg_sub _ _).symm]
    field_simp
  have ha : (node s).2 0 - (node s).2 12 ≤ 8 := by
    norm_num only [node,pull,factor,show (0:Fin 14) ≠ 13 by decide,show (12:Fin 14) ≠ 13 by decide,
      ite_false,one_mul,← sub_div,sub_sub_sub_cancel_right]
    exact (div_le_iff₀ hr).mpr h.cap.range_spread.2
  have hb : high (node s).2 = 1 ∧ low (node s).2 = -1 := by
    norm_num [node,pull,high,low,factor,mid]
    constructor <;> field_simp <;> unfold spread <;> ring
  have ho (i j : Fin 14) (hij : i ≤ j) (hj : j ≠ 13) : (node s).2 j ≤ (node s).2 i := by
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    simpa [sep,factor,hj,show i ≠ 13 by omega] using (h.strict hij).le
  refine ⟨h.rat.le,h.rat_le,fun i => ?_,hb.1,hb.2,he,fun i j hij => (h.strict hij).le⟩
  by_cases hi : i = 13
  · rw [hi,he]; norm_num
  have hh := hb.1
  have hl := hb.2
  unfold high at hh
  unfold low at hl
  rw [abs_le]
  constructor
  · linarith only [ha,hh,ho 0 1 (by decide) (by decide),ho 0 2 (by decide) (by decide),
      ho 0 3 (by decide) (by decide),ho i 12 (by omega) (by decide)]
  · linarith only [ha,hl,ho 10 12 (by decide) (by decide),ho 11 12 (by decide) (by decide),
      ho 0 i (Fin.zero_le _) hi]

theorem size_pos (l : ℕ) : 0 < unitSize l s := pow_pos (mul_pos (pow_pos h.pos _) h.ht) _

end Site
end CasseseChecks.Seed
