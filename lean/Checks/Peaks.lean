module

public import Checks.TrialBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compact interval maxima, including closed gaps and the face `ω=0`. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks.Seed.Wall

open LiftData

abbrev J : Finset (Fin 13) := {0,1,2,10,11}

noncomputable def probe (j : Fin 13) (p : Node) (x : ℝ) :=
  |prod (p,p.2 j.succ + x * (p.2 j.castSucc - p.2 j.succ))|

noncomputable def peak (j : Fin 13) (p : Node) := sSup (probe j p '' Set.Icc 0 1)
noncomputable def totalPeak (l : ℕ) (p : Node) := ∑ j ∈ J, peak j p ^ l

theorem probe_cont (j : Fin 13) : Continuous (Function.uncurry (probe j)) :=
  (prod_diff.continuous.comp (f := fun z : Node × ℝ =>
    (z.1,z.1.2 j.succ + z.2 * (z.1.2 j.castSucc - z.1.2 j.succ))) (by fun_prop)).abs

theorem totalPeak_cont (l : ℕ) : Continuous (totalPeak l) :=
  continuous_finsetSum _ fun j _ => (isCompact_Icc.continuous_sSup (probe_cont j)).pow _

theorem best (j : Fin 13) (p : Node) : ∃ x ∈ Set.Icc (0:ℝ) 1,
    peak j p = probe j p x ∧ ∀ y ∈ Set.Icc 0 1, probe j p y ≤ probe j p x :=
  isCompact_Icc.exists_sSup_image_eq_and_ge (Set.nonempty_Icc.mpr zero_le_one)
    (((probe_cont j).comp (f := fun x => (p,x)) (by fun_prop)).continuousOn)

theorem peak_nonneg (j : Fin 13) (p : Node) : 0 ≤ peak j p := by
  obtain ⟨_,_,he,_⟩ := best j p
  rw [he]; exact abs_nonneg _

theorem totalPeak_nonneg (l : ℕ) (p : Node) : 0 ≤ totalPeak l p :=
  sum_nonneg (fun i _ => pow_nonneg (peak_nonneg i p) _)

variable {p : Node} {j : Fin 13} {t : ℝ} {s : Spectrum}

theorem ends (hj : j ∈ J) : j.castSucc ≠ 13 ∧ j.succ ≠ 13 := by
  simp only [J,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide

theorem le_peak (ha : p.2 j.succ < t) (hb : t < p.2 j.castSucc) :
    |prod (p,t)| ≤ peak j p := by
  obtain ⟨x,_,he,h⟩ := best j p
  have hd := sub_pos.mpr (ha.trans hb)
  have hy : (t-p.2 j.succ)/(p.2 j.castSucc-p.2 j.succ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha.le) hd.le,(div_le_one hd).mpr (sub_le_sub_right hb.le _)⟩
  have hw := h _ hy
  rw [probe,div_mul_cancel₀ _ hd.ne',add_sub_cancel] at hw
  rwa [he]

theorem peak_pos (hp : Box p) (hj : j ∈ J) (h : p.2 j.succ < p.2 j.castSucc) :
    0 < peak j p := by
  obtain ⟨t,ha,hb⟩ := exists_between h
  refine lt_of_lt_of_le (abs_pos.mpr ?_) (le_peak ha hb)
  apply prod_ne_zero_iff.mpr
  intro i _
  by_cases hi : i = 13
  · subst i
    have hz := hp.order j.succ 13 (Fin.lt_last_iff_ne_last.mpr (ends hj).2)
    simp only [entry,b,sep,factor,(ends hj).2,ite_false,ite_true,mul_one] at hz ⊢
    rcases hp.left.eq_or_lt with h₀ | h₀
    · rw [← h₀,hp.last]; norm_num
    · exact ne_of_gt (by linarith only [hz,mul_lt_mul_of_pos_left ha h₀])
  simp only [entry,b,factor,hi,ite_false,one_mul]
  by_cases hh : i ≤ j.castSucc
  · exact (sub_neg.mpr (hb.trans_le (hp.ordered hh (ends hj).1))).ne
  · exact (sub_pos.mpr ((hp.ordered (Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hh)) hi).trans_lt ha)).ne'

theorem tied_of_zero {l : ℕ} (hp : Box p) (hz : totalPeak l p = 0) : Tied p.2 := by
  have he (j) (hj : j ∈ J) : p.2 j.castSucc = p.2 j.succ := by
    have hw := (sum_eq_zero_iff_of_nonneg (f := fun i => peak i p ^ l) (s := J)
      (fun i _ => pow_nonneg (peak_nonneg i p) l)).mp hz j hj
    exact (hp.ordered Fin.castSucc_lt_succ.le (ends hj).2).eq_or_lt.resolve_right
      (fun h => (pow_pos (peak_pos hp hj h) l).ne' hw) |>.symm
  exact ⟨he 0 (by decide),he 1 (by decide),he 2 (by decide),he 10 (by decide),he 11 (by decide)⟩

theorem stationary (hp : Box p) (hj : j ∈ J) (h : p.2 j.succ < p.2 j.castSucc) :
    ∃ t, p.2 j.succ < t ∧ t < p.2 j.castSucc ∧ peak j p = |prod (p,t)| ∧
      ∃ σ ∈ Set.Icc (-1:ℝ) 1, Stationary (p,t) σ := by
  obtain ⟨x,hx,he,_⟩ := best j p
  let t := p.2 j.succ + x*(p.2 j.castSucc-p.2 j.succ)
  change peak j p = |prod (p,t)| at he
  have hn : prod (p,t) ≠ 0 := abs_pos.mp (he ▸ peak_pos hp hj h)
  have hne (i) (hi : i ≠ 13) : t ≠ p.2 i := by
    simpa [entry,b,factor,hi,sub_ne_zero] using (prod_ne_zero_iff.mp hn i (mem_univ _))
  have ha : p.2 j.succ < t := lt_of_le_of_ne (le_add_of_nonneg_right
    (mul_nonneg hx.1 (sub_nonneg.mpr h.le))) (hne _ (ends hj).2).symm
  have hb : t < p.2 j.castSucc := lt_of_le_of_ne (by
    unfold t; linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h.le) hx.2]) (hne _ (ends hj).1)
  obtain ⟨σ,hσ,h₀,h₁⟩ : ∃ σ ∈ Set.Icc (-1:ℝ) 1, σ ≠ 0 ∧ σ * prod (p,t) = |prod (p,t)| := by
    rcases hn.lt_or_gt with hl|hl
    · exact ⟨-1,by norm_num,by norm_num,by rw [abs_of_neg hl,neg_one_mul]⟩
    · exact ⟨1,by norm_num,by norm_num,by rw [abs_of_pos hl,one_mul]⟩
  refine ⟨t,ha,hb,he,σ,hσ,hn,h₁,?_⟩
  have hm : IsLocalMax (fun u => σ * prod (p,u)) t := by
    filter_upwards [Ioo_mem_nhds ha hb] with u hu
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hσ)).trans
      ((le_peak hu.1 hu.2).trans_eq (he.trans h₁.symm))))
  have hd := HasDerivAt.fun_finsetProd (u := univ) (f := fun i x => entry (p,x) i)
    (f' := b (p,t)) (fun i _ => by
      simpa [entry,b] using (((hasDerivAt_id' t).const_mul (b (p,t) i)).sub_const (p.2 i)))
  apply mul_left_cancel₀ h₀
  rw [mul_zero]
  exact hm.hasDerivAt_eq_zero (hd.const_mul σ)

theorem rescale_probe (hs : Site s) (hj : j ∈ J) (y : Spectrum) (x : ℝ) :
    atGap j y x = (spread s^13 * height s) * probe j (ratio s,pull s y) x := by
  let q := fun i : Fin 14 => if i = 13 then height s else spread s
  have he : ∏ i, q i = spread s^13 * height s := by
    rw [← prod_erase_mul _ _ (mem_univ (13:Fin 14))]
    have ht : (∏ i ∈ univ.erase (13:Fin 14), q i) = ∏ _i ∈ univ.erase (13:Fin 14), spread s :=
      prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [ht,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; simp [q]
  have hr := hs.pos
  have ha := hs.ht
  let p : Node := (ratio s,pull s y)
  let m : Mark := (p,p.2 j.succ+x*(p.2 j.castSucc-p.2 j.succ))
  have hh (i) : y j.succ + x * (y j.castSucc - y j.succ) - y i = q i * entry m i := by
    by_cases hi : i = 13 <;> simp only [m,p,q,entry,b,pull,factor,hi,(ends hj).1,(ends hj).2,
      ite_true,ite_false,ratio] <;> field_simp <;> ring
  simp only [atGap,hh,prod_mul_distrib,he,abs_mul,abs_of_pos (mul_pos (pow_pos hr 13) ha)]
  rfl

theorem rescale_peak (hs : Site s) (hj : j ∈ J) (y : Spectrum) (l : ℕ) :
    gap j y ^ l = unitSize l s * peak j (ratio s,pull s y) ^ l := by
  obtain ⟨x,hx,h₁,h₂⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (f := atGap j y) (by unfold atGap; fun_prop)
  obtain ⟨z,hz,h₃,h₄⟩ := best j (ratio s,pull s y)
  rw [unitSize,← mul_pow,gap,h₁,h₃,← rescale_probe hs hj]
  congr 1
  refine le_antisymm ?_ (h₂ z hz)
  rw [rescale_probe hs hj,rescale_probe hs hj]
  exact mul_le_mul_of_nonneg_left (h₄ x hx) (mul_pos (pow_pos hs.pos _) hs.ht).le

theorem total_eq (hs : Site s) (l : ℕ) : walls l s = unitSize l s * totalPeak l (node s) := by
  rw [walls,totalPeak,mul_sum]; exact sum_congr rfl fun j hj => rescale_peak hs hj s l

theorem piece_contact (hs : Site s) (hj : j ∈ J) (l : ℕ) {σ : ℝ}
    (ha : (node s).2 j.succ < t) (hb : t < (node s).2 j.castSucc)
    (he : peak j (node s) = |prod (node s,t)|) (hσ : σ ∈ Set.Icc (-1:ℝ) 1)
    (hz : Stationary (node s,t) σ) :
    Contact l s (piece l ((node s,t),σ)) (fun y => gap j y ^ l) := by
  let T := trial (node s,t)
  let R := fun x => prod ((ratio s,x), T x)
  have ht : T (node s).2 = t := trial_at (node s,t)
  have h₀ : σ * R (node s).2 = peak j (node s) := by unfold R; rw [ht,he]; exact hz.sign
  refine ⟨?_,?_⟩
  · change unitSize l s * (σ * R (node s).2)^l = _
    rw [h₀,rescale_peak hs hj]; rfl
  have hT : Continuous T := trial_diff.continuous.comp (f := fun y => ((node s,t),y)) (by fun_prop)
  have hR : Continuous R := prod_diff.continuous.comp (f := fun x => ((ratio s,x),T x)) (by fun_prop)
  have hp := (pull_smooth s).continuous.tendsto s
  have ha' := hp.eventually ((continuous_apply j.succ).tendsto _ |>.eventually_lt (hT.tendsto _)
    (show (node s).2 j.succ < T (node s).2 by rwa [ht]))
  have hb' := hp.eventually ((hT.tendsto _).eventually_lt ((continuous_apply j.castSucc).tendsto _)
    (show T (node s).2 < (node s).2 j.castSucc by rwa [ht]))
  have hr := hp.eventually ((continuous_const.mul hR).tendsto _ |>.eventually (lt_mem_nhds
    (show 0 < σ * R (node s).2 by rw [h₀,he]; exact abs_pos.mpr hz.ne)))
  filter_upwards [ha',hb',hr] with y hy hy' hy₀
  rw [rescale_peak hs hj]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hy₀) ?_ _) (hs.size_pos l).le
  have hu : σ * R (pull s y) ≤ |R (pull s y)| := (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hσ)))
  exact hu.trans (le_peak hy hy')

theorem model {l : ℕ} (hl : 2 ≤ l) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∃ a > (0:ℝ), ∀ s, Site s → Model l s C 0 (walls l) ∧
      (δ ≤ totalPeak l (node s) → Model l s C a (walls l)) := by
  obtain ⟨C,hC,K,hK,h⟩ := piece_bounds hl (show 0 < δ/10 by positivity)
  refine ⟨5*C,by positivity,δ/2/K,by positivity,fun s hs => ?_⟩
  let A := fun i => max 0 ((peak i (node s)^l-δ/10)/K)
  have hi (i) (hi : i ∈ J) : Model l s C (A i) (fun y => gap i y ^ l) := by
    have hd : (node s).2 i.succ < (node s).2 i.castSucc := by
      have hw := hs.strict (i := i.castSucc) (j := i.succ) Fin.castSucc_lt_succ
      simpa [sep,factor,(ends hi).1,(ends hi).2] using hw
    obtain ⟨t,ha,hb,he,σ,hσ,hz⟩ := stationary hs.box hi hd
    have hm : (node s,t) ∈ marks := ⟨hs.box,((abs_le.mp (hs.box.bound _)).1.trans ha.le),
      hb.le.trans (abs_le.mp (hs.box.bound _)).2⟩
    refine ⟨_,?_,piece_contact hs hi l ha hb he hσ hz⟩
    unfold A; rw [he]
    refine h _ hm σ hσ hz fun a b hab => ?_
    rcases hab.lt_or_gt with ha|ha
    · exact (hs.strict ha).ne'
    · exact (sub_ne_zero.mpr (ne_of_lt (sub_pos.mp (hs.strict ha))))
  have ht := Model.sum (I := J) (H := fun i y => gap i y ^ l) (B := fun _ => C) (c := A) hi
  rw [sum_const,nsmul_eq_mul,show J.card = 5 by decide,Nat.cast_ofNat] at ht
  refine ⟨ht.relax le_rfl (sum_nonneg fun _ _ => le_max_left ..), fun hw => ht.relax le_rfl ?_⟩
  refine le_trans ?_ (sum_le_sum (s := J) fun i _ => le_max_right 0 ((peak i (node s)^l-δ/10)/K))
  rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,show J.card = 5 by decide,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by unfold totalPeak at hw; linarith only [hw]) hK.le

end CasseseChecks.Seed.Wall
