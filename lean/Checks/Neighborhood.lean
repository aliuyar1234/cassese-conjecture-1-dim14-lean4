module

public import Checks.LowerForm
public import Checks.Peaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform choice of the constants, in order: cross-quotient bound,
block penalty, then a neighborhood of the zero set of the gap peaks. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks.Seed.Core

open Wall

variable {l : ℕ} {K D : ℝ}

theorem jump_cont {F : Node → Scalar} (h : ContDiff ℝ 2 (Function.uncurry F)) (i j : Fin 14) :
    Continuous (fun p => jump p (F p) i j) := by
  have hc := (family_first h).comp (f := fun p : Node => (p,p.2)) (by fun_prop)
  exact (((factor_cont i).comp continuous_fst).mul (hc.clm_apply continuous_const)).sub
    (((factor_cont j).comp continuous_fst).mul (hc.clm_apply continuous_const))

theorem bil_cont {F : Node → Scalar} (h : ContDiff ℝ 2 (Function.uncurry F)) :
    Continuous (fun z : Node × Spectrum => bil z.1.2 (F z.1) z.2 z.2) := by
  have hc := (family_second h).comp (f := fun z : Node × Spectrum => (z.1,z.1.2)) (by fun_prop)
  exact (hc.clm_apply continuous_snd).clm_apply continuous_snd

theorem grid_cont (l : ℕ) (K : ℝ) (i j : Fin 14) : Continuous (fun p => grid l K p i j) := by
  have hr (i j) : Continuous (fun p => row (-0.002*t p^(l-1)) i j) := by
    unfold row t; split_ifs <;> fun_prop
  exact ((hr i j).add (hr j i)).add continuous_const

theorem table_cont (l : ℕ) (K D : ℝ) (i j : Fin 14) :
    Continuous (fun p => table l K D p i j) := (grid_cont l K i j).add continuous_const

theorem form_cont {F : Node → Table} (h : ∀ i j, Continuous (fun p => F p i j)) :
    Continuous (fun z : Node × Spectrum => form (F z.1) z.2) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((h i j).comp continuous_fst).mul (by fun_prop)).mul (by fun_prop)

theorem weight_cont : Continuous weight := by
  unfold weight scatter high low form; fun_prop

theorem body_cont (l : ℕ) (K : ℝ) : Continuous (Function.uncurry (body l K)) :=
  (bil_cont (base_diff l)).add (form_cont (grid_cont l K))

theorem lower_cont (l : ℕ) (K D : ℝ) : Continuous (Function.uncurry (lowerForm l K D)) :=
  (bil_cont (branch_diff l D)).add (form_cont (table_cont l K D))

def OnTies (l : ℕ) (K : ℝ) : Prop := ∀ i j, i < j → Cross i j → ∀ p, Box p →
  totalPeak l p = 0 → 0 < jump p (base l p) i j + K * sep p i j

def Jumps (l : ℕ) (K D : ℝ) (p : Node) : Prop := ∀ i j, i < j → Cross i j →
  0 ≤ jump p (branch l D p) i j + K * sep p i j

theorem cross_bound (hl : 100 ≤ l) : ∃ K, OnTies l K := by
  suffices ∀ᶠ K in atTop, OnTies l K from this.exists
  unfold OnTies
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    Filter.eventually_all.mpr fun hij => Filter.eventually_all.mpr fun hc => ?_
  have hn (p) (hp : p ∈ {p | Box p}) := add_nonneg (totalPeak_nonneg l p) ((show Box p from hp).order i j hij)
  obtain ⟨A,_,a,ha,h⟩ := dominate compact_box ((totalPeak_cont l).add (sep_cont i j))
    (jump_cont (base_diff l) i j) hn (by
      intro p hp he
      have hb : Box p := hp
      obtain ⟨ht,hs⟩ := (add_eq_zero_iff_of_nonneg (totalPeak_nonneg l p) (hb.order i j hij)).mp he
      exact collision hb (tied_of_zero hb ht) hl hij hc hs)
  filter_upwards [eventually_ge_atTop A] with K hK p hp he
  have he' := h p hp
  rw [Pi.add_apply,he,zero_add] at he'
  exact ha.trans_le (he'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hK (hp.order i j hij)) _))

theorem jumps_near (hK : OnTies l K) (D : ℝ) :
    ∃ δ > (0:ℝ), ∀ p, Box p → totalPeak l p ≤ δ → Jumps l K D p := by
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i < j → Cross i j → ∀ p, Box p → totalPeak l p ≤ δ →
      0 ≤ jump p (branch l D p) i j + K * sep p i j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      Filter.eventually_all.mpr fun hij => Filter.eventually_all.mpr fun hc => ?_
    obtain ⟨a,ha,c,hc',h⟩ := floor_near compact_box (totalPeak_cont l)
      (g := fun p => jump p (branch l D p) i j + K * sep p i j)
      ((jump_cont (branch_diff l D) i j).add (continuous_const.mul (sep_cont i j)))
      (fun p _ => totalPeak_nonneg l p) (by
        intro p hp ht
        rw [branch_tied hp (tied_of_zero hp ht)]; exact hK i j hij hc p hp ht)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)] with δ hδ p hp ht
    exact hc'.le.trans (h p hp (ht.trans (le_of_lt hδ)))
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and he).exists
  exact ⟨δ,hδ,fun p hp ht i j hij hc => h i j hij hc p hp ht⟩

theorem lower_near (hl : 4 ≤ l) (K : ℝ) : ∃ D > (0:ℝ), ∃ δ > (0:ℝ), ∃ c > (0:ℝ),
    ∀ p, Box p → totalPeak l p ≤ δ → ∀ w, Simplex w → c ≤ lowerForm l K D p w := by
  have hS := compact_box.prod compact_simplex
  obtain ⟨D,hD,b,hb,h⟩ := dominate hS (weight_cont.comp continuous_snd) (body_cont l K)
    (fun _ hz => weight_nn hz.2) (fun _ hz he => body_strict hz.1 hl hz.2 he K)
  obtain ⟨δ,hδ,c,hc,hc'⟩ := floor_near hS ((totalPeak_cont l).comp continuous_fst)
    (lower_cont l K D) (fun z _ => totalPeak_nonneg l z.1) (by
      rintro ⟨p,w⟩ ⟨hp,hw⟩ he
      change 0 < lowerForm l K D p w
      rw [lower_tied hp (tied_of_zero hp he)]; exact hb.trans_le (h (p,w) ⟨hp,hw⟩))
  exact ⟨D,hD,δ,hδ,c,hc,fun p hp ht w hw => hc' (p,w) ⟨hp,hw⟩ ht⟩

end CasseseChecks.Seed.Core
