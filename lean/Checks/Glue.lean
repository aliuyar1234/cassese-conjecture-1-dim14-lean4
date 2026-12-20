module

public import Checks.Interior
public import Checks.OuterTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only active exterior branches need to be tested. Compactness lets us
use strict safety or strict inactivity except near a reflection. -/

@[expose] public section

open Filter Topology

namespace CasseseChecks.LiftData

open Shape

variable {l : ℕ} (L : LiftData l) {s : Spectrum} {p : ℝ}

def Overlap (p : ℝ) := ∀ s, Cap s → L.r₀/2 ≤ spread s → spread s ≤ L.r₀ →
  L.inside p s ≤ outside L.η p s

theorem outer_test (hη : L.η < 1) : ∀ᶠ p in 𝓝[>] (7:ℝ), ∀ s, Cap s → Chamber s →
    L.profile p s = outside L.η p s → SpectralTest (exterior L.η p) s := by
  have hP : 0 < P L.η 7 := by norm_num [P,ca,alpha,degree]; linarith
  have hQ : Q L.η 7 = P L.η 7 := by norm_num [Q,cb,P,ca,alpha,degree]
  have hPc : Continuous (P L.η) := by unfold P ca alpha degree; fun_prop
  have hQc : Continuous (Q L.η) := by unfold Q cb alpha degree; fun_prop
  have aux : ∀ᶠ p in 𝓝 (7:ℝ), ∀ s ∈ {x | Cap x}, Cap s → Chamber s →
      L.profile p s = outside L.η p s → 7 < p → p < 8 → 0 ≤ P L.η p → 0 ≤ Q L.η p →
      SpectralTest (exterior L.η p) s := by
    apply compact_cap.eventually_forall_of_forall_eventually
    intro y hy
    change Cap y at hy
    rcases lt_or_ge (y 12) 1 with hlt | ht
    · have h : Q L.η 7 * y 12 < P L.η 7 := by
        rw [hQ]; exact mul_lt_of_lt_one_right hP hlt
      have hf : Continuous (fun z : ℝ × Spectrum => Q L.η z.1*z.2 12) :=
        (hQc.comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
      filter_upwards [(hf.tendsto (7,y)).eventually_lt ((hPc.comp continuous_fst).tendsto _) h]
        with z hz
      exact fun hc hs _ hp hp' _ hq => safe_test hs hc hp hp' L.hη hq hz.le
    have he := hy.axis_eq ht
    rcases ((abs_le.mp (hy.bound 13)).1).eq_or_lt with hz | hz
    · rw [← hz] at he
      rw [he]
      filter_upwards [reflection_test L.hη] with z h
      exact fun hc hs _ hp hp' h₀ _ => h hs hc hp hp' h₀
    have h : outside L.η 7 y < L.profile 7 y := by
      rw [he, outside_axis _ _ _ (hy.bound 13), L.profile_axis _ _ (hy.bound 13)]
      norm_num [alpha,degree]
      linarith only [mul_pos L.hη (show 0 < 1+y 13 by linarith)]
    filter_upwards [((outside_cont L.η).tendsto (7,y)).eventually_lt (L.profile_cont.tendsto _) h]
      with z hz'
    exact fun _ _ h' => (hz'.ne h'.symm).elim
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds aux, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (7:ℝ) < 8 by norm_num)),
    eventually_nhdsWithin_of_eventually_nhds ((hPc.tendsto _).eventually (lt_mem_nhds hP)),
    eventually_nhdsWithin_of_eventually_nhds ((hQc.tendsto _).eventually
      (lt_mem_nhds (hP.trans_eq hQ.symm)))] with p ht hp hp' h₁ h₂
  exact fun s hc hs h => ht s hc hc hs h hp hp' (le_of_lt h₁) (le_of_lt h₂)

theorem below (hs : Chamber s) (hp : 7 ≤ p) : exterior L.η p s ≤ L.profile p s := by
  rw [← exterior_eq hs hp, profile, degree, max_eq_right hp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he (x y w : ℝ) (hw : 0 ≤ w) : y ≤ mix w (max x y) y := by
    unfold mix; linarith only [mul_le_mul_of_nonneg_left (le_max_right x y) hw]
  exact he _ _ _ (le_min zero_le_one (le_max_left _ _))

theorem shape_core (hr : spread s < L.r₀/2) (p : ℝ) :
    L.shape p s = max (L.inside p s) (outside L.η p s) := by
  have hw : 1 ≤ max 0 (2-2*spread s/L.r₀) := by
    refine le_trans ?_ (le_max_right _ _)
    have : 2*spread s/L.r₀ ≤ 1 := (div_le_iff₀ L.hr).mpr (by linarith)
    linarith
  simp [shape,min_eq_left hw,mix]

theorem shape_outer (ho : L.Overlap p) (hc : Cap s) (hr : L.r₀/2 ≤ spread s) :
    L.shape p s = outside L.η p s := by
  rcases le_total (spread s) L.r₀ with h|h
  · simp only [shape, max_eq_right (ho s hc hr h), mix]; ring
  have hw : 2-2*spread s/L.r₀ ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ L.hr).mpr (by linarith))
  simp [shape,max_eq_left hw,mix]

theorem glued_test (hr : L.r₀ ≤ 1/800) (hη : L.η < 1)
    (ho : ∀ᶠ p in 𝓝[>] (7:ℝ), L.Overlap p) (he : ∀ᶠ p in 𝓝[>] (7:ℝ), L.Estimates p) :
    ∀ᶠ p in 𝓝[>] (7:ℝ), ∀ s, Chamber s → s 0 = 1 → SpectralTest (L.profile p) s := by
  filter_upwards [L.outer_test hη, ho, he, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (7:ℝ) < 8 by norm_num))]
    with p htest hglue hest hp hp'
  intro s hs ht
  have hc := hs.cap ht
  have hp₀ : 7 < p := hp
  have hc' : L.profile p s = L.shape p s := by simp [profile,hc.norm]
  by_cases h : L.profile p s = outside L.η p s
  · apply (htest s hc hs h).touch
    · rw [h, ← exterior_eq hs hp₀.le]; simp [hc.norm]
    · exact hs.near.mono fun _ hy => L.below hy hp₀.le
  have h₀ : spread s < L.r₀/2 := lt_of_not_ge fun hy => h (hc'.trans (L.shape_outer hglue hc hy))
  have hh : outside L.η p s ≤ L.inside p s := le_of_not_ge
    fun h' => h (hc'.trans ((L.shape_core h₀ p).trans (max_eq_right h')))
  have hi := L.inner_test hs hc (by linarith [L.hr]) hr hp₀ hp' hest
  refine hi.touch ?_ ?_
  · rw [hc', L.shape_core h₀, max_eq_left hh]; simp [innerProfile,hc.norm]
  · filter_upwards [(spread_cont.continuousAt.tendsto.comp (norm_shift hc)).eventually
      (gt_mem_nhds h₀)] with y hy
    rw [profile, degree, max_eq_right hp₀.le, L.shape_core hy, innerProfile]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

end CasseseChecks.LiftData
