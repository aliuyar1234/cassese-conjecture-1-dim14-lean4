module

public import Checks.BackgroundTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The compact normalized chamber including collisions, and its thin tube. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks

open Shape LiftData

noncomputable def width (s : Spectrum) := s 0 - s 12

structure Cap (s : Spectrum) : Prop where
  top : s 0 = 1
  order : Antitone (fun i => |s i|)
  sign : ∀ i, i ≠ 13 → 0 ≤ s i

structure Tube (s : Spectrum) : Prop extends Cap s where
  near : 99/100 ≤ s 12

variable {s : Spectrum}

theorem Chamber.sorted (hs : Chamber s) : StrictAnti s := by
  intro i j hij
  have h : |s j| < |s i| := hs.1 hij
  rw [abs_of_pos (hs.2 i (by omega))] at h
  exact (abs_lt.mp h).2

theorem Chamber.sum_pos (hs : Chamber s) {i j} (h : i ≠ j) : 0 < s i + s j := by
  rcases h.lt_or_gt with hij|hji
  · have he : |s j| < |s i| := hs.1 hij
    rw [abs_of_pos (hs.2 i (by omega))] at he
    linarith [(abs_lt.mp he).1]
  · have he : |s i| < |s j| := hs.1 hji
    rw [abs_of_pos (hs.2 j (by omega))] at he
    linarith [(abs_lt.mp he).1]

theorem Chamber.sup_eq (hs : Chamber s) : ‖s‖ = s 0 := by
  have hp := (hs.2 0 (by decide)).le
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hp).mpr (fun i => ?_)) ?_
  · simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using hs.1.antitone (Fin.zero_le i)
  · simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using norm_le_pi_norm s 0

theorem Chamber.cap (hs : Chamber s) (he : s 0 = 1) : Cap s :=
  ⟨he, hs.1.antitone, fun i hi => (hs.2 i hi).le⟩

theorem Chamber.normalize (hs : Chamber s) : Chamber (‖s‖⁻¹ • s) ∧ Cap (‖s‖⁻¹ • s) := by
  have hh := hs.2 0 (by decide)
  rw [hs.sup_eq]
  have hn : Chamber ((s 0)⁻¹ • s) := by
    constructor
    · intro i j hij
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_lt_mul_of_pos_left (hs.1 hij) (abs_pos.mpr (inv_pos.mpr hh).ne')
    · exact fun i hi => mul_pos (inv_pos.mpr hh) (hs.2 i hi)
  exact ⟨hn, hn.cap (inv_mul_cancel₀ hh.ne')⟩

theorem Cap.bound (hc : Cap s) (i : Fin 14) : |s i| ≤ 1 := by
  simpa [hc.top] using hc.order (Fin.zero_le i)

theorem Cap.le (hc : Cap s) (i : Fin 14) : s i ≤ 1 := (le_abs_self _).trans (hc.bound i)

theorem Cap.norm (hc : Cap s) : ‖s‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => hc.bound i)) ?_
  simpa [hc.top] using norm_le_pi_norm s 0

theorem compact_cap : IsCompact {s | Cap s} := by
  refine (isCompact_closedBall (0 : Spectrum) 1).of_isClosed_subset ?_ ?_
  · have he : {s | Cap s} = {s : Spectrum | s 0 = 1} ∩
        (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {s : Spectrum | |s j| ≤ |s i|}) ∩
        (⋂ i, ⋂ (_ : i ≠ 13), {s : Spectrum | 0 ≤ s i}) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.top, fun _ _ hij => h.order hij⟩, h.sign⟩,
        fun h => ⟨h.1.1, fun {i j} => h.1.2 i j, h.2⟩⟩
    rw [he]
    exact ((isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply _).abs (continuous_apply _).abs)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _))
  · exact fun s hs => Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans (Cap.norm hs).le)

theorem Cap.sorted (hc : Cap s) : Antitone s := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  have he : |s j| ≤ |s i| := hc.order hij
  rw [abs_of_nonneg (hc.sign i (by omega))] at he
  exact (le_abs_self _).trans he

theorem Cap.width_bounds (hc : Cap s) : 0 ≤ width s ∧ width s ≤ 1 := by
  rw [width, hc.top]
  exact ⟨sub_nonneg.mpr (hc.le 12), sub_le_self _ (hc.sign 12 (by decide))⟩

theorem Cap.range_spread (hc : Cap s) : 2*spread s ≤ width s ∧ width s ≤ 8*spread s := by
  unfold spread width
  constructor <;> linarith only [hc.sorted (show (0 : Fin 14) ≤ 1 by decide),
    hc.sorted (show (1 : Fin 14) ≤ 2 by decide), hc.sorted (show (2 : Fin 14) ≤ 3 by decide),
    hc.sorted (show (3 : Fin 14) ≤ 10 by decide), hc.sorted (show (10 : Fin 14) ≤ 11 by decide),
    hc.sorted (show (11 : Fin 14) ≤ 12 by decide)]

theorem Cap.tube (hc : Cap s) (h : spread s ≤ 1/800) : Tube s := by
  have hb := hc.range_spread.2
  rw [width, hc.top] at hb
  exact ⟨hc, by linarith⟩

theorem Cap.axis_eq (hc : Cap s) (h : 1 ≤ s 12) : s = axis (s 13) := by
  ext i
  by_cases hi : i = 13
  · simp [axis, hi]
  simpa [axis, hi] using le_antisymm (hc.le i) (h.trans (hc.sorted (show i ≤ 12 by omega)))

theorem Cap.part_le (hc : Cap s) (I : Indices) : |part s I| ≤ 1 := by
  rw [part, abs_prod]
  simpa using prod_le_prod₀ (s := I) (f := fun i => |s i|) (g := fun _ => (1:ℝ))
    (fun i _ => abs_nonneg _) (fun i _ => hc.bound i)

theorem Cap.part_index (hc : Cap s) {I : Indices} {i} (h : i ∈ I) : |part s I| ≤ |s i| := by
  rw [part, ← mul_prod_erase _ _ h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hc.part_le _)

theorem Tube.low (ht : Tube s) {i} (hi : i ≠ 13) : 99/100 ≤ s i :=
  ht.near.trans (ht.sorted (show i ≤ 12 by omega))

theorem Tube.no_last (ht : Tube s) {I : Indices} (hi : 13 ∉ I) (hn : I.card ≤ 7) :
    1/2 < part s I := by
  have h := prod_le_prod₀ (s := I) (f := fun _ => (99:ℝ)/100) (g := s)
    (fun _ _ => by norm_num) (fun i h => ht.low (fun e => hi (e ▸ h)))
  rw [prod_const] at h
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < (99/100)^7)
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans h)

namespace Shape

theorem omit_last (I : Indices) : 13 ∉ withoutLast I := by
  unfold withoutLast; split <;> simp_all

theorem without_choice (I : Indices) : withoutLast I = I ∨ withoutLast I = Iᶜ := by
  unfold withoutLast; split <;> simp

theorem choice_mem {I J : Indices} (hi : I ∈ slots) (h : J = I ∨ J = Iᶜ) : J ∈ slots := by
  rcases h with rfl|rfl
  · exact hi
  · exact complement_mem _ hi

theorem across_nonempty {i j} (h : i ≠ j) : (across i j).Nonempty := by
  have hsub : ({i} : Indices) ⊆ ({j} : Indices)ᶜ := by simp [h.symm]
  have hcard : 7 ≤ ({j} : Indices)ᶜ.card := by rw [card_compl, card_singleton, Fintype.card_fin]; decide
  obtain ⟨I,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hsub (by simp) hcard
  exact ⟨I,mem_filter.mpr ⟨mem_slots.mpr h₃,h₁ (mem_singleton_self i),
    mem_compl.mpr (fun hj => mem_compl.mp (h₂ hj) (mem_singleton_self _))⟩⟩

theorem pair_mass (s : Spectrum) {i j I} (hi : I ∈ across i j) :
    mass s I + mass s (exchange i j I) =
      (s i+s j)*(part s (I.erase i) + part s (Iᶜ.erase j)) := by
  have h (k l) (K : Indices) (hK : K ∈ across k l) : mass s K =
      s k*part s (K.erase k) + s l*part s (Kᶜ.erase l) := by
    obtain ⟨hk,hl⟩ := (mem_filter.mp hK).2
    simp only [mass, part, mul_prod_erase _ _ hk, mul_prod_erase _ _ hl]
  obtain ⟨hk,hl⟩ := (mem_filter.mp hi).2
  rw [h i j I hi, h _ _ _ (exchange_mem i j I hi), exchange_erase _ _ _ (mem_compl.mp hl),
    exchange_compl, exchange_erase _ _ _ (by simpa)]
  ring

end Shape
end CasseseChecks
