module

public import Checks.BaseJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Collision margins in the frozen chart. The estimates include the face
`ω = 0`, where dividing the inequalities by `ω^l` is not available. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Core

open Jet

variable {p : Node} {l : ℕ} {i j : Fin 14}

theorem sum_pos_pow (hp : Box p) (l : ℕ) : 0 < p.1^l + t p^l := by
  have hw := hp.left
  have ht := t_nonneg hp
  rcases hw.eq_or_lt with h|h
  · exact add_pos_of_nonneg_of_pos (by positivity) (pow_pos (by rw [t,← h]; norm_num) _)
  · positivity

theorem base_room (hp : Box p) (l : ℕ) : 0 < base l p p.2 + p.1^l := by
  have hw := hp.left
  have ht := t_nonneg hp
  rw [base_at hp,value]
  linarith only [sum_pos_pow hp l, pow_nonneg ht l,
    mul_le_mul_of_nonneg_left (F_bounds hp).1 (pow_nonneg hw l),
    mul_le_mul_of_nonneg_left (C_bounds hp).1 (pow_nonneg ht l),
    show 0 ≤ (14*l:ℝ)/10*p.1^(l-1)*t p by positivity,
    show 0 ≤ p.1^(l-2)*t p^2 by positivity]

noncomputable def bound (l : ℕ) (p : Node) := 2.01*p.1^l + 0.002*t p^l

theorem m_bound (hp : Box p) (l : ℕ) (hi : i ∈ B) : |m l p i| ≤ bound l p := by
  have hw := hp.left
  have ht := t_nonneg hp
  have ha : 0 ≤ a p.2 i := by unfold a; linarith only [(α_bound p.2 hi).1]
  have ha' : a p.2 i ≤ 1.005 := by unfold a; linarith only [(α_bound p.2 hi).2]
  have hh : |2*a p.2 i*p.2 i| ≤ 2.01 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*a p.2 i)]
    linarith only [ha',mul_le_mul_of_nonneg_left (cube hp hi) ha]
  have hh' : |2*(1/1000:ℝ)*p.2 i| ≤ 0.002 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2*(1/1000))]; linarith only [cube hp hi]
  unfold m bound
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul (t p ^ l),abs_of_nonneg (pow_nonneg hw l),abs_of_nonneg (pow_nonneg ht l)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hh (pow_nonneg hw l)).trans_eq (mul_comm ..))
    ((mul_le_mul_of_nonneg_left hh' (pow_nonneg ht l)).trans_eq (mul_comm ..))

theorem m_mono (hp : Box p) (l : ℕ) (h : p.2 j ≤ p.2 i) : m l p j ≤ m l p i := by
  unfold m a
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [α_mono _ h,h]) (pow_nonneg hp.left _))
    (mul_le_mul_of_nonneg_left (by linarith only [h]) (pow_nonneg (t_nonneg hp) _))

theorem H_lower (hp : Box p) (l : ℕ) : (14*l:ℝ)/10 * p.1^(l-1) ≤ H l p := by
  have hw := hp.left
  have ht := t_nonneg hp
  have hc : 0 ≤ C p.2 := by linarith only [(C_bounds hp).1]
  unfold H; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem m_last (hp : Box p) (hl : 100 ≤ l) (hi : i ∈ B) :
    -0.002*t p^(l-1) * sep p i 13 ≤ m l p i + p.1 * H l p := by
  have he : sep p i 13 = 1 + p.1 * p.2 i := by
    have hn : i ≠ 13 := by revert i; decide
    simp [sep,hp.last,factor,hn]; ring
  have hs : t p ≤ sep p i 13 := by
    rw [he,t]; linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (cube hp hi)).1 hp.left]
  have h₁ : -0.002*t p^(l-1) * sep p i 13 ≤ -0.002*t p^l := by
    have ht := t_nonneg hp
    have h := mul_le_mul_of_nonneg_left hs (pow_nonneg ht (l-1))
    rw [← pow_succ,Nat.sub_add_cancel (by omega)] at h
    linarith only [h]
  have h₂ := mul_le_mul_of_nonneg_left (H_lower hp l) hp.left
  rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega)] at h₂
  have hx : (100:ℝ) ≤ l := by exact_mod_cast hl
  have hm := (abs_le.mp (m_bound hp l hi)).1
  unfold bound at hm
  linarith only [hm,h₁,h₂,mul_le_mul_of_nonneg_right hx (pow_nonneg hp.left l),pow_nonneg hp.left l]

theorem edge_margin (hp : Box p) (hl : 100 ≤ l) (hf : 0.4 ≤ F p.2 p.2) :
    20*bound l p < 14*l * value l p - (t p+2*p.1)*H l p := by
  have hw := hp.left
  have ht := t_nonneg hp
  have h₁ : p.1 * p.1^(l-1) = p.1^l := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h₂ : p.1 * p.1^(l-2) = p.1^(l-1) := by rw [← pow_succ',show l-2+1=l-1 by omega]
  have h₃ : t p * t p^(l-1) = t p^l := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hu : p.1 * t p^(l-1) ≤ p.1^l + t p^l := by
    rcases le_total p.1 (t p) with h|h
    · exact le_add_of_nonneg_of_le (by positivity)
        ((mul_le_mul_of_nonneg_right h (pow_nonneg ht _)).trans_eq h₃)
    · exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h _) hw).trans_eq h₁)
        (by positivity)
  have hx : (100:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨hc,hc'⟩ := C_bounds hp
  have hc₀ : 0 ≤ C p.2 := by linarith only [hc]
  have he : 14*l * value l p - (t p+2*p.1)*H l p =
      14*l*p.1^l*(F p.2 p.2 - 0.2) + ((14*l-1)*14*l/10-4)*p.1^(l-1)*t p +
      (14*l-2)*p.1^(l-2)*t p^2 + 13*l*t p^l*C p.2 - 2*l*p.1*t p^(l-1)*C p.2 := by
    unfold value H
    linear_combination - (28*l:ℝ)/10*h₁ - 4*t p*h₂ - (l:ℝ)*C p.2*h₃
  rw [he,bound]
  have hlin : 0 ≤ ((14*l-1)*14*l/10-4)*p.1^(l-1)*t p :=
    mul_nonneg (mul_nonneg (by nlinarith only [hx]) (pow_nonneg hw _)) ht
  have hsq : 0 ≤ (14*l-2)*p.1^(l-2)*t p^2 :=
    mul_nonneg (mul_nonneg (by linarith only [hx]) (pow_nonneg hw _)) (sq_nonneg _)
  linarith only [sum_pos_pow hp l,pow_nonneg ht l,hlin,hsq,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (l:ℝ)*C p.2 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (l:ℝ)*t p^l by positivity),
    mul_le_mul_of_nonneg_left hc' (show 0 ≤ (l:ℝ)*p.1^l by positivity),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ (l:ℝ)*p.1^l by positivity),
    mul_le_mul_of_nonneg_right hx (pow_nonneg hw l),mul_le_mul_of_nonneg_right hx (pow_nonneg ht l)]

noncomputable def upper (l : ℕ) (p : Node) :=
  (14*l*value l p - t p*H l p - ∑ i ∈ B, (1+p.2 i)*m l p i)/8
noncomputable def lower (l : ℕ) (p : Node) :=
  (-14*l*value l p + (t p+2*p.1)*H l p + ∑ i ∈ B, (p.2 i-1)*m l p i)/6

theorem sum_bound (hp : Box p) (l : ℕ) {f : Fin 14 → ℝ} (hf : ∀ i ∈ B, |f i| ≤ 2) :
    |∑ i ∈ B, f i * m l p i| ≤ 12 * bound l p := by
  apply (abs_sum_le_sum_abs ..).trans
  have h : ∑ i ∈ B, |f i * m l p i| ≤ ∑ _i ∈ B, 2 * bound l p := by
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]; exact mul_le_mul (hf i hi) (m_bound hp l hi) (abs_nonneg _) (by norm_num)
  rw [sum_const,nsmul_eq_mul,show B.card = 6 by decide,Nat.cast_ofNat] at h
  linarith only [h]

theorem lower_sum (hp : Box p) (l : ℕ) :
    |∑ i ∈ B, (p.2 i-1)*m l p i| ≤ 12 * bound l p :=
  sum_bound hp l fun i hi => by rw [abs_le]; constructor <;> linarith only [abs_le.mp (cube hp hi)]

theorem at_edge (hp : Box p) (hl : 100 ≤ l) (hi : i ∈ B) (hx : |p.2 i| = 1) :
    lower l p < m l p i ∧ m l p i < upper l p := by
  have he := edge_margin hp hl (F_edge hp hi hx)
  have hu := sum_bound hp l (f := fun i => 1+p.2 i) fun i hi => by
    rw [abs_le]; constructor <;> linarith only [abs_le.mp (cube hp hi)]
  have hw := hp.left
  have hH := mul_le_mul_of_nonneg_left (H_lower hp l) hw
  have hm := abs_le.mp (m_bound hp l hi)
  unfold upper lower
  constructor
  · linarith only [he,hm,abs_le.mp (lower_sum hp l)]
  · linarith only [he,hm,abs_le.mp hu,hH,show 0 ≤ p.1 * ((14*l:ℝ)/10 * p.1^(l-1)) by positivity]

theorem at_last (hp : Box p) (hl : 100 ≤ l) (hw : p.1 = 1) :
    -(p.1 * H l p) < lower l p := by
  have h := (abs_le.mp (lower_sum hp l)).1
  have hc := last_collision_margin l _ (by exact_mod_cast hl) (F_bounds hp).2
  unfold lower value H
  simp only [bound,t,hw,one_pow,sub_self,zero_pow (by omega : l ≠ 0),
    zero_pow (by omega : l-1 ≠ 0)] at h ⊢
  linarith only [h,hc]

end CasseseChecks.Seed.Core
