module

public import Checks.Contact
public import Checks.Seed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Support the twelfth norm in its squared arguments by a linear functional.
This gives a quadratic lower support as a function of the six entries and
the two block means, with exact contact at the normalized point. -/

@[expose] public section

open Finset

namespace CasseseChecks.Seed.Core

open LiftData

abbrev topBlock : Finset (Fin 14) := {0,1,2,3}
abbrev botBlock : Finset (Fin 14) := {10,11,12}
abbrev B : Finset (Fin 14) := {4,5,6,7,8,9}

theorem blocks (i : Fin 14) : i ∈ topBlock ∨ i ∈ B ∨ i ∈ botBlock ∨ i = 13 := by
  revert i; decide

theorem in_B {i : Fin 14} (hi : i ∈ B) : 4 ≤ i ∧ i ≤ 9 := by
  revert i; decide

theorem cube {p : Node} (hp : Box p) {i : Fin 14} (hi : i ∈ B) : |p.2 i| ≤ 1 := by
  obtain ⟨ha,hb⟩ := in_B hi
  have ht := hp.top
  have hl := hp.bot
  unfold high at ht
  unfold low at hl
  rw [abs_le]
  constructor
  · linarith only [hl,hp.ordered (show i ≤ 10 by omega) (by decide),
      hp.ordered (show i ≤ 11 by omega) (by decide), hp.ordered (show i ≤ 12 by omega) (by decide)]
  · have hs (j) (h : j ≤ i) := hp.ordered h (show i ≠ 13 by omega)
    linarith only [ht,hs 0 (by omega),hs 1 (by omega),hs 2 (by omega),hs 3 (by omega)]

noncomputable def R (x : Spectrum) := root 1 (∑ i ∈ B, x i ^ 24)
noncomputable def α (x : Spectrum) (i : Fin 14) := x i ^ 22 / R x ^ 11
noncomputable def α₀ (x : Spectrum) : ℝ := (1/3)^12 / R x ^ 11
noncomputable def Q (c : ℝ) (a : Spectrum) (y : Spectrum) :=
  c * spread y ^ 2 + ∑ i ∈ B, a i * (y i - mid y)^2
noncomputable def F (x : Spectrum) := Q (α₀ x - 3/5) (fun i => α x i + 1/200)
noncomputable def C := Q 1 (fun _ => 1/1000)

theorem R_pos (x : Spectrum) : 0 < R x := by unfold R root; positivity

theorem R_pow (x : Spectrum) : R x ^ 12 = (1/3)^12 + ∑ i ∈ B, x i ^ 24 := by
  simp only [R,root,one_pow,mul_one]
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 12)
    (by positivity : 0 ≤ (1/3)^12 + ∑ i ∈ B, x i ^ 24) (by decide)

theorem R_diff : ContDiff ℝ 2 R := by
  unfold R root
  exact ContDiff.rpow_const_of_ne (by fun_prop) (fun x => by positivity)

theorem α_bound (x : Spectrum) {i : Fin 14} (hi : i ∈ B) : 0 ≤ α x i ∧ α x i ≤ 1 := by
  have hr := R_pos x
  have h : x i ^ 2 ≤ R x := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) hr.le (by decide : 12 ≠ 0)).mp
    rw [R_pow,← pow_mul]
    exact le_add_of_nonneg_of_le (by positivity) (single_le_sum (f := fun i => x i ^ 24)
      (fun _ _ => by positivity) hi)
  refine ⟨by unfold α; positivity,(div_le_one (by positivity : 0 < R x ^ 11)).mpr ?_⟩
  exact (pow_mul (x i) 2 11).le.trans (pow_le_pow_left₀ (sq_nonneg _) h 11)

theorem α_mono (x : Spectrum) {i j : Fin 14} (h : x j ≤ x i) : α x j * x j ≤ α x i * x i := by
  simp only [α,div_mul_eq_mul_div,← pow_succ]
  exact div_le_div_of_nonneg_right ((show Odd 23 by decide).strictMono_pow.monotone h)
    (pow_nonneg (R_pos x).le _)

private theorem young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^11*b ≤ 11/12*a^12 + 1/12*b^12 := by
  have h := Real.young_inequality_of_nonneg (pow_nonneg ha 11) hb
    (show Real.HolderConjugate (12/11) 12 by rw [Real.holderConjugate_iff]; norm_num)
  rw [← Real.rpow_natCast_mul ha,show (↑(11:ℕ):ℝ)*(12/11) = ↑(12:ℕ) by norm_num,
    Real.rpow_natCast,show (12:ℝ) = ↑(12:ℕ) from rfl,Real.rpow_natCast] at h
  linarith only [h]

private theorem holder {a b : Spectrum} {a₀ b₀ S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : S^12 = a₀^12 + ∑ i ∈ B, a i^12) (ht : T^12 = b₀^12 + ∑ i ∈ B, b i^12) :
    a₀^11*b₀ + (∑ i ∈ B, a i^11*b i) ≤ S^11*T := by
  have h := add_le_add (young (div_nonneg ha₀ hS.le) (div_nonneg hb₀ hT.le))
    (sum_le_sum (s := B) (fun i _ => young (div_nonneg (ha i) hS.le) (div_nonneg (hb i) hT.le)))
  have hd (x y : ℝ) : x/S^11 * (y/T) = (x*y)/(S^11*T) := div_mul_div_comm ..
  simp only [div_pow,hd,sum_add_distrib,← mul_sum,← sum_div,← add_div] at h
  have he : (a₀^11*b₀ + ∑ i ∈ B, a i^11*b i)/(S^11*T) ≤ 1 := by
    have h₁ := (div_self (show S^12 ≠ 0 by positivity))
    have h₂ := (div_self (show T^12 ≠ 0 by positivity))
    nth_rw 1 [hs] at h₁
    nth_rw 1 [ht] at h₂
    rw [add_div] at h₁ h₂
    linarith only [h,h₁,h₂]
  exact (div_le_one (by positivity)).mp he

theorem root_support (x y : Spectrum) (hr : 0 < spread y) :
    Q (α₀ x) (α x) y ≤ root (spread y) (moment 24 y) := by
  let r := spread y
  let T := root r (moment 24 y)
  have hT : 0 < T := by unfold T r root moment; positivity
  have h₁ : R x^12 = (1/3)^12 + ∑ i ∈ B, (x i ^ 2)^12 := by
    simp only [← pow_mul]; exact R_pow x
  have h₂ : T^12 = (r^2/3)^12 + ∑ i ∈ B, ((y i-mid y)^2)^12 := by
    have hr' : 0 < r := hr
    have h := Real.rpow_inv_natCast_pow (n := 12)
      (by unfold moment; positivity : 0 ≤ (1/3)^12*r^24 + moment 24 y) (by decide)
    rw [Nat.cast_ofNat] at h
    rw [show T^12 = _ from h,show (1/3)^12*r^24 = (r^2/3)^12 by ring]
    simp only [← pow_mul]; rfl
  have h := holder (a := fun i => (x i)^2) (b := fun i => (y i-mid y)^2) (R_pos x) hT
    (by norm_num) (by positivity) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) h₁ h₂
  simp only [← pow_mul] at h
  unfold Q α₀ α
  simp only [div_mul_eq_mul_div,← sum_div,← add_div]
  apply (div_le_iff₀' (pow_pos (R_pos x) _)).mpr
  change _ ≤ R x ^ 11 * T
  unfold r at h; linarith only [h]

theorem F_eq (x y : Spectrum) : F x y = Q (α₀ x) (α x) y - 3/5*spread y^2 + moment 2 y / 200 := by
  simp only [F,Q,moment,add_mul,sum_add_distrib,← mul_sum]; ring

theorem C_eq (y : Spectrum) : C y = spread y^2 + moment 2 y / 1000 := by
  simp only [C,Q,moment,← mul_sum]; ring

theorem F_at {p : Node} (hp : Box p) :
    F p.2 p.2 = R p.2 - 3/5 + (∑ i ∈ B, p.2 i ^ 2)/200 := by
  have he : Q (α₀ p.2) (α p.2) p.2 = R p.2 := by
    simp only [Q,α₀,α,hp.spread,hp.mid,sub_zero,one_pow,mul_one,div_mul_eq_mul_div,← pow_add,
      ← sum_div,← add_div]
    rw [div_eq_iff (pow_pos (R_pos p.2) _).ne',← pow_succ', R_pow]
  rw [F_eq,he,hp.spread,moment,hp.mid]; simp

theorem C_at {p : Node} (hp : Box p) : C p.2 = 1 + (∑ i ∈ B, p.2 i ^ 2)/1000 := by
  rw [C_eq,hp.spread,moment,hp.mid]; simp

theorem C_bounds {p : Node} (hp : Box p) : 1 ≤ C p.2 ∧ C p.2 ≤ 1.006 := by
  have hu : ∑ i ∈ B, p.2 i ^ 2 ≤ ∑ _i ∈ B, (1:ℝ) := sum_le_sum fun i hi =>
    by simpa using sq_le_sq.mpr (show |p.2 i| ≤ |(1:ℝ)| by simpa using cube hp hi)
  rw [sum_const,nsmul_eq_mul,show B.card = 6 by decide,Nat.cast_ofNat] at hu
  rw [C_at hp]
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [hu]⟩

private def index (i : Fin 6) : Fin 14 := ⟨i.val + 4,by omega⟩

private theorem six (x : Spectrum) (k : ℕ) : ∑ i ∈ B, x i ^ k = ∑ i, x (index i) ^ k := by
  norm_num [Fin.sum_univ_succ,B,index]

theorem F_bounds {p : Node} (hp : Box p) : -3/5 ≤ F p.2 p.2 ∧ F p.2 p.2 ≤ 0.65 := by
  rw [F_at hp]
  refine ⟨by linarith only [R_pos p.2,show 0 ≤ ∑ i ∈ B, p.2 i ^ 2 by positivity],?_⟩
  simp only [R,root,one_pow,mul_one,one_div,six]
  exact cube_upper (fun i => p.2 (index i)) (fun i => cube hp (by revert i; decide))

theorem F_edge {p : Node} (hp : Box p) {i} (hi : i ∈ B) (hx : |p.2 i| = 1) :
    0.4 ≤ F p.2 p.2 := by
  obtain ⟨j,rfl⟩ : ∃ j, index j = i := by clear hx; revert i; decide
  rw [F_at hp]
  simp only [R,root,one_pow,mul_one,one_div,six]
  exact cube_edge (fun i => p.2 (index i)) j hx

end CasseseChecks.Seed.Core
