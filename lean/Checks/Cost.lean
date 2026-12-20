module

public import Checks.Contact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A smooth upper support for `Z`. Freeze the strictly inactive slots at
zero and use the full even powers on all other slots. First work in units of
`r`, with no extra weight on the last slot. -/

@[expose] public section

open Finset Filter Topology

namespace CasseseChecks.Seed.Cost

open Jet LiftData

noncomputable def clip (s : Spectrum) (i : Fin 14) (y : Spectrum) :=
  if d s ≤ s i then (y i-d y)/spread s else 0
noncomputable def poly (k : ℕ) (s y : Spectrum) := ∑ i, clip s i y ^ k
noncomputable def u (s : Spectrum) (i : Fin 14) := max (s i-d s) 0 / spread s

variable {s : Spectrum} {k l : ℕ}

theorem clip_at (s : Spectrum) (i : Fin 14) : clip s i s = u s i := by
  unfold clip u
  split
  · rename_i h; rw [max_eq_left (sub_nonneg.mpr h)]
  · rename_i h; rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_div]

theorem u_bounds (hs : Site s) (i : Fin 14) : 0 ≤ u s i ∧ u s i ≤ 24 := by
  have h₀ : s 0 - d s ≤ 3 * width s := by
    unfold d
    linarith only [hs.cap.total_bounds.2,hs.cap.axis_distance.2,hs.cap.width_bounds.1]
  have hr := hs.pos
  refine ⟨div_nonneg (le_max_right ..) hr.le,(div_le_iff₀ hr).mpr (max_le ?_ (by positivity))⟩
  linarith only [h₀,hs.cap.range_spread.2,hs.cap.sorted (Fin.zero_le i)]

theorem value (hs : Site s) (l : ℕ) : (13*spread s)^(14*l) * poly (14*l) s s = offset l s := by
  rw [poly,offset,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [clip_at,u,← mul_pow,mul_assoc,mul_div_cancel₀ _ hs.pos.ne']

theorem upper (hs : Site s) (l : ℕ) :
    ∀ᶠ y in 𝓝 s, offset l y ≤ (13*spread s)^(14*l) * poly (14*l) s y := by
  have he : ∀ᶠ y in 𝓝 s, ∀ i, s i < d s → y i < d y := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases hi : s i < d s
    · exact (((continuous_apply i).tendsto s).eventually_lt (d_cont.tendsto s) hi).mono fun _ h _ => h
    · simp [hi]
  filter_upwards [he] with y hy
  rw [offset,poly,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow,clip]
  split
  · rw [mul_assoc,mul_div_cancel₀ _ hs.pos.ne']
    by_cases hi : d y ≤ y i
    · rw [max_eq_left (sub_nonneg.mpr hi)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hi)),mul_zero]
      have hh : Even (14*l) := Nat.even_mul.mpr (.inl (by decide))
      rw [← hh.pow_abs (13*(y i - d y))]
      exact pow_le_pow_left₀ le_rfl (abs_nonneg _) _
  · rename_i hi
    rw [max_eq_right (sub_nonpos.mpr (hy i (lt_of_not_ge hi)).le),mul_zero,mul_zero]

theorem clip_diff (hs : Site s) (i) : ContDiffAt ℝ 2 (clip s i) s := by
  unfold clip
  split
  · exact ((contDiffAt_apply ℝ _ _ _).sub (d_diff (deviation_pos hs.chamber hs.cap))).div_const _
  · exact contDiffAt_const

theorem poly_diff (hs : Site s) (k) : ContDiffAt ℝ 2 (poly k s) s :=
  ContDiffAt.sum (fun i _ => (clip_diff hs i).pow k)

theorem clip_grad (hs : Site s) (i j) : spread s * first s (clip s i) j =
    if d s ≤ s i then basis j i - first s d j else 0 := by
  have hr := hs.pos
  unfold clip; split
  · have hd := (d_diff (deviation_pos hs.chamber hs.cap)).differentiableAt (by decide)
    have he : (fun y : Spectrum => (y i-d y)/spread s) = fun y => (spread s)⁻¹ * (y i-d y) := by
      ext; ring
    rw [he,first,fderiv_const_mul ((hasFDerivAt_apply i s).differentiableAt.fun_sub hd),
      smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hr.ne']
    rw [fderiv_fun_sub (hasFDerivAt_apply i s).differentiableAt hd,sub_apply,
      (hasFDerivAt_apply i s).fderiv]; rfl
  · simp [first]

theorem clip_bounds (hs : Site s) (i a b) :
    |spread s * first s (clip s i) a| ≤ 5 ∧ |spread s^2 * second s (clip s i) a b| ≤ 256 := by
  have hr := hs.pos
  constructor
  · rw [clip_grad hs]
    split
    · refine (abs_sub _ _).trans ?_
      have h : |basis a i| ≤ 1 := by unfold basis; rw [Pi.single_apply]; split <;> norm_num
      linarith only [h,slope_bound hs.chamber hs.cap a,(weight_bounds hs.chamber hs.cap a).2]
    · norm_num
  unfold clip; split
  · have hd := d_diff (deviation_pos hs.chamber hs.cap)
    have he : (fun y : Spectrum => (y i-d y)/spread s) = fun y => (spread s)⁻¹ * (y i+(-1)*d y) := by
      ext; ring
    have hm : bil s (fun y => y i) (basis a) (basis b) = 0 := by
      have hi : fderiv ℝ (fun y : Spectrum => y i) = fun _ => ContinuousLinearMap.proj i :=
        funext fun y => (hasFDerivAt_apply i y).fderiv
      simp [bil,hi]
    have hi := contDiffAt_apply (n := 2) ℝ (fun _ => ℝ) i s
    rw [he]
    change |spread s^2 * bil s _ (basis a) (basis b)| ≤ _
    rw [bil_scale (hi.add (contDiffAt_const.mul hd)),bil_add hi (contDiffAt_const.mul hd),
      hm,zero_add,bil_scale hd,neg_one_mul,← mul_assoc,sq,mul_inv_cancel_right₀ hr.ne',
      mul_neg,abs_neg,abs_mul,abs_of_pos hr]
    have ha := weight_bounds hs.chamber hs.cap a
    have hb := weight_bounds hs.chamber hs.cap b
    exact (mul_le_mul_of_nonneg_right (by linarith only [hr,hs.cap.range_spread.1] : spread s ≤ width s)
      (abs_nonneg _)).trans ((hessian_bound hs.chamber hs.cap a b).trans
      ((mul_le_of_le_one_right (by have := ha.1; positivity) hb.2).trans
        (mul_le_of_le_one_right (by norm_num) ha.2)))
  · norm_num [second]

theorem sum_bound {f : Spectrum} {B : ℝ} (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 14*B := by
  refine (abs_sum_le_sum_abs f _).trans ((sum_le_card_nsmul _ _ B (fun i _ => h i)).trans ?_)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

noncomputable def G (k : ℕ) : ℝ := k * (24:ℝ)^(k-1)
noncomputable def H (k : ℕ) : ℝ := k * ((k-1:ℕ):ℝ) * (24:ℝ)^(k-2)

theorem poly_bounds (hs : Site s) (k : ℕ) :
    |poly k s s| ≤ 14*24^k ∧ (∀ a, |spread s * first s (poly k s) a| ≤ 14*(G k*5)) ∧
    ∀ a b, |spread s^2 * second s (poly k s) a b| ≤ 14*(G k*256 + H k*5*5) := by
  have h (i) := clip_diff hs i
  have hg (i) : |(k:ℝ) * clip s i s ^ (k-1)| ≤ G k := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),clip_at,abs_pow,abs_of_nonneg (u_bounds hs _).1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (u_bounds hs _).1 (u_bounds hs _).2 _) (by positivity)
  refine ⟨sum_bound fun i => ?_,fun a => ?_,fun a b => ?_⟩
  · rw [clip_at,abs_pow,abs_of_nonneg (u_bounds hs _).1]
    exact pow_le_pow_left₀ (u_bounds hs _).1 (u_bounds hs _).2 _
  · change |spread s * lin s _ (basis a)| ≤ _
    unfold poly
    rw [lin_sum (F := fun i y => clip s i y ^ k)
      (fun i _ => ((h i).pow k).differentiableAt (by decide)),mul_sum]
    refine sum_bound fun i => ?_
    rw [lin_pow ((h i).differentiableAt (by decide)),mul_left_comm,abs_mul]
    exact mul_le_mul (hg i) (clip_bounds hs i a a).1 (abs_nonneg _) (by unfold G; positivity)
  · change |spread s^2 * bil s _ (basis a) (basis b)| ≤ _
    unfold poly
    rw [bil_sum (F := fun i y => clip s i y ^ k) (fun i _ => (h i).pow k),mul_sum]
    refine sum_bound fun i => ?_
    rw [bil_pow (h i),mul_add,mul_left_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hg i) (clip_bounds hs i a b).2 (abs_nonneg _) (by unfold G; positivity)
    · have hh : |(k:ℝ) * ((k-1:ℕ):ℝ) * clip s i s ^ (k-2)| ≤ H k := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ) * ((k-1:ℕ):ℝ)),
          clip_at,abs_pow,abs_of_nonneg (u_bounds hs _).1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (u_bounds hs _).1 (u_bounds hs _).2 _)
          (by positivity)
      have hu := mul_le_mul (mul_le_mul hh (clip_bounds hs i a b).1 (abs_nonneg _)
        (by unfold H; positivity)) (clip_bounds hs i b a).1 (abs_nonneg _) (by unfold H; positivity)
      rw [← abs_mul,← abs_mul] at hu
      refine le_trans (le_of_eq (congrArg abs ?_)) hu
      change _ = _ * (spread s * lin s _ (basis a)) * (spread s * lin s _ (basis b))
      ring

noncomputable def slope (k : ℕ) (s : Spectrum) (i : Fin 14) := (k:ℝ) * (u s i)^(k-1)

theorem poly_first (hs : Site s) (hk : 2 ≤ k) (a : Fin 14) :
    spread s * first s (poly k s) a = slope k s a - (∑ i, slope k s i) * first s d a := by
  change spread s * lin s _ (basis a) = _
  unfold poly
  rw [lin_sum (F := fun i y => clip s i y ^ k)
    (fun i _ => ((clip_diff hs i).pow k).differentiableAt (by decide)),mul_sum]
  have he (i) : spread s * lin s (fun y => clip s i y ^ k) (basis a) =
      slope k s i * (basis a i - first s d a) := by
    rw [lin_pow ((clip_diff hs i).differentiableAt (by decide)),mul_left_comm]
    change _ * (spread s * first s (clip s i) a) = _
    rw [clip_grad hs,clip_at,slope]
    split
    · rfl
    · rename_i hi
      simp [u,max_eq_right (sub_nonpos.mpr (le_of_not_ge hi)),zero_pow (show k-1 ≠ 0 by omega)]
  simp only [he,mul_sub,sum_sub_distrib,← sum_mul]
  simp [basis,Pi.single_apply,mul_ite]

theorem slope_diff (hs : Site s) (k : ℕ) (i j : Fin 14) :
    |spread s * ((slope k s i - slope k s j)/(s i-s j))| ≤ H k := by
  have hr := hs.pos
  have hu : spread s * |u s i-u s j| ≤ |s i-s j| := by
    rw [u,u,← sub_div,abs_div,abs_of_pos hr,mul_div_cancel₀ _ hr.ne']
    simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (s i-d s) (s j-d s) 0
  have hu' : max |u s i| |u s j| ≤ 24 := by
    rw [abs_of_nonneg (u_bounds hs i).1,abs_of_nonneg (u_bounds hs j).1]
    exact max_le (u_bounds hs i).2 (u_bounds hs j).2
  by_cases he : i = j
  · subst j; simp [H]; positivity
  have hn := abs_pos.mpr (sub_ne_zero.mpr (hs.chamber.sorted.injective.ne he))
  rw [slope,slope,← mul_sub,← mul_div_assoc,abs_div,div_le_iff₀ hn,abs_mul,abs_of_pos hr,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have h := (abs_pow_sub_pow_le (u s i) (u s j) (k-1)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hu' _)
      (by positivity))
  rw [Nat.sub_sub] at h
  unfold H
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ spread s * k by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ (k:ℝ) * ((k-1:ℕ):ℝ) * 24^(k-2) by positivity)]

theorem poly_minus (hs : Site s) (hk : 2 ≤ k) (i j : Fin 14) :
    |spread s^2 * minus s (poly k s) i j| ≤ H k + 14*G k*256 := by
  have he : spread s^2 * minus s (poly k s) i j =
      spread s * ((slope k s i - slope k s j)/(s i-s j)) -
        (∑ a, slope k s a) * (spread s * minus s d i j) := by
    unfold minus
    rw [sq,mul_assoc,mul_div_assoc',mul_sub,poly_first hs hk,poly_first hs hk]
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add (slope_diff hs k i j) ?_)
  have ha (a) : |slope k s a| ≤ G k := by
    rw [slope,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow,abs_of_nonneg (u_bounds hs _).1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (u_bounds hs _).1 (u_bounds hs _).2 _) (by positivity)
  have hi := weight_bounds hs.chamber hs.cap i
  rw [abs_mul,abs_mul (spread s),abs_of_pos hs.pos]
  exact mul_le_mul (sum_bound ha) ((mul_le_mul_of_nonneg_right (by
    linarith only [hs.pos,hs.cap.range_spread.1] : spread s ≤ width s) (abs_nonneg _)).trans
    ((quotient_bound hs.chamber hs.cap i j).trans ((mul_le_of_le_one_right (by have := hi.1; positivity)
      (weight_bounds hs.chamber hs.cap j).2).trans (mul_le_of_le_one_right (by norm_num) hi.2))))
    (by have := hs.pos; positivity) (by unfold G; positivity)

end CasseseChecks.Seed.Cost
