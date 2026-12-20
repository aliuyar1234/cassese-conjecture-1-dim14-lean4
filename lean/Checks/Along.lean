module

public import Checks.Blowup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Labelled second variations in a fixed direction. Keeping the directional
calculation separate from the divided differences avoids diagonalizing at a tie. -/

@[expose] public section

open Filter Finset Topology

namespace CasseseChecks.Seed

open Jet

abbrev Scalar := Spectrum → ℝ
noncomputable def lin (x : Spectrum) (f : Scalar) (v : Spectrum) := fderiv ℝ f x v
noncomputable def bil (x : Spectrum) (f : Scalar) (v w : Spectrum) :=
  fderiv ℝ (fderiv ℝ f) x v w
noncomputable def basis (i : Fin 14) : Spectrum := Pi.single i 1

structure Along (x v : Spectrum) (f : Scalar) (a b c : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  val : f x = a
  slope : lin x f v = b
  curve : bil x f v v = c

variable {x v w : Spectrum} {f g : Scalar} {a b c d e k : ℝ}

theorem lin_diff (h : ContDiffAt ℝ 2 f x) (v : Spectrum) :
    DifferentiableAt ℝ (fun y => lin y f v) x :=
  (h.fderiv_right (m := 1) (by decide)).differentiableAt_one.clm_apply (differentiableAt_const _)

theorem lin_lin (h : ContDiffAt ℝ 2 f x) (v w : Spectrum) :
    lin x (fun y => lin y f w) v = bil x f v w := by
  unfold lin bil
  rw [fderiv_clm_apply (h.fderiv_right (m := 1) (by decide)).differentiableAt_one
    (differentiableAt_const _)]
  simp

theorem lin_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : Spectrum) :
    lin x (fun y => f y + g y) v = lin x f v + lin x g v := by
  simp only [lin, fderiv_fun_add hf hg, add_apply]

theorem lin_scale (hf : DifferentiableAt ℝ f x) (a : ℝ) (v : Spectrum) :
    lin x (fun y => a * f y) v = a * lin x f v := by
  simp only [lin, fderiv_const_mul hf, smul_apply, smul_eq_mul]

theorem lin_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : Spectrum) :
    lin x (fun y => f y * g y) v = f x * lin x g v + g x * lin x f v := by
  simp only [lin, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

theorem bil_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : Spectrum) :
    bil x (fun y => f y + g y) v w = bil x f v w + bil x g v w := by
  have he : (fun y => lin y (fun z => f z + g z) w) =ᶠ[𝓝 x]
      fun y => lin y f w + lin y g w := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y h₁ h₂
    exact lin_add (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide)) _
  rw [← lin_lin (hf.add hg),lin,he.fderiv_eq]
  exact (lin_add (lin_diff hf w) (lin_diff hg w) v).trans
    (congrArg₂ (· + ·) (lin_lin hf v w) (lin_lin hg v w))

theorem bil_scale (hf : ContDiffAt ℝ 2 f x) (a : ℝ) (v w : Spectrum) :
    bil x (fun y => a * f y) v w = a * bil x f v w := by
  have he : (fun y => lin y (fun z => a * f z) w) =ᶠ[𝓝 x] fun y => a * lin y f w := by
    filter_upwards [hf.eventually (by simp)] with y h
    exact lin_scale (h.differentiableAt (by decide)) _ _
  rw [← lin_lin (contDiffAt_const.mul hf),lin,he.fderiv_eq]
  exact (lin_scale (lin_diff hf w) _ _).trans (congrArg (a * ·) (lin_lin hf v w))

theorem bil_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : Spectrum) :
    bil x (fun y => f y * g y) v w = f x * bil x g v w + g x * bil x f v w +
      lin x f v * lin x g w + lin x f w * lin x g v := by
  have he : (fun y => lin y (fun z => f z * g z) w) =ᶠ[𝓝 x]
      fun y => f y * lin y g w + g y * lin y f w := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y h₁ h₂
    exact lin_mul (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide)) _
  have h₁ := hf.differentiableAt (by decide)
  have h₂ := hg.differentiableAt (by decide)
  rw [← lin_lin (hf.mul hg),lin,he.fderiv_eq]
  refine (lin_add (h₁.mul (lin_diff hg w)) (h₂.mul (lin_diff hf w)) v).trans ?_
  change lin x (fun y => f y * lin y g w) v + lin x (fun y => g y * lin y f w) v = _
  rw [lin_mul h₁ (lin_diff hg w),lin_mul h₂ (lin_diff hf w),lin_lin hf,lin_lin hg]; ring

theorem lin_sum {ι : Type} {I : Finset ι} {F : ι → Scalar}
    (h : ∀ i ∈ I, DifferentiableAt ℝ (F i) x) (v : Spectrum) :
    lin x (fun y => ∑ i ∈ I, F i y) v = ∑ i ∈ I, lin x (F i) v := by
  rw [lin,fderiv_fun_sum h,_root_.sum_apply]; rfl

theorem bil_sum {ι : Type} {I : Finset ι} {F : ι → Scalar}
    (h : ∀ i ∈ I, ContDiffAt ℝ 2 (F i) x) (v w : Spectrum) :
    bil x (fun y => ∑ i ∈ I, F i y) v w = ∑ i ∈ I, bil x (F i) v w := by
  have he : (fun y => lin y (fun z => ∑ i ∈ I, F i z) w) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ I, lin y (F i) w := by
    filter_upwards [I.eventually_all.mpr fun i hi => (h i hi).eventually (by simp)] with y hy
    exact lin_sum (fun i hi => (hy i hi).differentiableAt (by decide)) _
  rw [← lin_lin (ContDiffAt.sum h),lin,he.fderiv_eq]
  exact (lin_sum (F := fun i y => lin y (F i) w) (fun i hi => lin_diff (h i hi) w) v).trans
    (sum_congr rfl fun i hi => lin_lin (h i hi) v w)

theorem lin_pow (h : DifferentiableAt ℝ f x) (n : ℕ) (v : Spectrum) :
    lin x (fun y => f y ^ n) v = n * f x ^ (n-1) * lin x f v := by
  simp only [lin,fderiv_fun_pow _ h,nsmul_eq_mul,smul_apply,smul_eq_mul]

theorem bil_pow (h : ContDiffAt ℝ 2 f x) (n : ℕ) (v w : Spectrum) :
    bil x (fun y => f y ^ n) v w = n * f x ^ (n-1) * bil x f v w +
      n * ((n-1:ℕ):ℝ) * f x ^ (n-2) * lin x f v * lin x f w := by
  have he : (fun y => lin y (fun z => f z ^ n) w) =ᶠ[𝓝 x]
      fun y => n * f y ^ (n-1) * lin y f w := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact lin_pow (hy.differentiableAt (by decide)) _ _
  have hd := h.differentiableAt (by decide)
  rw [← lin_lin (h.pow n),lin,he.fderiv_eq]
  refine (lin_mul ((hd.pow (n-1)).const_mul (n:ℝ)) (lin_diff h w) v).trans ?_
  have hh : lin x (f ^ (n-1)) v = _ := lin_pow hd (n-1) v
  rw [lin_scale (hd.pow _), hh, lin_lin h, Nat.sub_sub, Pi.pow_apply]; ring

namespace Along

theorem edit (h : Along x v f a b c) {a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    Along x v f a' b' c' := ha ▸ hb ▸ hc ▸ h

theorem const (x v : Spectrum) (a : ℝ) : Along x v (fun _ => a) a 0 0 := by
  exact ⟨contDiffAt_const,rfl,by simp [lin],by simp [bil]⟩

theorem coord (x v : Spectrum) (i : Fin 14) : Along x v (fun y => y i) (x i) (v i) 0 := by
  have he : fderiv ℝ (fun y : Spectrum => y i) = fun _ => ContinuousLinearMap.proj i :=
    funext fun y => (hasFDerivAt_apply i y).fderiv
  exact ⟨by fun_prop,rfl,by rw [lin,he]; rfl,by simp [bil,he]⟩

theorem add (h : Along x v f a b c) (h' : Along x v g d e k) :
    Along x v (fun y => f y + g y) (a+d) (b+e) (c+k) := by
  exact ⟨h.smooth.add h'.smooth,by rw [h.val,h'.val],by rw [lin_add
    (h.smooth.differentiableAt (by decide)) (h'.smooth.differentiableAt (by decide)),h.slope,h'.slope],
    by rw [bil_add h.smooth h'.smooth,h.curve,h'.curve]⟩

theorem scale (h : Along x v f a b c) (r : ℝ) :
    Along x v (fun y => r*f y) (r*a) (r*b) (r*c) := by
  exact ⟨contDiffAt_const.mul h.smooth,by rw [h.val],by rw [lin_scale
    (h.smooth.differentiableAt (by decide)),h.slope],by rw [bil_scale h.smooth,h.curve]⟩

theorem sub (h : Along x v f a b c) (h' : Along x v g d e k) :
    Along x v (fun y => f y - g y) (a-d) (b-e) (c-k) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.scale (-1))

theorem mul (h : Along x v f a b c) (h' : Along x v g d e k) :
    Along x v (fun y => f y * g y) (a*d) (a*e+d*b) (a*k+d*c+2*b*e) := by
  refine ⟨h.smooth.mul h'.smooth,by rw [h.val,h'.val],?_,?_⟩
  · rw [lin_mul (h.smooth.differentiableAt (by decide)) (h'.smooth.differentiableAt (by decide)),
      h.val,h'.val,h.slope,h'.slope]
  · rw [bil_mul h.smooth h'.smooth,h.val,h'.val,h.slope,h'.slope,h.curve,h'.curve]; ring

theorem pow (h : Along x v f a b c) (n : ℕ) :
    Along x v (fun y => f y ^ n) (a^n) (n*a^(n-1)*b)
      (n*a^(n-1)*c + n*((n-1:ℕ):ℝ)*a^(n-2)*b^2) := by
  refine ⟨h.smooth.pow n, by rw [h.val],?_,?_⟩
  · rw [lin_pow (h.smooth.differentiableAt (by decide)),h.val,h.slope]
  · rw [bil_pow h.smooth,h.val,h.slope,h.curve]; ring

theorem sq (h : Along x v f a b c) :
    Along x v (fun y => f y ^ 2) (a^2) (2*a*b) (2*a*c+2*b^2) := by
  simpa using h.pow 2

theorem sum {ι : Type} {I : Finset ι} {F : ι → Scalar} {A B C : ι → ℝ}
    (h : ∀ i ∈ I, Along x v (F i) (A i) (B i) (C i)) :
    Along x v (fun y => ∑ i ∈ I, F i y) (∑ i ∈ I, A i) (∑ i ∈ I, B i) (∑ i ∈ I, C i) := by
  exact ⟨ContDiffAt.sum (fun i hi => (h i hi).smooth),sum_congr rfl fun i hi => (h i hi).val,
    (lin_sum (fun i hi => (h i hi).smooth.differentiableAt (by decide)) _).trans
      (sum_congr rfl fun i hi => (h i hi).slope),
    (bil_sum (fun i hi => (h i hi).smooth) _ _).trans (sum_congr rfl fun i hi => (h i hi).curve)⟩

end Along

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → Scalar} (h : ContDiff ℝ 2 (Function.uncurry F))

include h

theorem family_smooth (p : E) : ContDiff ℝ 2 (F p) :=
  h.comp (f := fun y => (p,y)) (by fun_prop)

theorem family_first : Continuous (fun z : E × Spectrum => fderiv ℝ (F z.1) z.2) :=
  (ContDiff.fderiv (f := fun z : E × Spectrum => F z.1)
    (h.comp (f := fun z : (E × Spectrum) × Spectrum => (z.1.1,z.2)) (by fun_prop))
    (contDiff_snd (n := 1)) (by decide)).continuous

theorem family_second : Continuous (fun z : E × Spectrum => fderiv ℝ (fderiv ℝ (F z.1)) z.2) := by
  have hd : ContDiff ℝ 1 (fun z : E × Spectrum => fderiv ℝ (F z.1) z.2) :=
    ContDiff.fderiv (f := fun z : E × Spectrum => F z.1)
      (h.comp (f := fun z : (E × Spectrum) × Spectrum => (z.1.1,z.2)) (by fun_prop))
      contDiff_snd (by decide)
  exact (ContDiff.fderiv (f := fun z : E × Spectrum => fderiv ℝ (F z.1))
    (hd.comp (f := fun z : (E × Spectrum) × Spectrum => (z.1.1,z.2)) (by fun_prop))
    (contDiff_snd (n := 0)) (by decide)).continuous

end Family
end CasseseChecks.Seed
