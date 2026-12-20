module

public import Checks.Along
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Supports in the frozen coordinates. The matrix of divided differences has
no diagonal. Its individual entries need a lower bound only. -/

@[expose] public section

open Filter Finset Topology

namespace CasseseChecks.Seed

open Jet

abbrev Table := Fin 14 → Fin 14 → ℝ

noncomputable def form (A : Table) (v : Spectrum) := ∑ i, ∑ j, A i j * v i * v j

theorem form_add (A B : Table) (v : Spectrum) :
    form (fun i j => A i j + B i j) v = form A v + form B v := by
  simp only [form, add_mul, sum_add_distrib]

theorem form_scale (a : ℝ) (A : Table) (v : Spectrum) :
    form (fun i j => a * A i j) v = a * form A v := by
  simp only [form, mul_sum, mul_assoc]

theorem form_mono {A B : Table} {w : Spectrum} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i j, A i j ≤ B i j) : form A w ≤ form B w :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i j) (hw i)) (hw j)

theorem form_bil (x : Spectrum) (f : Scalar) (w : Spectrum) :
    form (second x f) w = bil x f w w := by
  have hw : (∑ i, w i • basis i) = w := by
    simpa only [basis,← Pi.single_smul',smul_eq_mul,mul_one] using univ_sum_single w
  unfold bil
  conv => rhs; rw [← hw]
  simp only [map_sum, _root_.sum_apply, map_smul, smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold second basis; ring

theorem form_const (a : ℝ) {w : Spectrum} (hw : Simplex w) : form (fun _ _ => a) w = a := by
  simp only [form,← mul_sum,hw.2,mul_one]

noncomputable def jump (p : Node) (f : Scalar) (i j : Fin 14) :=
  factor p.1 i * first p.2 f i - factor p.1 j * first p.2 f j
noncomputable def quot (p : Node) (f : Scalar) (i j : Fin 14) := jump p f i j / sep p i j
noncomputable def testForm (p : Node) (f : Scalar) (w : Spectrum) :=
  bil p.2 f w w + form (quot p f) w

theorem quot_symm (p : Node) (f : Scalar) (i j : Fin 14) : quot p f i j = quot p f j i := by
  unfold quot jump sep; rw [← neg_sub,← neg_sub (p.2 j * _), neg_div_neg_eq]

theorem quot_diag (p : Node) (f : Scalar) (i : Fin 14) : quot p f i i = 0 := by
  simp [quot,jump]

structure Limits (p : Node) (C : ℝ) (f : Scalar) : Prop where
  smooth : ContDiffAt ℝ 2 f p.2
  val : |f p.2| ≤ C
  grad : ∀ i, |first p.2 f i| ≤ C
  hess : ∀ i j, |second p.2 f i j| ≤ C

structure Test (p : Node) (C a : ℝ) (f : Scalar) : Prop extends Limits p C f where
  div : ∀ i j, -C ≤ quot p f i j
  curv : ∀ w, Simplex w → a ≤ testForm p f w

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
  {F : E → Scalar} {P : E → Node}

theorem family_limits (hK : IsCompact K) (hP : Continuous P)
    (h : ContDiff ℝ 2 (Function.uncurry F)) :
    ∃ C > (0:ℝ), ∀ t ∈ K, Limits (P t) C (F t) := by
  have hc : Continuous (fun t => (t,(P t).2)) := continuous_id.prodMk (continuous_snd.comp hP)
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (h.continuous.comp hc).continuousOn
  obtain ⟨B,hB,hb⟩ := uniform_bound hK (f := fun i t => first (P t).2 (F t) i)
    (fun _ => ((family_first h).comp hc).clm_apply continuous_const)
  obtain ⟨D,hD,hd⟩ := uniform_bound hK (f := fun ij : Fin 14 × Fin 14 =>
    fun t => second (P t).2 (F t) ij.1 ij.2)
    (fun _ => (((family_second h).comp hc).clm_apply continuous_const).clm_apply continuous_const)
  refine ⟨max A (max B D),lt_of_lt_of_le hB ((le_max_left B D).trans (le_max_right ..)),
    fun t ht => ⟨(family_smooth h _).contDiffAt,?_,fun i => (hb t ht i).trans
      ((le_max_left B D).trans (le_max_right ..)), fun i j => (hd t ht (i,j)).trans
      ((le_max_right B D).trans (le_max_right ..))⟩⟩
  exact (Real.norm_eq_abs _).symm.le.trans ((hA t ht).trans (le_max_left ..))

end Family

variable {p : Node} {C D a b : ℝ} {f g : Scalar}

theorem Limits.raise (h : Limits p C f) (hC : C ≤ D) : Limits p D f :=
  ⟨h.smooth,h.val.trans hC,fun i => (h.grad i).trans hC,fun i j => (h.hess i j).trans hC⟩

theorem Test.relax (h : Test p C a f) (hC : C ≤ D) (ha : b ≤ a) : Test p D b f :=
  ⟨h.toLimits.raise hC,fun i j => (neg_le_neg hC).trans (h.div i j),
    fun w hw => ha.trans (h.curv w hw)⟩

theorem jump_add (h : ContDiffAt ℝ 2 f p.2) (k : ContDiffAt ℝ 2 g p.2) (i j : Fin 14) :
    jump p (fun y => f y + g y) i j = jump p f i j + jump p g i j := by
  simp only [jump,first,fderiv_fun_add (h.differentiableAt (by decide))
    (k.differentiableAt (by decide)),add_apply]; ring

theorem jump_mul (h : ContDiffAt ℝ 2 f p.2) (t : ℝ) (i j : Fin 14) :
    jump p (fun y => t * f y) i j = t * jump p f i j := by
  simp only [jump,first,fderiv_const_mul (h.differentiableAt (by decide)),smul_apply,smul_eq_mul]; ring

theorem Test.add (h : Test p C a f) (k : Test p D b g) :
    Test p (C+D) (a+b) (fun y => f y + g y) := by
  have he : quot p (fun y => f y + g y) = fun i j => quot p f i j + quot p g i j := by
    ext; rw [quot,jump_add h.smooth k.smooth,add_div]; rfl
  refine ⟨⟨h.smooth.add k.smooth,(abs_add_le _ _).trans (add_le_add h.val k.val),
    fun i => ?_,fun i j => ?_⟩,fun i j => ?_,fun w hw => ?_⟩
  · change |lin _ _ (basis i)| ≤ _
    rw [lin_add (h.smooth.differentiableAt (by decide)) (k.smooth.differentiableAt (by decide))]
    exact (abs_add_le _ _).trans (add_le_add (h.grad i) (k.grad i))
  · change |bil _ _ (basis i) (basis j)| ≤ _
    rw [bil_add h.smooth k.smooth]
    exact (abs_add_le _ _).trans (add_le_add (h.hess i j) (k.hess i j))
  · rw [he,neg_add]; exact add_le_add (h.div i j) (k.div i j)
  · rw [testForm, he, form_add, bil_add h.smooth k.smooth,add_add_add_comm]
    exact add_le_add (h.curv w hw) (k.curv w hw)

theorem Test.scale (h : Test p C a f) {t : ℝ} (ht : 0 ≤ t) :
    Test p (t*C) (t*a) (fun y => t * f y) := by
  have he : quot p (fun y => t * f y) = fun i j => t * quot p f i j := by
    ext; rw [quot,jump_mul h.smooth,mul_div_assoc]; rfl
  refine ⟨⟨contDiffAt_const.mul h.smooth,?_,fun i => ?_,fun i j => ?_⟩,
    fun i j => ?_,fun w hw => ?_⟩
  · rw [abs_mul,abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left h.val ht
  · change |lin _ _ (basis i)| ≤ _
    rw [lin_scale (h.smooth.differentiableAt (by decide)),abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (h.grad i) ht
  · change |bil _ _ (basis i) (basis j)| ≤ _
    rw [bil_scale h.smooth,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (h.hess i j) ht
  · rw [he,← mul_neg]; exact mul_le_mul_of_nonneg_left (h.div i j) ht
  · rw [testForm, he, form_scale, bil_scale h.smooth,← mul_add]
    exact mul_le_mul_of_nonneg_left (h.curv w hw) ht

theorem Test.general (h : Test p C a f) (w : Spectrum) (hw : ∀ i, 0 ≤ w i) :
    a * (∑ i, w i)^2 ≤ testForm p f w := by
  let t := ∑ i, w i
  have ht : 0 ≤ t := sum_nonneg fun i _ => hw i
  rcases ht.eq_or_lt with h₀|h₀
  · have he : w = 0 := funext fun i => le_antisymm
      ((single_le_sum (f := w) (fun i _ => hw i) (mem_univ i)).trans_eq h₀.symm) (hw i)
    simp [he,testForm,form,bil]
  have hx : Simplex (t⁻¹ • w) := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr ht) (hw i),?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]; exact inv_mul_cancel₀ h₀.ne'
  have he : testForm p f (t⁻¹ • w) * t^2 = testForm p f w := by
    simp only [testForm,bil,map_smul,smul_apply,smul_eq_mul,form,Pi.smul_apply,add_mul,sum_mul]
    congr 1
    · field_simp
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp
  exact (mul_le_mul_of_nonneg_right (h.curv _ hx) (sq_nonneg t)).trans_eq he

structure Contact (l : ℕ) (s : Spectrum) (f F : Scalar) : Prop where
  value : unitSize l s * f (node s).2 = F s
  under : ∀ᶠ y in 𝓝 s, unitSize l s * f (pull s y) ≤ F y

def Model (l : ℕ) (s : Spectrum) (C a : ℝ) (F : Scalar) : Prop :=
  ∃ f, Test (node s) C a f ∧ Contact l s f F

namespace Model

variable {l : ℕ} {s : Spectrum} {F G : Scalar}

theorem relax (h : Model l s C a F) (hC : C ≤ D) (ha : b ≤ a) : Model l s D b F := by
  obtain ⟨f,h,hf⟩ := h; exact ⟨f,h.relax hC ha,hf⟩

theorem add (h : Model l s C a F) (k : Model l s D b G) :
    Model l s (C+D) (a+b) (fun y => F y + G y) := by
  obtain ⟨f,h,hf⟩ := h
  obtain ⟨g,k,hg⟩ := k
  refine ⟨_,h.add k,?_,?_⟩
  · rw [mul_add,hf.value,hg.value]
  · filter_upwards [hf.under,hg.under] with y h₁ h₂
    rw [mul_add]; exact add_le_add h₁ h₂

theorem scale (h : Model l s C a F) {t : ℝ} (ht : 0 ≤ t) :
    Model l s (t*C) (t*a) (fun y => t * F y) := by
  obtain ⟨f,h,hf⟩ := h
  refine ⟨_,h.scale ht,?_,?_⟩
  · rw [mul_left_comm,hf.value]
  · filter_upwards [hf.under] with y h₁
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h₁ ht

theorem raise (h : Model l s C a F) (he : F s = G s) (hle : ∀ y, F y ≤ G y) :
    Model l s C a G := by
  obtain ⟨f,h,hf⟩ := h
  exact ⟨f,h,hf.value.trans he,hf.under.mono fun y hy => hy.trans (hle y)⟩

theorem sum {ι : Type} {I : Finset ι} {H : ι → Scalar} {B c : ι → ℝ}
    (h : ∀ i ∈ I, Model l s (B i) (c i) (H i)) :
    Model l s (∑ i ∈ I, B i) (∑ i ∈ I, c i) (fun y => ∑ i ∈ I, H i y) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨fun _ => 0,⟨⟨contDiffAt_const,by simp,?_,?_⟩,?_,?_⟩,by simp,by simp⟩ <;>
      simp [testForm,quot,jump,form,bil,first,second]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Model
end CasseseChecks.Seed
