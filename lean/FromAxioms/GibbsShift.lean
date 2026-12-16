import FromAxioms.GaussianDisplacement
import FromAxioms.QuarticGibbs

/-!
# An integration by parts formula at fixed positive coupling

Polynomial tests and their directional derivatives have integrable
envelopes along a bounded segment of translations. The lower bound on
the bare action used here need only hold at the particular cutoff.
-/
namespace FromAxioms.GibbsShift
open StableTilt GaussianVertex MeasureTheory ProbabilityTheory Real
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E} {v : E}
  {f g V A : E → ℝ}

structure Test (μ : Measure E) (v : E) (f : E → ℝ) : Prop where
  obs : Observable μ f
  bound : ∃ g : E → ℝ, Observable μ g ∧
    ∀ x (s : ℝ), |s| ≤ 1 → |f (x + s • v)| ≤ g x

def Along (v : E) (f g : E → ℝ) : Prop :=
  ∀ (x : E) (s : ℝ), HasDerivAt (fun u => f (x + u • v)) (g (x + s • v)) s

namespace Test

theorem const (μ : Measure E) [IsGaussian μ] (v : E) (a : ℝ) :
    Test μ v (fun _ => a) :=
  ⟨Observable.const μ _,fun _ => |a|,Observable.const μ _,fun _ _ _ => le_rfl⟩

theorem add (hf : Test μ v f) (hg : Test μ v g) : Test μ v (fun x => f x + g x) := by
  obtain ⟨a,ha,ba⟩ := hf.bound
  obtain ⟨b,hb,bb⟩ := hg.bound
  exact ⟨hf.obs.add hg.obs,_,ha.add hb,
    fun x s h => (abs_add_le _ _).trans (add_le_add (ba x s h) (bb x s h))⟩

theorem sub (hf : Test μ v f) (hg : Test μ v g) : Test μ v (fun x => f x - g x) := by
  obtain ⟨a,ha,ba⟩ := hf.bound
  obtain ⟨b,hb,bb⟩ := hg.bound
  refine ⟨hf.obs.sub hg.obs,_,ha.add hb,fun x s h => ?_⟩
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add (ba x s h) ?_)
  rw [abs_neg]
  exact bb x s h

theorem mul (hf : Test μ v f) (hg : Test μ v g) : Test μ v (fun x => f x * g x) := by
  obtain ⟨a,ha,ba⟩ := hf.bound
  obtain ⟨b,hb,bb⟩ := hg.bound
  refine ⟨hf.obs.mul hg.obs,_,ha.mul hb,fun x s h => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ba x s h) (bb x s h) (abs_nonneg _) ((abs_nonneg _).trans (ba x s h))

theorem pow [IsGaussian μ] (hf : Test μ v f) (n : ℕ) : Test μ v (fun x => f x^n) := by
  induction n with
  | zero => simpa using const μ v 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

theorem sum {ι : Type} [Fintype ι] {F : ι → E → ℝ} (h : ∀ i, Test μ v (F i)) :
    Test μ v (fun x => ∑ i, F i x) := by
  choose B hB b using fun i => (h i).bound
  refine ⟨Observable.sum (fun i => (h i).obs),_,Observable.sum hB,fun x s hs => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => b i x s hs)

theorem linear [BorelSpace E] (μ : Measure E) [IsGaussian μ] (v : E) (X : StrongDual ℝ E) :
    Test μ v X := by
  have hx := QuarticGibbs.dual μ X
  have h : Observable μ (fun x => |X x|) :=
    ⟨hx.cont.abs,fun p hp => (hx.lp p hp).abs⟩
  refine ⟨hx,_,h.add (Observable.const μ |X v|),fun x s hs => ?_⟩
  rw [map_add,map_smul,smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

end Test

omit [MeasurableSpace E] in
theorem direction (X : StrongDual ℝ E) (v : E) : Along v X (fun _ => X v) := by
  intro x s
  simp_rw [map_add,map_smul,smul_eq_mul]
  simpa using (((hasDerivAt_id' s).mul_const (X v)).const_add (X x))

variable [BorelSpace E] [IsGaussian μ] [CompleteSpace E] [SecondCountableTopology E]

theorem parts (h : Centered μ) (X : StrongDual ℝ E)
    (hv : ∀ Y : StrongDual ℝ E, Y v = cov[X,Y; μ])
    (stable : Stable μ V) (dV : Along v V A) (ta : Test μ v A)
    (df : Along v f g) (tf : Test μ v f) (tg : Test μ v g)
    {t : ℝ} (ht : 0 ≤ t) :
    mean μ V (fun x => X x * f x) t =
      mean μ V (fun x => g x - t * f x * A x) t := by
  obtain ⟨B,_,hB⟩ := stable.bound
  have w (x : E) : exp (-t*V x) ≤ exp (t*B) :=
    exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (hB x) ht])
  let F := fun x => f x * exp (-t * V x)
  let K := fun x => g x - t * f x * A x
  let G := fun x => K x * exp (-t * V x)
  have tk : Test μ v K := tg.sub (((Test.const μ v t).mul tf).mul ta)
  have cf := tf.obs.cont
  have cv := stable.cont
  have ck := tk.obs.cont
  have cF : Continuous F := by unfold F; fun_prop
  have hi : MemLp F 2 μ := by
    apply ((tf.obs.lp 2 (by simp)).mul_const (exp (t*B))).mono cF.aestronglyMeasurable
    filter_upwards with x
    unfold F
    simp only [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (w x) (norm_nonneg _)
  have d (x : E) (s : ℝ) :
      HasDerivAt (fun u => F (x + u • v)) (G (x + s • v)) s := by
    have p := (df x s).fun_mul (((dV x s).const_mul (-t)).exp)
    convert p using 1 <;> try rfl
    unfold G K
    ring
  obtain ⟨b,ob,hb⟩ := tk.bound
  have e := GaussianDisplacement.parts h X v hv cF hi
    (show Continuous G by unfold G; fun_prop) d (ob.int.mul_const (exp (t*B)))
    (fun x s hs => by
      unfold G
      rw [abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul (hb x s hs) (w _) (exp_pos _).le
        ((abs_nonneg _).trans (hb x s hs)))
  unfold mean raw
  simp_rw [mul_assoc (X _)]
  rw [e]

end
end FromAxioms.GibbsShift
