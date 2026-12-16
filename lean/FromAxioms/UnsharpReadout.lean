import FromAxioms.UnsharpLaboratory
import FromAxioms.ReconstructionObstruction

/-!
# Joint records in the noisy laboratory

An outcome that can occur on one preparation can occur on every
preparation. Conditioning proves this for joint local records, including
correlated states. Grouping any subset of a finite record preserves the
same property for both the yes and the no outcomes.
-/
namespace FromAxioms.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations StateCount SourceNode LaboratoryPairs
open JointOutcomes

variable {n a b : ℕ} {ι : Type*} [Fintype ι]

/-- A zero probability for a nonnegative sum persists when each
summand has the same support for every preparation. -/
theorem zero_sum {x y : ι → ℝ} (pos : ∀ i, 0 ≤ x i)
    (same : ∀ i, x i = 0 → y i = 0) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i * x i = 0) : ∑ i, p i * y i = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => p i * x i) (fun i _ => mul_nonneg (hp i) (pos i))).mp h
  apply Finset.sum_eq_zero
  intro i hi
  exact mul_eq_zero.mpr ((mul_eq_zero.mp (hz i hi)).imp_right (same i))

/-- Every subset of a normalized record is an allowed test. -/
theorem record (C : Space n →ₗ[ℝ] Matrix ι ι ℂ)
    (pos : ∀ x ∈ (O n).states, ∀ i, 0 ≤ (C x i i).re)
    (sum : ∀ x ∈ (O n).states, ∑ i, (C x i i).re = 1)
    (same : ∀ x ∈ (O n).states, ∀ y ∈ (O n).states, ∀ i,
      (C x i i).re = 0 → (C y i i).re = 0) : A6 (O n) C := by
  intro p hp
  let q (i : ι) := Complex.reCLM.toLinearMap.comp ((Matrix.entryLinearMap ℝ ℂ i i).comp C)
  let e := ∑ i, p i • q i
  have eq (x) : e x = ∑ i, p i * (C x i i).re := by
    simp only [e,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have small (i) : p i ∈ Icc (0 : ℝ) 1 := by rcases hp i with h|h <;> simp [h]
  have rev (x) (hx : x ∈ (O n).states) :
      ∑ i, (1 - p i) * (C x i i).re = 1 - e x := by
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib,sum x hx,eq]
  refine ⟨e,?_,fun x _ => eq x⟩
  change Allowed e
  rw [states] at pos sum same rev
  constructor
  · intro x hx
    rw [eq]
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (small i).1 (pos x hx i)
    · rw [← sum x hx]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (pos x hx i) (small i).2
  · intro x hx y hy
    constructor
    · rw [eq,eq]
      exact zero_sum (pos x hx) (same x hx y hy) p fun i => (small i).1
    · intro h
      have bound (i) : 0 ≤ 1 - p i := sub_nonneg.mpr (small i).2
      have h0 := zero_sum (pos x hx) (same x hx y hy) _ bound
        ((rev _ hx).trans (sub_eq_zero.mpr h.symm))
      rw [rev y hy] at h0
      exact (sub_eq_zero.mp h0).symm

theorem units (ha : 1 ≤ a) (hb : 1 ≤ b) : LaboratoryPairs.Units laboratory ha hb :=
  ⟨certain a,certain b,(ReconstructionObstruction.units ha hb).total⟩

variable {ha : 1 ≤ a} {hb : 1 ≤ b}

/-- Conditioning shows that a zero joint event needs a zero marginal
or a zero conditional event. Both zeros persist on other preparations. -/
theorem zero_joint (u : LaboratoryPairs.Units laboratory ha hb)
    (e : (O a).effects) (f : (O b).effects) (x y : (O (a*b)).states)
    (h : (experiment devices u).both x e f = 0) :
    (experiment devices u).both y e f = 0 := by
  let E := experiment devices u
  refine le_antisymm ?_ (E.yes y e f).1
  rcases (E.probLeft (E.left x) e).1.eq_or_lt with z|positive
  · apply (E.yes y e f).2.trans
    have he : Allowed e.val := e.property
    have leftState (v) : (E.left v).val ∈ (family a).states := by
      rw [← states]; exact (E.left v).property
    exact (he.2 _ (leftState x) _ (leftState y)).1 z.symm |>.le
  · obtain ⟨s,eq⟩ := (condition devices u x e).1 positive
    have hf : Allowed f.val := f.property
    have rightState (v : (O b).states) : v.val ∈ (family b).states := by
      rw [← states]; exact v.property
    have z : E.bit s f = 0 := (mul_eq_zero.mp ((eq f).symm.trans h)).resolve_left positive.ne'
    have zy : E.bit (E.right y) f = 0 :=
      (hf.2 _ (rightState s) _ (rightState (E.right y))).1 z
    exact (sub_nonneg.mp (E.no y e f).1).trans zy.le

theorem grouped (ha : 1 ≤ a) (hb : 1 ≤ b) : Recorded devices ha hb := by
  intro e he f hf
  let u := units ha hb
  have answer_mem {k : ℕ} (g : Module.Dual ℝ (Space k)) (hg : g ∈ (O k).effects) (i : Bool) :
      answer (laboratory.tests k).total g i ∈ (O k).effects := by
    unfold answer
    split
    · exact hg
    · exact (laboratory.tests k).complement g hg
  apply record
  · intro z hz i
    rw [JointOutcomes.diagonal]
    exact laboratory.odds a b ha hb z hz.1 _ (answer_mem e he _) _ (answer_mem f hf _)
  · intro z hz
    rw [Fintype.sum_prod_type]
    simp only [JointOutcomes.diagonal,Fintype.sum_bool,answer,if_true,Bool.false_eq_true,
      if_false,LinearMap.sub_apply,map_sub]
    linarith [u.total z,show (laboratory.tests (a*b)).total z = 1 from hz.2]
  · intro x hx y hy i
    rw [JointOutcomes.diagonal,JointOutcomes.diagonal]
    exact zero_joint u ⟨_,answer_mem e he i.1⟩ ⟨_,answer_mem f hf i.2⟩ ⟨x,hx⟩ ⟨y,hy⟩

section Detector
open scoped ComplexOrder

variable [DecidableEq ι]

/-- An actual n-outcome record at every positive size. With probability
t the device reports an independent uniform outcome. Otherwise it
reports the result of a basis measurement. -/
def detector (e : ι ≃ Fin n) (t : ℝ) :
    Space n →ₗ[ℝ] Matrix ι ι ℂ :=
  (1-t) • chart e + (MatrixLabs.tests n).total.smulRight
    ((t / n) • (1 : Matrix ι ι ℂ))

omit [Fintype ι] in
theorem detector_prob (e : ι ≃ Fin n) (t : ℝ) (x : Space n) (hx : x ∈ (O n).states)
    (i : ι) : (detector e t x i i).re = (1-t) * (chart e x i i).re + t / n := by
  rw [states] at hx
  simp [detector,unit hx,Matrix.smul_apply,Complex.real_smul]

theorem readout (hn : 1 ≤ n) (e : ι ≃ Fin n) (t : ℝ) (ht : 0 < t) (lt : t < 1) :
    A6 (O n) (detector e t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd (x : Space n) (hx : x ∈ (O n).states) : chart e x ∈ StateAutomorphisms.densities ι :=
    (chart_mem e x).mpr (by rwa [states] at hx)
  have pos (x : Space n) (hx : x ∈ (O n).states) (i) : 0 < (detector e t x i i).re := by
    rw [detector_prob e t x hx]
    have lo := (Complex.nonneg_iff.mp ((hd x hx).1.diag_nonneg (i := i))).1
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr lt.le) lo) (div_pos ht hn')
  refine record _ (fun x hx i => (pos x hx i).le) ?_ (fun x hx _ _ i h => ((pos x hx i).ne' h).elim)
  intro x hx
  have sum := congrArg Complex.re (hd x hx).2
  rw [Matrix.trace,Complex.re_sum,Complex.one_re] at sum
  change ∑ i, (chart e x i i).re = 1 at sum
  simp only [detector_prob e t x hx,Finset.sum_add_distrib,← Finset.mul_sum,sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_congr e,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn'.ne']
  ring

end Detector

end
end FromAxioms.UnsharpLaboratory
