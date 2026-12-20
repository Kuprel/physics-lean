import math.D3Product

/-!
# The product Hermitian form on the ordered brane space

Integrate over each sphere successively. The resulting measure
and Hermitian metric are the independent products. This computes
the inner product before imposing permutation invariance.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ComplexConjugate

def average (N : ℕ) (h : ℂ → ℂ) := ((N:ℂ)+1) *
  ∫ x in Ioo (0:ℝ) 1, ∫ t in Ioo (0:ℝ) 1, (metric N (coordinate x t):ℂ) * h (coordinate x t)

def productGram (N : ℕ) : {m : ℕ} → (Config m → ℂ) → (Config m → ℂ) → ℂ
  | 0, f, g => conj (f 0) * g 0
  | _+1, f, g => average N (fun w => productGram N
      (fun x => f (Fin.cons w x)) (fun x => g (Fin.cons w x)))

variable {N m : ℕ}

theorem frame_cont (a : Slot N → ℂ) : Continuous (frame a) :=
  (in_frame a).1.continuous

theorem angular_int (a b : Slot N → ℂ) :
    IntegrableOn (angularGram N (frame a) (frame b)) (Ioo (0:ℝ) 1) := by
  have c : Continuous (fun x => ∑ j, conj (a j * factor j) * (b j * factor j) *
      powerWeight N j.val x) := by unfold powerWeight; fun_prop
  exact (c.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun x hx => (angular_sum _ _ hx).symm) measurableSet_Ioo

theorem circle_int (a b : Slot N → ℂ) (x : ℝ) :
    IntegrableOn (fun t => (metric N (coordinate x t):ℂ) * conj (frame a (coordinate x t)) *
      frame b (coordinate x t)) (Ioo (0:ℝ) 1) := by
  have c : Continuous (coordinate x) := by unfold coordinate PhotonMoments.harmonic; fun_prop
  have d : Continuous (fun z => metric N z) := by
    unfold metric kahler
    fun_prop (disch := intros; positivity)
  refine (Continuous.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
  have u := (frame_cont a).comp c
  have v := (frame_cont b).comp c
  have r := d.comp c
  exact ((Complex.continuous_ofReal.comp r).mul (continuous_star.comp u)).mul v

theorem average_sum {ι : Type*} [Fintype ι] (a b : ι → Slot N → ℂ) :
    average N (fun z => ∑ i, conj (frame (a i) z) * frame (b i) z) =
      ∑ i, ∑ j, conj (a i j) * b i j := by
  have e (x : ℝ) :
      (∫ t in Ioo (0:ℝ) 1, (metric N (coordinate x t):ℂ) *
        ∑ i, conj (frame (a i) (coordinate x t)) * frame (b i) (coordinate x t)) =
        ∑ i, angularGram N (frame (a i)) (frame (b i)) x := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    exact integral_finsetSum _ (fun i _ => circle_int (a i) (b i) x)
  rw [average]
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => angular_int (a i) (b i)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => frame_gram (a i) (b i)

theorem other_split (p : Coeff N (m+1)) (w : ℂ) :
    (fun x => synthesis p (Fin.cons w x)) =
      synthesis (fun a : ListOf N m => frame (fun j => p (Fin.cons j a)) w) := by
  funext x
  rw [split,frame_sum,synthesis]
  simp_rw [frame_sum,synthesis,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem product_isometry (p q : Coeff N m) :
    productGram N (synthesis p) (synthesis q) = ∑ i, conj (p i) * q i := by
  induction m with
  | zero =>
    rw [productGram,single_slot default,single_slot default,Fintype.sum_unique]
    exact congrArg₂ (· * ·) (congrArg (fun a => conj (p a)) (Subsingleton.elim _ _))
      (congrArg q (Subsingleton.elim _ _))
  | succ m ih =>
    rw [productGram]
    simp_rw [other_split,ih]
    rw [average_sum,Finset.sum_comm]
    conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Slot N)),
      Fintype.sum_prod_type]
    rfl

end
end Theory.Giant
