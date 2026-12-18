import math.DiagonalEnergy
import math.CyclicIsometry

/-!
# Exponential vectors of finitely many boson modes
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

theorem pair_sum {A B : Type*} {a : A → ℂ} {b : B → ℂ} {x y : ℂ}
    (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun p : A × B => a p.1 * b p.2) (x*y) := by
  have hu : Summable (fun i => ‖a i‖) := ha.summable.norm
  have hv : Summable (fun i => ‖b i‖) := hb.summable.norm
  exact ha.mul hb (summable_mul_of_summable_norm (f := a) (g := b) hu hv)

def Factors (ι : Type*) [Fintype ι] : Prop :=
  ∀ (f : ι → ℕ → ℂ) (g : ι → ℂ), (∀ i, HasSum (f i) (g i)) →
    HasSum (fun n : ι → ℕ => ∏ i, f i (n i)) (∏ i, g i)

theorem Factors.reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ih : Factors α) : Factors β := by
  intro f g h
  let E : (α → ℕ) ≃ (β → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  apply E.hasSum_iff.mp
  rw [← Equiv.prod_comp e g]
  convert! ih (fun a => f (e a)) (fun a => g (e a)) (fun a => h (e a)) using 1
  funext n
  rw [Function.comp_apply,← Equiv.prod_comp e]
  simp [E,Equiv.arrowCongr]

theorem Factors.more {α : Type*} [Fintype α] (ih : Factors α) : Factors (Option α) := by
  intro f g h
  let E := Equiv.piOptionEquivProd (α := α) (β := fun _ => ℕ)
  have hp := ih (fun a => f (some a)) (fun a => g (some a)) (fun a => h (some a))
  have hm := pair_sum (h none) hp
  simp_rw [Fintype.prod_option]
  exact E.hasSum_iff.mpr hm

/-- Multiply absolutely convergent scalar series, indexing the result by
all occupation patterns. This includes the empty set of modes. -/
theorem product_sum (ι : Type*) [Fintype ι] : Factors ι := by
  refine Fintype.induction_empty_option (P := Factors)
    (fun α β _ e ih => ?_) ?_ (fun α _ ih => ih.more) ι
  · let := Fintype.ofEquiv β e.symm
    exact Factors.reindex e ih
  · intro f g _
    simp

variable {ι : Type*} [Fintype ι]

abbrev Counts (ι : Type*) := ι → ℕ
abbrev Fock (ι : Type*) := Space (Counts ι)

def mono (z : ι → ℂ) (n : Counts ι) := ∏ i, z i ^ n i
def weight (n : Counts ι) : ℂ := ∏ i, (↑(Real.sqrt (n i).factorial) : ℂ)⁻¹
def coeff (z : ι → ℂ) (n : Counts ι) := weight n * mono z n
def dot (z w : ι → ℂ) := ∑ i, conj (z i) * w i

theorem weight_ne (n : Counts ι) : weight n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (n i)))).ne')

theorem coeff_pair (z w : ι → ℂ) (n : Counts ι) :
    conj (coeff z n) * coeff w n =
      ∏ i, (conj (z i) * w i)^(n i) / ((n i).factorial : ℂ) := by
  simp only [coeff,weight,mono,map_mul,map_prod,map_inv₀,conj_ofReal,map_pow,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h : (↑(Real.sqrt (n i).factorial) : ℂ) ^ 2 = ((n i).factorial : ℂ) := by
    rw [← ofReal_pow,Real.sq_sqrt (by positivity),ofReal_natCast]
  rw [mul_pow,div_eq_mul_inv,← h,← inv_pow]
  ring

theorem coeff_sum (z w : ι → ℂ) :
    HasSum (fun n => conj (coeff z n) * coeff w n) (exp (dot z w)) := by
  simp_rw [coeff_pair,dot,Complex.exp_sum]
  refine product_sum ι (fun i k => (conj (z i) * w i)^k / (k.factorial:ℂ))
    (fun i => exp (conj (z i) * w i)) ?_
  intro i
  rw [exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

def exponential (z : ι → ℂ) : Fock ι := by
  refine ⟨coeff z,(memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr ?_⟩
  simpa only [norm_mul,norm_conj,ENNReal.toReal_ofNat,Real.rpow_two,sq] using
    (coeff_sum z z).summable.norm

theorem entry (z : ι → ℂ) (n : Counts ι) : exponential z n = coeff z n := rfl

theorem gram (z w : ι → ℂ) :
    ⟪exponential z,exponential w⟫_ℂ = exp (dot z w) := by
  rw [lp.inner_eq_tsum,← (coeff_sum z w).tsum_eq]
  apply tsum_congr
  intro i
  rw [RCLike.inner_apply,entry,entry,mul_comm]

end
end Theory.FiniteBosons
