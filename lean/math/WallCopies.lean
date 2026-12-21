import math.WallMarginal

/-!
# Wall moments as independent copies sharing exactly the visible links

All integration variables use the original product probability.
The weights divide only by the global partition function. Two
copies carry the target, the other k copies contribute weights.
The formula includes k = 0.
-/
namespace Theory.WallCopies
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonResampling WallMarginal Polynomial

abbrev Slots (k : ℕ) := Fin 2 ⊕ Fin k

def slots {X : Type} (f g : X → ℝ) (k : ℕ) : Slots k → X → ℝ :=
  Sum.elim (fun _ => f) (fun _ => g)

theorem independent {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X → ℝ) (k : ℕ) :
    (∫ z : Slots k → X, ∏ j, slots f g k j (z j) ∂Measure.pi fun _ => μ) =
      (∫ x, f x ∂μ)^2 * (∫ x, g x ∂μ)^k := by
  rw [integral_fintype_prod_eq_prod (E := fun _ => X) (slots f g k),Fintype.prod_sum_type]
  simp [slots]

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  (D : C(I → G,ℝ)) (A : Set I) (f : C(I → G,ℝ))

def momentAt (k : ℕ) (x : I → G) :=
  let Z := ∫ y, D y ∂μ
  let u := fun z => mask Aᶜ z * x
  let w := fun z => Z⁻¹ * D (u z)
  ∫ z : Slots k → I → G, ∏ j, slots (fun t => w t * f (u t)) w k j (z j)
    ∂Measure.pi fun _ => μ

def sum (P : ℝ[X]) :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ∫ x, momentAt μ D A f i x ∂μ

theorem agrees (x z : I → G) : Set.EqOn (mask Aᶜ z * x) x A := by
  simpa only [compl_compl] using mask_agree Aᶜ z x

theorem factor (k : ℕ) (x : I → G) :
    momentAt μ D A f k x = (weighted μ D A f x)^2 * (marginal μ D A x)^k := by
  unfold momentAt
  dsimp only
  rw [independent]
  simp only [weighted,marginal,ContinuousMap.smul_apply,smul_eq_mul,prior_apply,
    ContinuousMap.mul_apply,mul_assoc,integral_const_mul]

theorem compute (P : ℝ[X]) :
    sum μ D A f P = ∫ x, (weighted μ D A f x)^2 * P.eval (marginal μ D A x) ∂μ := by
  unfold sum
  simp_rw [factor,eval_eq_sum_range,Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  intro i _
  exact (((weighted μ D A f).continuous.pow 2).mul
    (continuous_const.mul ((marginal μ D A).continuous.pow i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end
end Theory.WallCopies
