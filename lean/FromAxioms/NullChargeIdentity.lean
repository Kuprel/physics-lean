import FromAxioms.NullIntegratedVariation

/-!
# The signed sum of the two localized charges

The left boost runs in the opposite direction. On the coherent core
the right charge minus the left charge is the matrix element of the
vacuum modular Hamiltonian, with its sign and normalization fixed by
the actual vacuum modular group.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

variable {C : Cut} (x : Space C) (ℏ m : ℝ)

def pastPart (B : Region) (t : ℝ) (S : Set ℂ) (b : ℝ) :=
  (1/ℏ) * ∫ u in Iic b, ∫ y in S, generator x B ℏ m t u y

def left (z : ℂ) (A t : ℝ) :=
  -(pastPart x ℏ m (Disk.region z A) t (Disk.disk z A)ᶜ 0 +
    pastPart x ℏ m (Disk.region z A) t (Disk.disk z A) t)

theorem sum_sections {B : Region} {t : ℝ}
    (i : Integrable (fun p : ℝ × ℂ => generator x B ℏ m t p.1 p.2))
    (S : Set ℂ) (b : ℝ) :
    part x ℏ m B t S b + pastPart x ℏ m B t S b =
      (1/ℏ) * ∫ u, ∫ y in S, generator x B ℏ m t u y := by
  have h : Integrable (fun p : ℝ × ℂ => generator x B ℏ m t p.1 p.2)
      ((volume : Measure ℝ).prod (volume.restrict S)) :=
    i.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have e := integral_add_compl (measurableSet_Ioi (a:=b)) h.integral_prod_left
  rw [compl_Ioi] at e
  rw [part,pastPart,← mul_add,e]

theorem signed_charge (z : ℂ) (A t : ℝ)
    (i : Integrable (fun p : ℝ × ℂ =>
      generator x (Disk.region z A) ℏ m t p.1 p.2)) :
    right x ℏ m z A t - left x ℏ m z A t =
      (1/ℏ) * ∫ p : ℝ × ℂ, generator x (Disk.region z A) ℏ m t p.1 p.2 := by
  let f := fun p : ℝ × ℂ => generator x (Disk.region z A) ℏ m t p.1 p.2
  have int (S : Set ℂ) : Integrable (fun u => ∫ y in S, f (u,y)) :=
    (show Integrable f ((volume : Measure ℝ).prod (volume.restrict S)) from
      i.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  rw [right,left,sub_neg_eq_add,add_add_add_comm,
    sum_sections x ℏ m i,sum_sections x ℏ m i,← mul_add,add_comm,
    ← integral_add (int (Disk.disk z A)) (int (Disk.disk z A)ᶜ),
    Measure.volume_eq_prod ℝ ℂ,integral_prod f i]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Integrable.prod_right_ae (f:=f) i] with u hu
  exact integral_add_compl measurableSet_closedBall hu

theorem Core.charge_identity (v : Core) (C : Cut) {ℏ : ℝ} (h : 0 < ℏ)
    (m : ℝ) (z : ℂ) (A t : ℝ) :
    ((NullStress.right (Core.state C v) ℏ m z A t - NullStress.left (Core.state C v) ℏ m z A t : ℝ) : ℂ) =
      I * deriv (fun s =>
        ⟪Core.state C v,((Disk.region z A).motion C m).about t s (Core.state C v)⟫_ℂ) 0 := by
  obtain ⟨i,j⟩ := v.integrated ℏ C m z A t
  rw [signed_charge _ _ _ z A t i]
  exact j.ofReal_comp.unique (v.physical_generator C m z A t h)

end
end FromAxioms.NullStress
