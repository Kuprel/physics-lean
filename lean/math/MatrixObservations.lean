import math.MatrixLabs
import math.Reconstruction

namespace Theory.MatrixLabs
open Matrix QuantumCone QuantumOperations StateAutomorphisms StateEffects ManyBitPauli
open Products StateCount TestCones Postselection Apart Laboratory Reconstruction
open scoped TensorProduct ComplexOrder Kronecker
noncomputable section

variable {n a b : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def tomography : Laboratory.Tomography quantumSystem :=
  fun a b _ _ => ⟨(quantumTables a b).table,(quantumTables a b).separates⟩

theorem joint (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Odds (tomography a b ha hb) (tests a).tests (tests b).tests := by
  intro z hz e he f hf
  obtain ⟨E,hE,rfl⟩ := realized he
  obtain ⟨F,hF,rfl⟩ := realized hf
  rw [tensor_read hE.1.isHermitian hF.1.isHermitian]
  change 0 ≤ read _ (kronEquiv a b ((kronEquiv a b).symm z))
  rw [LinearEquiv.apply_symm_apply]
  exact (Capacity.trace_mul_posSemidef_nonneg _ _ (kr_posSemidef hE.1 hF.1) hz).1

def labs : Labs tomography where
  tests := tests
  odds := fun _ _ ha hb => joint ha hb
  left := fun _ _ ha hb => (retain_iff _ _ _ (joint ha hb)).mpr
    (conditioning _ _ _ (complete _) (joint ha hb))
  right := by
    intro a b ha hb
    have h : Odds (JointProducts.swap (tomography a b ha hb)) (tests b).tests (tests a).tests := by
      intro z hz f hf e he
      exact (JointProducts.read_swap _ e f) ▸ joint ha hb z hz e he f hf
    exact (retain_iff _ _ _ h).mpr (conditioning _ _ _ (complete _) h)
  separate := by
    intro a b ha hb
    have h : ProductPreparations (tomography a b ha hb) := (quantumTables a b).prepare
    exact ⟨_,_,⟨labs_of_compatible _ _ _ _ (compatible_of_products _ _ _ _ h)
      (present ha) (present hb)⟩⟩

def dynamics : Dynamics labs where
  changes n := (family n).changes
  onto := by
    intro n g hg
    change ⇑g '' base (weight n) = base (weight n)
    rw [normalized]
    exact (family n).onto g hg

theorem same_family : observed dynamics = family := by
  funext n
  have e : base (labs.tests n).weight = (family n).states := normalized n
  unfold observed
  simp only [e]
  rfl

open BitCoords PairTables
local notation "S" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem all_bit_tests : Laboratory.ExactBitTests labs blochChart := by
  intro e he x hx
  obtain ⟨hpos,h1⟩ := (bit_states _).mp hx
  obtain ⟨t,_,a,ha,eq⟩ := blochChart.image.subset ⟨x,hpos,rfl⟩
  rw [eq] at h1
  change t * 1 = 1 at h1
  rw [mul_one] at h1
  rw [h1,one_smul] at eq
  rw [homog_unit _ _ eq]
  exact he a ha

theorem one_level : Single labs blochChart := by
  intro e he hz
  have bound (a) (ha : a ∈ S) : e a ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨x,hx,eq⟩ := blochChart.image.symm.subset
      (show (1,a) ∈ {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, v = t • (1,x)} from
        ⟨1,zero_le_one,a,ha,(one_smul _ _).symm⟩)
    rw [← homog_unit _ _ eq]
    exact (family 2).valid _ he ((bit_states _).mpr ⟨hx,by rw [eq]⟩)
  let g := e.linear.toContinuousLinearMap
  have eq (a) : e a = g a + e 0 := congrFun e.decomp a
  intro x hx y hy
  obtain ⟨z,hz,zero⟩ := hz
  exact QuantumSystems.model.unique g (e 0) (fun a ha => by rw [← eq]; exact bound a ha)
    ⟨z,hz,(eq _).symm.trans zero⟩ x hx.1 y hy.1 ((eq _).symm.trans hx.2) ((eq _).symm.trans hy.2)
end
end Theory.MatrixLabs
