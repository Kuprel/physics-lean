import math.SchwingerSpectrum

/-!
# A simultaneous limit on all ordered tests

Take a common ultrafilter refining the chosen cutoff filter. This allows
joint removal of a lattice spacing and a box boundary and does not require
separability of the test space. The estimate at each test need only hold
eventually. This constructs a cluster point and makes no uniqueness claim.

D supplies the fixed space of tests, the sewing operation, and the vacuum
label. The limiting functional replaces D.S. Only the regulated functions
S enter the compactness estimate and the limit. Positivity, the Hermitian
property and the normalization need only hold in the limit, because a
cutoff can break translations in time.
-/
namespace Theory.SchwingerLimit
open SchwingerData SchwingerTime Filter Topology
open scoped ComplexConjugate
noncomputable section

variable {I : Type} (l : Filter I) [l.NeBot]

def along : Filter I := (Ultrafilter.of l : Filter I)

instance : (along l).NeBot := by unfold along; infer_instance

theorem refines : along l ≤ l := Ultrafilter.of_le l

theorem compact {f : I → ℂ} {r : ℝ} (h : ∀ᶠ i in l, ‖f i‖ ≤ r) :
    ∃ z : ℂ, Tendsto f (along l) (𝓝 z) := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) r).ultrafilter_le_nhds'
    ((Ultrafilter.of l).map f) (by
      rw [Ultrafilter.mem_map]
      change ∀ᶠ i in along l, f i ∈ Metric.closedBall 0 r
      simpa [Metric.mem_closedBall] using h.filter_mono (refines l))
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z,hz⟩

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]

structure Family (D : Data V B P Q) where
  S : I → D.laplace →ₗ[ℂ] ℂ
  p : D.laplace → ℝ
  small : Tendsto p (𝓝 0) (𝓝 0)
  estimate : ∀ b, ∀ᶠ i in l, ‖S i b‖ ≤ p b
  positive : ∀ (f : D.words) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
    -ε ≤ (S i ⟨D.pair f.val f.val,D.ordered f f⟩).re
  hermitian : ∀ f g : D.words, Tendsto (fun i =>
    conj (S i ⟨D.pair g.val f.val,D.ordered g f⟩) -
      S i ⟨D.pair f.val g.val,D.ordered f g⟩) l (𝓝 0)
  normal : Tendsto (fun i =>
    S i ⟨D.pair D.empty.val D.empty.val,D.ordered D.empty D.empty⟩) l (𝓝 1)

namespace Family
variable {l} {D : Data V B P Q} (A : Family l D)

def value (b : D.laplace) : ℂ := (compact l (A.estimate b)).choose

theorem tends (b : D.laplace) :
    Tendsto (fun i => A.S i b) (along l) (𝓝 (A.value b)) :=
  (compact l (A.estimate b)).choose_spec

def linear : D.laplace →ₗ[ℂ] ℂ where
  toFun := A.value
  map_add' f g := tendsto_nhds_unique (A.tends _)
    (((A.tends f).add (A.tends g)).congr' (Eventually.of_forall fun i => (map_add (A.S i) f g).symm))
  map_smul' a f := tendsto_nhds_unique (A.tends _)
    (((A.tends f).const_smul a).congr' (Eventually.of_forall fun i => (map_smul (A.S i) a f).symm))

variable [IsUniformAddGroup B]

local instance sub_add (s : Submodule ℂ B) : IsUniformAddGroup s :=
  s.toAddSubgroup.isUniformAddGroup

def functional : D.laplace →L[ℂ] ℂ where
  toLinearMap := A.linear
  cont := by
    apply continuous_of_continuousAt_zero A.linear
    rw [ContinuousAt,map_zero]
    exact squeeze_zero_norm (fun b => le_of_tendsto (A.tends b).norm
      ((A.estimate b).filter_mono (refines l))) A.small

def result : Data V B P Q := { D with
  S := A.functional
  positive := fun f => le_of_forall_pos_le_add fun ε he => neg_le_iff_add_nonneg.mp
    (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (A.tends _))
      ((A.positive f ε he).filter_mono (refines l)))
  hermitian := fun f g => sub_eq_zero.mp (tendsto_nhds_unique
    (((continuous_star.tendsto _).comp (A.tends _)).sub (A.tends _))
    ((A.hermitian f g).mono_left (refines l)))
  normal := tendsto_nhds_unique (A.tends _) (A.normal.mono_left (refines l)) }

def regular (L : Regular D) : Regular A.result := { L with }

end Family
end
end Theory.SchwingerLimit
