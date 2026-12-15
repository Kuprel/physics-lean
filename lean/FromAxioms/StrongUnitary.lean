import FromAxioms.CentralPhases

/-!
# Projective unitaries with the strong operator topology

Use pointwise norm convergence on the unitary group. Multiplication and
inversion are continuous because all operators preserve distances. The
projective group carries the quotient topology by scalar phases.
-/
namespace FromAxioms.StrongUnitary

open CentralPhases Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Unitaries (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E ≃ₗᵢ[ℂ] E

instance : Group (Unitaries E) := inferInstanceAs (Group (E ≃ₗᵢ[ℂ] E))

def operator (a : Unitaries E) : E ≃ₗᵢ[ℂ] E := a

theorem ext {a b : Unitaries E} (h : ∀ x, operator a x = operator b x) : a = b :=
  LinearIsometryEquiv.ext h

instance : TopologicalSpace (Unitaries E) :=
  TopologicalSpace.induced (fun a : Unitaries E => fun x => operator a x) inferInstance

instance : T2Space (Unitaries E) := by
  have he : Topology.IsEmbedding (fun a : Unitaries E => fun x => operator a x) :=
    ⟨⟨rfl⟩, fun _ _ h => ext (congrFun h)⟩
  exact he.t2Space

@[simp] theorem identity (x : E) : operator 1 x = x := rfl

@[simp] theorem product (a b : Unitaries E) (x : E) :
    operator (a*b) x = operator a (operator b x) := rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Unitaries E} :
    Continuous f ↔ ∀ x, Continuous (fun t => operator (f t) x) :=
  continuous_induced_rng.trans continuous_pi_iff

theorem eval (x : E) : Continuous (fun a : Unitaries E => operator a x) :=
  continuous_iff.mp continuous_id x

theorem cancel (a : Unitaries E) (x : E) : operator a (operator a⁻¹ x) = x := by
  rw [← product, mul_inv_cancel, identity]

instance : IsTopologicalGroup (Unitaries E) where
  continuous_mul := by
    apply continuous_iff.mpr
    intro x
    rw [continuous_iff_continuousAt]
    intro p
    rw [Metric.continuousAt_iff']
    intro ε he
    have h := half_pos he
    have h1 : ContinuousAt (fun q : Unitaries E × Unitaries E => operator q.2 x) p :=
      ((eval x).comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : Unitaries E × Unitaries E =>
        operator q.1 (operator p.2 x)) p :=
      ((eval (operator p.2 x)).comp continuous_fst).continuousAt
    filter_upwards [Metric.continuousAt_iff'.mp h1 (ε/2) h,
      Metric.continuousAt_iff'.mp h2 (ε/2) h] with q hq hp
    change dist (operator q.1 (operator q.2 x)) (operator p.1 (operator p.2 x)) < ε
    refine (dist_triangle _ (operator q.1 (operator p.2 x)) _).trans_lt ?_
    rw [(operator q.1).isometry.dist_eq]
    exact (add_lt_add hq hp).trans_eq (add_halves ε)
  continuous_inv := by
    apply continuous_iff.mpr
    intro x
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff']
    intro ε he
    filter_upwards [Metric.continuousAt_iff'.mp
      ((eval (operator a⁻¹ x)).continuousAt (x := a)) ε he] with b hb
    rw [cancel] at hb
    rw [← (operator b).isometry.dist_eq, cancel, dist_comm]
    exact hb

def phases (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Subgroup (Unitaries E) where
  carrier := {u | ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, operator u x = c • x}
  one_mem' := ⟨1,norm_one,fun x => (one_smul ℂ x).symm⟩
  mul_mem' := by
    rintro a b ⟨c,hc,ha⟩ ⟨d,hd,hb⟩
    exact ⟨c*d, by rw [norm_mul,hc,hd,one_mul],fun x => by rw [product,ha,hb,mul_smul]⟩
  inv_mem' := by
    rintro a ⟨c,hc,ha⟩
    refine ⟨c⁻¹,by rw [norm_inv,hc,inv_one],fun x => ?_⟩
    apply (operator a).injective
    rw [cancel,ha,smul_inv_smul₀ (show c ≠ 0 by intro h; simp [h] at hc)]

theorem central : phases E ≤ Subgroup.center (Unitaries E) := by
  rintro u ⟨c,_,hu⟩
  apply Subgroup.mem_center_iff.mpr
  intro v
  apply ext
  intro x
  rw [product,product,hu,hu,map_smul]

instance : (phases E).Normal where
  conj_mem u hu v := by
    rw [Subgroup.mem_center_iff.mp (central hu) v, mul_inv_cancel_right]
    exact hu

abbrev PU (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Unitaries E ⧸ phases E

def quotient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Extension (Unitaries E) (PU E) := CentralPhases.quotient _ central

end
end FromAxioms.StrongUnitary
