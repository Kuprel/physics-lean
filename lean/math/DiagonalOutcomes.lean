import math.JointOutcomes
import math.LaboratoryPairs

namespace Theory.JointOutcomes
noncomputable section
open Set StateCount Laboratory Reconstruction LaboratoryPairs Products
open CompleteReadouts WeightedTables
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
    (D : Dynamics L) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)

def table (L : Labs T) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (e : Module.Dual ℝ (F a).Space) (f : Module.Dual ℝ (F b).Space) :
    (F (a*b)).Space →ₗ[ℝ] Matrix Outcome Outcome ℂ :=
  (Matrix.diagonalLinearMap _ ℝ ℂ).comp (LinearMap.pi fun i : Outcome =>
    Complex.ofRealCLM.toLinearMap.comp
      (TensorProduct.dualDistrib ℝ _ _
        (answer (L.tests a).total e i.1 ⊗ₜ[ℝ] answer (L.tests b).total f i.2) ∘ₗ
        (T a b ha hb).table))

theorem diagonal (L : Labs T) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (e f z) (i : Outcome) :
    (table L ha hb e f z i i).re = answer (L.tests b).total f i.2
      (slice ((T a b ha hb).table z) (answer (L.tests a).total e i.1)) := by
  change (Matrix.diagonal (fun j : Outcome =>
    (TensorProduct.dualDistrib ℝ _ _
      (answer (L.tests a).total e j.1 ⊗ₜ[ℝ] answer (L.tests b).total f j.2)
        ((T a b ha hb).table z) : ℂ)) i i).re = _
  rw [Matrix.diagonal_apply_eq,Complex.ofReal_re,ProductLimits.read]

variable {ha hb} (u : Units L ha hb) {n m : ℕ}
    (X : Complete (observed D a) n) (Y : Complete (observed D b) m)

/-- Normalization on the base gives an identity of linear forms on the
entire space, including slices of weight zero. -/
theorem sum_tests (Q : Complete (observed D b) m) : ∑ i, Q.p i = (L.tests b).total := by
  apply LinearMap.ext_on (WeightedReachability.base_spans (L.tests b).weight)
  intro y hy
  rw [LinearMap.sum_apply,Q.total y hy]
  exact hy.2.symm

include u in
/-- The tensor of any two deterministic preparations gives a corner of
the table. The scalar normalization follows from the tensor unit. -/
theorem corner (t : Fin n × Fin m) :
    ∃ z : (observed D (a*b)).states, ∀ v : Fin n × Fin m,
      Y.p v.2 (slice ((T a b ha hb).table z.val) (X.p v.1)) =
        if v = t then 1 else 0 := by
  obtain ⟨z,hz,eq⟩ := Laboratory.independent L a b ha hb _ (X.state t.1).1 _ (Y.state t.2).1
  have norm : (L.tests (a*b)).total z = 1 := by
    rw [← u.total,eq,slice_product,show (L.tests a).total (X.x t.1) = 1 from (X.state t.1).2,
      one_smul]
    exact (Y.state t.2).2
  refine ⟨⟨z,hz,norm⟩,fun v => ?_⟩
  change Y.p _ (slice ((T a b ha hb).table z) _) = _
  rw [eq,slice_product,map_smul,smul_eq_mul,X.exact_on,Y.exact_on]
  by_cases h : v.1 = t.1 <;> by_cases k : v.2 = t.2 <;> simp [Prod.ext_iff,h,k]

/-- Build the entire probability table before asking which events can be recorded. -/
def coupling : Coupling X Y (observed D (a*b)) where
  E := {
    left := (experiment D u).left
    right := (experiment D u).right
    read := fun x i => X.p i x.val
    bit := fun y j => Y.p j y.val
    both := fun z i j => (experiment D u).both z ⟨_,X.test i⟩ ⟨_,Y.test j⟩
    probLeft := fun x i => (observed D a).valid _ (X.test i) x.property
    probBit := fun y j => (observed D b).valid _ (Y.test j) y.property
    yes := fun z i j => (experiment D u).yes z ⟨_,X.test i⟩ ⟨_,Y.test j⟩
    no := fun z i j => (experiment D u).no z ⟨_,X.test i⟩ ⟨_,Y.test j⟩ }
  left := fun _ _ => rfl
  right := fun _ _ => rfl
  table := fun i j => table L ha hb (X.p i) (Y.p j)
  both := fun z i j => diagonal L ha hb _ _ z.val (true,true)
  rows := by
    intro z i
    change ∑ j, Y.p j (slice ((T a b ha hb).table z.val) (X.p i)) = X.p i (left D u z).val
    rw [← LinearMap.sum_apply,sum_tests D Y,marginal D u z]
  corners := corner D u X Y

end
end Theory.JointOutcomes
