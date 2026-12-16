import FromAxioms.LaboratoryPairs

/-!
# From the recorded local tests to the joint readout

The tensor table gives four binary outcome probabilities. A6 for these
actual records supplies every local yes-yes test. Thus appending a bit
and calibrating the pair use the same experimental input.
-/
namespace FromAxioms.JointOutcomes
noncomputable section
open Set StateCount Laboratory Reconstruction LaboratoryPairs Products
open SourceNode CompleteReadouts WeightedTables
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
    (D : Dynamics L) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)

def answer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w e : Module.Dual ℝ V) (i : Bool) := if i then e else w - e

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

/-- A6 on grouped pairs of binary outcomes. -/
def Recorded : Prop :=
  ∀ e ∈ (observed D a).effects, ∀ f ∈ (observed D b).effects,
    A6 (observed D (a*b)) (table L ha hb e f)

variable {ha hb} (u : Units L ha hb)

include u in
/-- In a model with all bounded linear tests, every such grouping
is available. This implication is used only to check the example. -/
theorem of_full (full : ∀ g : Module.Dual ℝ (F (a*b)).Space,
    MapsTo g (observed D (a*b)).states (Icc 0 1) → g ∈ (observed D (a*b)).effects) :
    Recorded D ha hb := by
  intro e he f hf p hp
  let t := table L ha hb e f
  let q (i : Outcome) := Complex.reCLM.toLinearMap.comp
    ((Matrix.entryLinearMap ℝ ℂ i i).comp t)
  have read (z) (i) : q i z = (t z i i).re := rfl
  refine ⟨∑ i, p i • q i,full _ ?_,fun x _ => ?_⟩
  · intro x hx
    have pos (i : Outcome) : 0 ≤ q i x := by
      rw [read,diagonal]
      apply L.odds a b ha hb x hx.1
      · unfold answer
        split
        · exact he
        · exact (L.tests a).complement _ he
      · unfold answer
        split
        · exact hf
        · exact (L.tests b).complement _ hf
    have total : ∑ i, q i x = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [read,t,diagonal,Fintype.sum_bool,answer,if_true,Bool.false_eq_true,
        if_false,LinearMap.sub_apply,map_sub]
      linarith [u.total x,show (L.tests (a*b)).total x = 1 from hx.2]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg
        (by rcases hp i with h|h <;> simp [h]) (pos i)
    · rw [← total]
      apply Finset.sum_le_sum
      intro i _
      rcases hp i with h|h <;> simp [h,pos i]
  · simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,read,t]

variable {n m : ℕ} (X : Complete (observed D a) n) (Y : Complete (observed D b) m)
  (record : Recorded D ha hb)

def joint : Joint X Y (observed D (a*b)) where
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
  prepare := independent D u
  retain := by
    intro z i
    have cases := condition D u z ⟨_,X.test i⟩
    constructor
    · intro pos
      obtain ⟨y,h⟩ := cases.1 pos
      exact ⟨y,fun j => h ⟨_,Y.test j⟩⟩
    · intro lt
      obtain ⟨y,h⟩ := cases.2 lt
      exact ⟨y,fun j => h ⟨_,Y.test j⟩⟩
  record := fun i j => record _ (X.test i) _ (Y.test j)

def Available : Prop :=
  ∀ k, ∀ hk : 1 ≤ k, Units L hk (show 1 ≤ 2 by decide) ∧ Recorded D hk (show 1 ≤ 2 by decide)

theorem append (avail : Available D) (bit : Complete (observed D 2) 2) :
    Append (observed D) bit := by
  intro k Q
  obtain ⟨u,h⟩ := avail (ManyTables.size k) (Nat.one_le_pow _ _ (by decide))
  exact ⟨joint D u Q bit h⟩

def pair (avail : Available D) (bit : Complete (observed D 2) 2) :
    Joint bit bit (observed D 4) :=
  joint D (avail 2 (by decide)).1 bit bit (avail 2 (by decide)).2

theorem pair_matches (avail : Available D) (bit : Complete (observed D 2) 2) :
    PairRecords.Matches D bit (pair D avail bit) :=
  fun k i j => (ProductLimits.read ((Laboratory.pair L).table (PairRecords.probes L k))
    (bit.p i) (bit.p j)).symm

end
end FromAxioms.JointOutcomes
