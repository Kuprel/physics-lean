import FromAxioms.SourceReconstruction

/-!
# Weighted experiments for the finite source theorem

The input family specifies the preparations, tests and reversible devices
to be identified. The only other numerical data here are the total
readings and joint tables. The numbered clauses below give their laws.
No dimension, test completeness, group of gates or matrix chart is supplied.
-/
namespace FromAxioms
noncomputable section
open Set StateCount QuantumTheory Apart Products TestCones Laboratory Reconstruction
open scoped TensorProduct

/-- Numerical readings, with no laws attached. -/
structure FiniteData (F : ℕ → System.{0}) where
  total : ∀ n, Module.Dual ℝ (F n).Space
  table : ∀ a b, (F (a*b)).Space →ₗ[ℝ] (F a).Space ⊗[ℝ] (F b).Space

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

namespace SourceNode
/-- A1 in finite weighted coordinates. The cone already contains zero,
positive multiples and sums. The normalized slice is the actual state set. -/
def A1.weighted : Prop :=
  ∀ n, (∀ x ∈ (F n).cone, x ≠ 0 → 0 < d.total n x) ∧
    (O n).states = {x ∈ (F n).cone | d.total n x = 1} ∧
    (1 ≤ n → (O n).states.Nonempty)

/-- A9 on weighted states. Tests separate the local states, and a
joint table determines its preparation at any weight. -/
def A9.weighted : Prop :=
  (∀ n, Separates (A := F n) (O n).effects) ∧
  ∀ a b, 1 ≤ a → 1 ≤ b → InjOn (d.table a b) (F (a*b)).cone

/-- A4 expressed using the two marginals of one joint preparation.
There is no independence equation for joint probabilities here. -/
def A4.marginals : Prop :=
  ∀ a b, 1 ≤ a → 1 ≤ b → ∀ x ∈ (O a).states, ∀ y ∈ (O b).states,
    ∃ z ∈ (O (a*b)).states,
      (∀ e ∈ (O a).effects, d.total b (slice (d.table a b z) e) = e x) ∧
        slice (d.table a b z) (d.total a) = y

/-- A5 on the two ports of the same table. Only actual tests enter. -/
def A5.ports : Prop :=
  ∀ a b, 1 ≤ a → 1 ≤ b → ∀ z ∈ (F (a*b)).cone,
    (∀ e ∈ (O a).effects, let y := slice (d.table a b z) e
      0 < d.total b y → ∃ v ∈ (O b).states, ∀ f ∈ (O b).effects, f y / d.total b y = f v) ∧
    (∀ f ∈ (O b).effects,
      let x := slice (TensorProduct.comm ℝ _ _ (d.table a b z)) f
      0 < d.total a x → ∃ u ∈ (O a).states, ∀ e ∈ (O a).effects, e x / d.total a x = e u)

/-- A6 includes the certain event, binary complements, nonnegative
joint frequencies and the normalization of the combined record. -/
def A6.frequencies : Prop :=
  (∀ n, d.total n ∈ (O n).effects ∧ ∀ e ∈ (O n).effects, d.total n - e ∈ (O n).effects) ∧
  ∀ a b, 1 ≤ a → 1 ≤ b →
    (∀ z, d.total b (slice (d.table a b z) (d.total a)) = d.total (a*b) z) ∧
    ∀ z ∈ (F (a*b)).cone, ∀ e ∈ (O a).effects, ∀ f ∈ (O b).effects,
      0 ≤ f (slice (d.table a b z) e)
end SourceNode

namespace FiniteData
open SourceNode
variable (a1 : A1.weighted O d) (a4 : A4.marginals O d)
  (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)

def weight (n : ℕ) : Weight (F n) := ⟨d.total n,(a1 n).1⟩

def tests (n : ℕ) : TestsFor (F n) where
  tests := (O n).effects
  total := d.total n
  complement := (a6.1 n).2
  separates := a9.1 n
  valid := by
    intro e he x hx
    by_cases zero : x = 0
    · simp [zero]
    obtain ⟨y,hy,eq⟩ := normalize (weight O d a1 n) hx zero
    have state : y ∈ (O n).states := (a1 n).2.1.symm ▸ hy
    rw [eq,map_smul,smul_eq_mul]
    exact mul_nonneg ((a1 n).1 _ hx zero).le ((O n).valid _ he state).1

def tomography : Laboratory.Tomography F :=
  fun a b ha hb => ⟨d.table a b,a9.2 a b ha hb⟩

def labs : Labs (tomography O d a9) where
  tests := tests O d a1 a6 a9
  odds a b ha hb := (a6.2 a b ha hb).2
  left := by
    intro a b ha hb z hz e he _ h
    obtain ⟨v,hv,hf⟩ := (a5 a b ha hb z hz).1 e he h
    rw [(a1 b).2.1] at hv
    exact ⟨v,hv,hf⟩
  right := by
    intro a b ha hb z hz f hf _ h
    obtain ⟨u,hu,he⟩ := (a5 a b ha hb z hz).2 f hf h
    rw [(a1 a).2.1] at hu
    exact ⟨u,hu,he⟩
  separate := by
    intro a b ha hb
    have inputs : Compatible (tomography O d a9 a b ha hb)
        (weight O d a1 a) (weight O d a1 b) (O a).effects := by
      intro x hx y hy
      obtain ⟨z,hz,l,r⟩ := a4 a b ha hb x (by rw [(a1 a).2.1]; exact hx)
        y (by rw [(a1 b).2.1]; exact hy)
      rw [(a1 _).2.1] at hz
      exact ⟨z,hz.1,l,r⟩
    have present (k : ℕ) (hk : 1 ≤ k) : (base (weight O d a1 k)).Nonempty := by
      have h := (a1 k).2.2 hk
      rw [(a1 k).2.1] at h
      exact h
    exact ⟨_,_,⟨labs_of_compatible _ _ _ _ inputs (present a ha) (present b hb)⟩⟩

local notation "L₀" => labs O d a1 a4 a5 a6 a9

def devices : Dynamics L₀ where
  changes n := (O n).changes
  onto := by
    intro n f hf
    have eq : (O n).states = base ((L₀).tests n).weight := (a1 n).2.1
    rw [← eq]
    exact (O n).onto _ hf

local notation "D₀" => devices O d a1 a4 a5 a6 a9

private theorem operations_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P Q : ModelOperations.Operations V) (s : P.states = Q.states)
    (e : P.effects = Q.effects) (g : P.changes = Q.changes) : P = Q := by
  cases P
  cases Q
  simp only at s e g
  subst_vars
  rfl

/-- The observed states, tests and changes coincide with the input
family. No freedom to replace the tests or to add controls remains. -/
theorem same : observed D₀ = O := by
  funext n
  exact operations_eq _ _ (a1 n).2.1.symm rfl rfl

theorem units {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    LaboratoryPairs.Units L₀ ha hb :=
  ⟨(a6.1 a).1,(a6.1 b).1,(a6.2 a b ha hb).1⟩

theorem mixture (n : ℕ) (a1 : A1.weighted O d) : A1 (O n) :=
  preparations (weight O d a1 n) _ (a1 n).2.1

end FiniteData
end
end FromAxioms
