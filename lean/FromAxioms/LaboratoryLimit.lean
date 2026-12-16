import FromAxioms.QuantumConsequences
import FromAxioms.GramCompletion

/-!
# Building a field domain from finite experiments

A is an algebra of histories with composition, coherent superposition
and reversal. It need not be complete or normed. Use finite matrix
realizations of those operations at increasing resolution. For each
resolution take an original laboratory preparation. Whenever all
history averages converge, their limits determine a Hilbert space,
a unit vacuum and a dense, invariant domain for the history operators.
There is no postulated infinite-dimensional space or operator norm bound.
-/
namespace FromAxioms.LaboratoryLimit
open Filter Topology Matrix QuantumConsequences QuantumTheory QubitFromModel
  StateAutomorphisms
open scoped ComplexOrder
noncomputable section

structure State (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  mean : A →ₗ[ℂ] ℂ
  unit : mean 1 = 1
  hermitian : ∀ a, mean (star a) = star (mean a)
  positive : ∀ a, 0 ≤ (mean (star a * a)).re

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

section Experiments
variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
    {S : Set V} {M : Model ρ S F H} {ops : Family F}

structure Samples (ops : Family F) (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  size : ℕ → ℕ
  prepare : ∀ n, (F (size n + 1)).Space
  allowed : ∀ n, prepare n ∈ (ops (size n + 1)).states
  eval : ∀ n, A →⋆ₐ[ℂ] Matrix (Fin (size n + 1)) (Fin (size n + 1)) ℂ

variable (rules : Rules M ops) (P : Samples ops A)

def matrix (n : ℕ) :=
  (coordinates rules (show 1 ≤ P.size n + 1 by omega)).choose (P.prepare n)

theorem physical (n : ℕ) : matrix rules P n ∈ densities (Fin (P.size n+1)) :=
  (coordinates rules (show 1 ≤ P.size n + 1 by omega)).choose_spec.states.mapsTo (P.allowed n)

def average (a : A) (n : ℕ) := (matrix rules P n * P.eval n a).trace

theorem conjugate (a : A) (n : ℕ) :
    average rules P (star a) n = star (average rules P a n) := by
  rw [average,average,← trace_conjTranspose,conjTranspose_mul,
    (physical rules P n).1.isHermitian.eq,trace_mul_comm,map_star,star_eq_conjTranspose]

theorem nonnegative (a : A) (n : ℕ) : 0 ≤ (average rules P (star a * a) n).re := by
  rw [average,map_mul,map_star,star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp
    (((physical rules P n).1.mul_mul_conjTranspose_same _).trace_nonneg)).1

def converges := ∀ a, ∃ z, Tendsto (average rules P a) atTop (𝓝 z)

/-- All linearity, adjoint, normalization and positivity laws are
inherited from the finite laboratories. -/
def limit (h : converges rules P) : State A where
  mean := {
    toFun a := (h a).choose
    map_add' a b := by
      apply tendsto_nhds_unique (h (a+b)).choose_spec
      apply ((h a).choose_spec.add (h b).choose_spec).congr'
      exact Eventually.of_forall fun n => by simp [average,Matrix.mul_add]
    map_smul' c a := by
      apply tendsto_nhds_unique (h (c • a)).choose_spec
      apply ((h a).choose_spec.const_smul c).congr'
      exact Eventually.of_forall fun n => by simp [average]
  }
  unit := by
    apply tendsto_nhds_unique (h 1).choose_spec
    have eq (n : ℕ) : average rules P 1 n = 1 := by
      rw [average,map_one,Matrix.mul_one,(physical rules P n).2]
    rw [funext eq]
    exact tendsto_const_nhds
  hermitian a := by
    apply tendsto_nhds_unique (h (star a)).choose_spec
    exact (h a).choose_spec.star.congr' (Eventually.of_forall fun n => (conjugate rules P a n).symm)
  positive a := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h (star a * a)).choose_spec)
    (Eventually.of_forall (nonnegative rules P a))

theorem moments (h : converges rules P) (a : A) :
    Tendsto (average rules P a) atTop (𝓝 ((limit rules P h).mean a)) :=
  (h a).choose_spec

end Experiments

namespace State

variable [StarModule ℂ A] (s : State A)

/-- The form can be degenerate. Histories with zero norm are
identified with zero by the canonical map into the completion. -/
@[instance_reducible] def form : PreInnerProductSpace.Core ℂ A where
  inner x y := s.mean (star x * y)
  conj_inner_symm x y := by
    rw [starRingEnd_apply,← s.hermitian,star_mul,star_star]
  re_inner_nonneg := s.positive
  add_left x y z := by rw [star_add,add_mul,map_add]
  smul_left x y z := by rw [star_smul,smul_mul_assoc,map_smul,starRingEnd_apply,smul_eq_mul]

def model := GramCompletion.build s.form

abbrev Domain := ↥(LinearMap.range s.model.j)
def ket : A →ₗ[ℂ] s.Domain := s.model.j.rangeRestrict
def vacuum : s.Domain := s.ket 1

theorem onto : Function.Surjective s.ket := s.model.j.surjective_rangeRestrict

theorem dense : Dense (Set.range (fun v : s.Domain => (v : s.model.F))) := by
  apply s.model.dense.mono
  rintro _ ⟨x,rfl⟩
  exact ⟨s.ket x,rfl⟩

theorem pair (x y : A) : inner ℂ (s.ket x) (s.ket y) = s.mean (star x * y) :=
  s.model.gram x y

theorem unit_norm : ‖s.vacuum‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),vacuum,pair,star_one,one_mul,s.unit]
  simp

/-- Multiplication on the left descends to equivalence classes even
when it is unbounded in the norm induced by the observations. -/
theorem well_defined {x y : A} (e : s.ket x = s.ket y) (a : A) :
    s.ket (a*x) = s.ket (a*y) := by
  apply ext_inner_left ℂ
  intro v
  obtain ⟨b,rfl⟩ := s.onto v
  have h := congrArg (fun z => inner ℂ (s.ket (star a * b)) z) e
  simpa only [pair,star_mul,star_star,mul_assoc] using h

def representative : s.Domain →ₗ[ℂ] A :=
  (LinearMap.exists_rightInverse_of_surjective s.ket
    (LinearMap.range_eq_top.mpr s.onto)).choose

theorem right_inverse (v : s.Domain) : s.ket (s.representative v) = v :=
  LinearMap.congr_fun (LinearMap.exists_rightInverse_of_surjective s.ket
    (LinearMap.range_eq_top.mpr s.onto)).choose_spec v

def op (a : A) : Module.End ℂ s.Domain :=
  s.ket.comp ((Algebra.lmul ℂ A a).comp s.representative)

theorem apply_ket (a b : A) : s.op a (s.ket b) = s.ket (a*b) :=
  s.well_defined (s.right_inverse _) a

def representation : A →ₐ[ℂ] Module.End ℂ s.Domain where
  toFun := s.op
  map_zero' := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := s.onto v
    rw [apply_ket,zero_mul,map_zero,LinearMap.zero_apply]
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := s.onto v
    rw [apply_ket,one_mul,Module.End.one_apply]
  map_add' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := s.onto v
    rw [LinearMap.add_apply,apply_ket,apply_ket,apply_ket,add_mul,map_add]
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := s.onto v
    rw [Module.End.mul_apply,apply_ket,apply_ket,apply_ket,mul_assoc]
  commutes' z := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := s.onto v
    rw [apply_ket,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply]

theorem adjoint (a : A) (u v : s.Domain) :
    inner ℂ u (s.representation a v) = inner ℂ (s.representation (star a) u) v := by
  obtain ⟨x,rfl⟩ := s.onto u
  obtain ⟨y,rfl⟩ := s.onto v
  change inner ℂ _ (s.op _ _) = inner ℂ (s.op _ _) _
  rw [apply_ket,apply_ket,pair,pair,star_mul,star_star,mul_assoc]

theorem create (a : A) : s.representation a s.vacuum = s.ket a := by
  change s.op a (s.ket 1) = _
  rw [apply_ket,mul_one]

theorem expectation (a : A) : inner ℂ s.vacuum (s.representation a s.vacuum) = s.mean a := by
  rw [create,vacuum,pair,star_one,one_mul]

theorem cyclic (v : s.Domain) : ∃ a, s.representation a s.vacuum = v := by
  obtain ⟨a,rfl⟩ := s.onto v
  exact ⟨a,s.create a⟩

end State
end
end FromAxioms.LaboratoryLimit
