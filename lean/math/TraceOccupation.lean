import math.IndependentTraces
import math.SingletDynamics
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Trace occupation numbers

Use one oscillator label per trace degree from 2 to n. Monomials
in these generators are an independent total family. Their weights
give the time phases of the completed matrix model.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open MvPolynomial Submodule QuantumField
open scoped InnerProductSpace

abbrev Mode (n : ℕ) := Fin (n-1)
abbrev Counts (n : ℕ) := Mode n →₀ ℕ
def size {n : ℕ} (i : Mode n) := i.val + 2
def charge {n : ℕ} (a : Counts n) := Finsupp.weight size a
def Shell (n p : ℕ) := {a : Counts n // charge a = p}

instance finite_shell (n p : ℕ) : Finite (Shell n p) :=
  (Finsupp.finite_of_nat_weight_eq (size (n := n)) (fun i => by unfold size; omega) p).to_subtype

variable {n : ℕ}

theorem homogeneous (a : Counts n) :
    (realize n (monomial a 1)).IsHomogeneous (charge a) := by
  rw [realize,aeval_monomial,map_one,one_mul,charge,Finsupp.weight_apply]
  apply IsHomogeneous.prod _ _ _
  intro i _
  simpa [generators,size,smul_eq_mul,mul_comm] using (matrix_homogeneous n (i.val+2)).pow (a i)

variable [NeZero n]

def encode (n : ℕ) [NeZero n] : Poly (Mode n) →ₐ[ℂ] singlets n :=
  (realize n).codRestrict (singlets n) (fun f => by rw [← realize_range]; exact ⟨_,rfl⟩)

theorem encode_bijective : Function.Bijective (encode n) := by
  refine ⟨fun _ _ e => realize_injective (congrArg Subtype.val e),fun q => ?_⟩
  have h : q.val ∈ (realize n).range := by rw [realize_range]; exact q.property
  obtain ⟨f,e⟩ := h
  exact ⟨f,Subtype.ext e⟩

def lift (n : ℕ) [NeZero n] : Poly (Mode n) →ₗ[ℂ] MatrixSpace n :=
  (matrixVector n).comp (encode n).toLinearMap

def state (a : Counts n) := lift n (monomial a 1)

theorem independent_states : LinearIndependent ℂ (state (n := n)) := by
  have inj : Function.Injective (lift n) := (matrix_injective n).comp encode_bijective.1
  have h := (basisMonomials (Mode n) ℂ).linearIndependent.map'
    (lift n) (LinearMap.ker_eq_bot.mpr inj)
  rw [coe_basisMonomials] at h
  exact h

theorem total_states : CyclicIsometry.Total (state (n := n)) := by
  intro x hx
  apply ClosedImage.total (matrixIn n) x
  intro f
  obtain ⟨g,rfl⟩ := encode_bijective.2 f
  change ⟪lift n g,x⟫_ℂ = 0
  have h : g ∈ span ℂ (Set.range (basisMonomials (Mode n) ℂ)) := by
    rw [Module.Basis.span_eq]
    exact mem_top
  rw [coe_basisMonomials] at h
  induction h using Submodule.span_induction with
  | mem g hg => obtain ⟨a,rfl⟩ := hg; exact hx a
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,inner_add_left,a,b,add_zero]
  | smul _ _ _ a => rw [map_smul,inner_smul_left,a,mul_zero]

theorem state_time (a : Counts n) (t : ℝ) :
    (matrixFlow n).U t (state a) = phase (-t * charge a) • state a := by
  change (matrixFlow n).U t (matrixVector n (encode n (monomial a 1))) =
    _ • matrixVector n (encode n (monomial a 1))
  rw [flow_matrix,← map_smul,← phase_pow]
  exact congrArg (matrixVector n) (Subtype.ext (dilate_homogeneous (phase (-t)) (homogeneous a)))

end
end Theory.MatrixOscillator.TraceBasis
