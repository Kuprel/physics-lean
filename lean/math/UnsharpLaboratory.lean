import math.MatrixLabs
import math.PairRecords
import math.BinaryDiscrimination

/-!
# A dense set of tests with no perfect discrimination

Every preparation and reversible change of the matrix laboratory is
retained. A test can exclude an outcome only if that outcome is
impossible for every preparation. The laboratory admits all constant
tests and all tests strictly between zero and one.
-/
namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations QuantumCone StateAutomorphisms MatrixLabs
open StateCount TestCones Postselection Apart Laboratory Reconstruction
open ModelOperations
open scoped ComplexOrder

variable {n : ℕ}
local notation "V" => Space n
local notation "S" => Operations.states (family n)
local notation "w" => TestsFor.total (MatrixLabs.tests n)

def Allowed (e : Module.Dual ℝ V) : Prop :=
  e ∈ (family n).effects ∧ ∀ x ∈ S, ∀ y ∈ S,
    (e x = 0 → e y = 0) ∧ (e x = 1 → e y = 1)

theorem unit {x : V} (hx : x ∈ S) : w x = 1 := by
  change MatrixLabs.read 1 x = 1
  rw [MatrixLabs.total,show x.val.trace = 1 from hx.2,Complex.one_re]

theorem certain (n : ℕ) : Allowed (MatrixLabs.tests n).total := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [unit hx]
    exact ⟨zero_le_one,le_rfl⟩
  · rw [unit hx,unit hy]
    simp

theorem complement {e : Module.Dual ℝ V} (he : Allowed e) : Allowed (w - e) := by
  refine ⟨(MatrixLabs.tests n).complement _ he.1,?_⟩
  intro x hx y hy
  obtain ⟨zero,one⟩ := he.2 x hx y hy
  rw [LinearMap.sub_apply,LinearMap.sub_apply,unit hx,unit hy]
  exact ⟨fun h => by rw [one (by linarith)]; norm_num,
    fun h => by rw [zero (by linarith)]; norm_num⟩

/-- Independently reverse the binary report with probability t. -/
def blur (t : ℝ) (e : Module.Dual ℝ V) : Module.Dual ℝ V :=
  (1 - 2*t) • e + t • w

theorem blur_apply {e : Module.Dual ℝ V} {x} (hx : x ∈ S) (t : ℝ) :
    blur t e x = (1 - 2*t) * e x + t := by
  simp only [blur,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,unit hx,mul_one]

theorem interior {e : Module.Dual ℝ V} (he : e ∈ (family n).effects) {t : ℝ}
    (small : t ≤ 1/2) {x} (hx : x ∈ S) :
    t ≤ blur t e x ∧ blur t e x ≤ 1 - t := by
  rw [blur_apply hx]
  have h : 0 ≤ 1 - 2*t := by linarith
  have v := (family n).valid e he hx
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg h v.1)
  · linarith [mul_le_of_le_one_right h v.2]

theorem allowed_blur {e : Module.Dual ℝ V} (he : e ∈ (family n).effects) {t : ℝ}
    (ht : 0 < t) (small : t ≤ 1/2) : Allowed (blur t e) := by
  constructor
  · intro x hx
    obtain ⟨lo,hi⟩ := interior he small hx
    exact ⟨ht.le.trans lo,hi.trans (sub_le_self _ ht.le)⟩
  · intro x hx _ _
    obtain ⟨lo,hi⟩ := interior he small hx
    constructor <;> intro h <;> exfalso <;> linarith

def menu (n : ℕ) : TestsFor (quantumSystem n) where
  tests := {e | Allowed e}
  total := (MatrixLabs.tests n).total
  valid := fun _ he => (MatrixLabs.tests n).valid _ he.1
  complement := fun _ he => complement he
  separates := by
    intro x hx y hy eq
    apply (MatrixLabs.tests n).separates x hx y hy
    intro e he
    have h := eq _ (allowed_blur he (show (0:ℝ) < 1/4 by norm_num) (by norm_num))
    have u := eq _ (certain n)
    simp only [blur,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
    linarith
end
end Theory.UnsharpLaboratory
