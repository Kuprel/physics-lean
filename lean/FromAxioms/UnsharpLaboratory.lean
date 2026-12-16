import FromAxioms.MatrixLabs
import FromAxioms.LaboratoryPairs
import FromAxioms.BinaryDiscrimination

/-!
# A dense set of tests with no perfect discrimination

Every preparation and reversible change of the matrix laboratory is
retained. A test can exclude an outcome only if that outcome is
impossible for every preparation. The laboratory admits all constant
tests and all tests strictly between zero and one.
-/
namespace FromAxioms.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations QuantumCone StateAutomorphisms MatrixLabs
open StateCount TestCones Postselection Apart Laboratory Reconstruction SourceNode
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

theorem positive {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Odds (MatrixLabs.tomography a b ha hb) (menu a).tests (menu b).tests :=
  fun z hz e he f hf => MatrixLabs.joint ha hb z hz e he.1 f hf.1

def laboratory : Labs MatrixLabs.tomography where
  tests := menu
  odds := fun _ _ ha hb => positive ha hb
  left := by
    intro a b ha hb
    apply (retain_iff _ _ _ (positive ha hb)).mpr
    exact fun z hz e he => conditions _ _ _ (labs.left a b ha hb) (labs.odds a b ha hb) z hz e he.1
  right := by
    intro a b ha hb
    have h : Odds (JointProducts.swap (MatrixLabs.tomography a b ha hb)) (menu b).tests (menu a).tests :=
      fun z hz f hf e he => (JointProducts.read_swap _ e f) ▸ positive ha hb z hz e he f hf
    apply (retain_iff _ _ _ h).mpr
    exact fun z hz e he => conditions _ _ _ (labs.right a b ha hb)
      (LaboratoryPairs.reverse_odds labs ha hb) z hz e he.1
  separate := by
    intro a b ha hb
    have h : ProductPreparations (MatrixLabs.tomography a b ha hb) := (quantumTables a b).prepare
    exact ⟨_,_,⟨labs_of_compatible _ _ _ _ (compatible_of_products _ _ _ _ h)
      (present ha) (present hb)⟩⟩

def devices : Dynamics laboratory where
  changes n := (family n).changes
  onto := MatrixLabs.dynamics.onto

abbrev O := observed devices

theorem states (n : ℕ) : (O n).states = (family n).states := MatrixLabs.normalized n

theorem sequential (n : ℕ) : A3 (O n) := by
  intro g hg e he
  change Allowed e at he
  exact ⟨(DeviceExample.circuits n).before _ hg _ he.1,
    fun x hx y hy => he.2 _ (moves (family n) hg hx) _ (moves (family n) hg hy)⟩

/-- The same setting approximates the desired probability on every input. -/
theorem approximation (n : ℕ) : Approximation (O n) := by
  intro e he ε hε
  rw [states] at he
  let t := min (ε/2) (1/4)
  have ht : 0 < t := by unfold t; positivity
  have small : t ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨blur t e,allowed_blur he ht small,?_⟩
  intro x hx
  rw [states] at hx
  rw [blur_apply hx]
  obtain ⟨lo,hi⟩ := he hx
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩

end
end FromAxioms.UnsharpLaboratory
