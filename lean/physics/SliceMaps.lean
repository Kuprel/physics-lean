import math.SliceMaps
import physics.SliceLinear

/-!
# Multilinear operators on spatial profiles

Use the range of time restriction with its inherited weighted supremum
norm. An algebraic right inverse chooses representatives. All estimates
and all Euclidean values depend only on the restriction.
-/
namespace Theory.SliceMaps
open BulkDistribution (Test)
open SliceSections (sectionAt)
open SliceChain SliceTube
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open HeatWords (domain)
open Filter Topology
noncomputable section
variable {ι : Type} {k : ℕ} {t : ℝ} {ht : Weak t}

variable [Fintype ι] (A : Model ht)

def multi (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Spatial) (K A) where
  toFun f := V A (word b f) z
  map_update_add' := by
    intro _ f i x y
    rw [update,update,update,map_add]
    exact SliceLinear.add A _ _ _ _ _ p
  map_update_smul' := by
    intro _ f i c x
    rw [update,update,map_smul,← Complex.coe_smul]
    exact SliceLinear.smul A _ _ _ (map_smul (sectionAt 0) c (choose x)) p

theorem bound (k : ℕ) :
    ∃ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Fin k → Option ι) (z : ι → ℂ) (y : ℝ),
      0 < y → y ≤ 1 → (∀ i, y ≤ -(z i).im) →
      ∀ f, ‖V A (word b f) z‖ ≤ B * (1+‖z‖)^d / y^d * ∏ i, ‖f i‖ := by
  obtain ⟨d,B,h,w⟩ := SliceLinear.growth (ι := ι) A k
  refine ⟨d,B,h,fun b z y p q r f => ?_⟩
  have a := w (word b f) (length _ _) z y p q r
  rw [factors] at a
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact a.trans_eq (by ring)

theorem control (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖multi A b p f‖ ≤ C * ∏ i, ‖f i‖ := by
  obtain ⟨d,B,h,w⟩ := bound (ι := ι) A k
  obtain ⟨y,a,c,r⟩ := FiniteTube.depth p
  exact ⟨_,by positivity,w b z y a c (fun i => (r i).le)⟩

def operator (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Spatial) (K A) :=
  MultilinearMap.mkContinuous (𝕜 := ℝ) (E := fun _ : Fin k => Spatial) (G := K A)
    (multi A b p) (control A b p).choose (control A b p).choose_spec.2

theorem apply (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) (f : Fin k → Spatial) :
    operator A b p f = V A (word b f) z := rfl

end
end Theory.SliceMaps
