import math.AdSConstantStress
import math.BTZCylinder
import math.BTZRadii

/-!
# Angular monodromy of the constant-stress developing maps
-/
namespace Theory.AdSCylinder
open Theory.AdSBoundary Theory.AdSGravity Theory.BTZQuotient Real
open scoped ContDiff Topology Matrix.Norms.Operator
noncomputable section

open AdSGlobal (SL action orbit)
open Matrix

/-- The lift of geometric holonomy to the two chiral frames. The
right factor acts inversely in the two-sided action. -/
def pair (a b : ℝ) := (step a (2*π),step b (2*π))

def holonomy (a b : ℝ) := action SL (pair a b)

theorem around (a b t r x : ℝ) :
    develop a b t r (x+2*π) = holonomy a b (develop a b t r x) :=
  equivariant _ _ _ _ _ _

theorem transport (a t : ℝ) :
    (step a (t+2*π)).val = (step a (2*π)).val * (step a t).val := by
  rw [add_comm,step_add]
  rfl

theorem normalized (a : ℝ) :
    (step a 0).val = (1:AdSGlobal.Mat) ∧
    (∀ t, HasDerivAt (fun x => (step a x).val)
      ((hill a).val * (step a t).val) t) ∧
    ∀ X : ℝ → AdSGlobal.Mat, X 0 = 1 →
      (∀ u, HasDerivAt X ((hill a).val * X u) u) → X (2*π) = (step a (2*π)).val :=
  ⟨by rw [step_zero]; rfl,step_left a,fun _ h d => (transport_unique a h d _).symm⟩

theorem frame_change (a b t r x : ℝ) (g : SL × SL) :
    action SL g (develop a b t r (x+2*π)) =
      (action SL g * holonomy a b * (action SL g)⁻¹) (action SL g (develop a b t r x)) := by
  rw [around]
  simp

theorem vacuum_step : step (-1/4) (2*π) = -1 := by
  apply Subtype.ext
  rw [elliptic,show 2*π/2 = π by ring,cos_pi,sin_pi]
  change _ = -(1:AdSGlobal.Mat)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem vacuum_pair : pair (-1/4) (-1/4) = (-1,-1) := by rw [pair,vacuum_step]

theorem vacuum_holonomy : holonomy (-1/4) (-1/4) = 1 :=
  MonoidHom.mem_ker.mp ((AdSGlobal.global_kernel _).mpr (.inr vacuum_pair))

theorem vacuum_periodic (t r : ℝ) : Function.Periodic (develop (-1/4) (-1/4) t r) (2*π) := by
  intro x
  rw [around,vacuum_holonomy]
  rfl

theorem noncentral {a : ℝ} (h : 0 ≤ a) : step a (2*π) ≠ 1 ∧ step a (2*π) ≠ -1 := by
  have e : 0 < (step a (2*π)).val 1 0 := by
    conv => rhs; rw [← sq_sqrt h,hyperbolic]
    change 0 < shear (√a) (2*π)
    rw [shear]
    split
    · positivity
    · rename_i hn
      have hp := lt_of_le_of_ne' (sqrt_nonneg a) hn
      exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) hp
  constructor <;> intro he <;> rw [he] at e
  · change 0 < (1:AdSGlobal.Mat) 1 0 at e
    simp at e
  · change 0 < (-(1:AdSGlobal.Mat)) 1 0 at e
    simp at e

theorem btz_holonomy {a b : ℝ} (ha : 0 ≤ a) :
    holonomy a b ≠ 1 := by
  intro h
  have p := (AdSGlobal.global_kernel (pair a b)).mp (MonoidHom.mem_ker.mpr h)
  rcases p with e|e
  · exact (noncentral ha).1 (congrArg Prod.fst e)
  · exact (noncentral ha).2 (congrArg Prod.fst e)

theorem step_turns (a : ℝ) (j : ℤ) : step a (j*(2*π)) = (step a (2*π))^j := by
  let f : Multiplicative ℝ →* SL :=
    { toFun := fun x => step a x.toAdd
      map_one' := step_zero a
      map_mul' := fun x y => step_add a x.toAdd y.toAdd }
  rw [← zsmul_eq_mul]
  exact map_zpow f (Multiplicative.ofAdd (2*π)) j

theorem turns (a b : ℝ) (j : ℤ) (X : SL) :
    orbit (hill a) (hill b) X (j*(2*π)) = (holonomy a b ^ j) X := by
  change action SL (step a _,step b _) X = _
  rw [step_turns,step_turns,holonomy,← map_zpow]
  rfl

/-- In the BTZ exterior these are exactly the identifications, with
no nontrivial stabilizer, even if both matrices have trace two. -/
theorem btz_fibers {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (X Y : region k l) :
    collapse hk hl X = collapse hk hl Y ↔
      ∃ j : ℤ, X.val = (holonomy (k^2) (l^2) ^ j) Y.val := by
  rw [quotient_orbits]
  simp_rw [turns]

theorem btz_free {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (X : region k l) (j : ℤ) :
    (holonomy (k^2) (l^2) ^ j) X.val = X.val ↔ j = 0 := by
  rw [← turns]
  exact (Subtype.val_inj (a := turn hk hl X (j*(2*π))) (b := X)).trans (free hk hl X j)

theorem distinguishes {L G M J : ℝ} (hL : 0 < L) (hG : 0 < G) (h : |J| ≤ M*L) :
    ¬ IsConj (holonomy (left L G (BTZ.thermalAdS G) 0) (right L G (BTZ.thermalAdS G) 0))
      (holonomy (left L G M J) (right L G M J)) := by
  have k := global_charges (M := BTZ.thermalAdS G) (J := 0) hL hG 0 1 0
    ((AdSVacuumEnergy.charges hL hG 0 1 0 _ _).mpr ⟨rfl,rfl⟩)
  rw [k.1,k.2,vacuum_holonomy,isConj_iff]
  rintro ⟨c,hc⟩
  rw [mul_one,mul_inv_cancel] at hc
  exact btz_holonomy ((real_rates hL hG).mp h).1 hc.symm

end
end Theory.AdSCylinder
