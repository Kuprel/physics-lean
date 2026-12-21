import math.CylinderLocalSource
import math.QuadraticCylinder
import math.QuadraticDistributed

/-!
# Reading the rank from localized cylinder currents

Keep the disk parameter, angular centre and pulse area fixed across
ranks. The same input drives both sectors at every resolution. At
different ranks even the probabilities separate by a strictly positive
amount for all sufficiently small supports.
-/
namespace Theory.Cylinder.LocalSource
noncomputable section
set_option autoImplicit false
open Singlet QuadraticWords EuclideanWord.SU2Haar PacketLocalization Filter Topology
open scoped InnerProductSpace

variable {N M : ℕ} (c : 2 ≤ N) (b : 2 ≤ M)
  {z : ℂ} (hz : ‖z‖ < 1) (a : Sphere) (u : ℝ) {d : ℕ → ℝ} (p : ∀ n, 0 < d n)
  (h : Tendsto d atTop (𝓝 0))

def collectiveReading (n : ℕ) : ℝ :=
  ‖(leftModel (positive c) Singlet.field).continuumResponse Singlet.stationary haarS
    (current hz a u p n)‖^2

def boundaryReading (n : ℕ) : ℝ :=
  ‖(rightModel (positive c) Singlet.field).continuumResponse Singlet.stationary haarS
    (current hz a u p n)‖^2

def prediction (N : ℕ) (z : ℂ) (u : ℝ) : ℝ :=
  Squeezing.survival (N^2-1) (2*u*((1-‖z‖^2)^2)⁻¹)

set_option maxHeartbeats 650000 in
theorem matched : collectiveReading c hz a u p = boundaryReading c hz a u p := by
  funext n
  exact congrArg (fun z : ℂ => ‖z‖^2)
    ((distributed_dictionary (positive c) Singlet.stationary haarS).choose_spec.2.2.2
      (current hz a u p n))

include h in
set_option maxHeartbeats 650000 in
theorem reading :
    Tendsto (collectiveReading c hz a u p) atTop (𝓝 (prediction N z u)) := by
  rw [prediction,← size hz a]
  exact (leftModel (positive c) Singlet.field).local_probability (i:=point hz a) (L:=legs hz)
    Singlet.stationary (packets hz) (a:=a) rfl (angular a) (positive c) (point_ne hz a) u p h

variable {u}

include c hz in
theorem decreases (r : N < M) (w : 0 < u) :
    prediction M z u < prediction N z u := by
  have v : N^2-1 < M^2-1 := by
    have e : N^2 < M^2 := by nlinarith
    have k := positive c
    omega
  have t : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  exact Squeezing.survival_decreases (positive c) v (by positivity)

include h in
theorem gap (r : N < M) (w : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      boundaryReading b hz a u p n + ε < collectiveReading c hz a u p n := by
  have e := sub_pos.mpr (decreases c hz r w)
  refine ⟨_,half_pos e,?_⟩
  rw [← matched b hz a u p]
  have m := (reading c hz a u p h).sub (reading b hz a u p h)
  filter_upwards [m.eventually (lt_mem_nhds (half_lt_self e))] with n l
  exact lt_sub_iff_add_lt'.mp l

include h in
theorem rank (w : 0 < u) :
    Tendsto (fun n => collectiveReading c hz a u p n - boundaryReading b hz a u p n)
        atTop (𝓝 0) ↔ N = M := by
  rw [← matched b hz a u p]
  constructor
  · intro l
    have e := sub_eq_zero.mp (tendsto_nhds_unique
      ((reading c hz a u p h).sub (reading b hz a u p h)) l)
    rcases lt_trichotomy N M with v | v | v
    · exact False.elim ((decreases c hz v w).ne e.symm)
    · exact v
    exact False.elim ((decreases b hz v w).ne e)
  rintro rfl
  simp only [sub_self]
  exact tendsto_const_nhds

end
end Theory.Cylinder.LocalSource
