import math.WeakGravity
import math.PhotonSource
import math.PartOnePremises

/-!
# Response, calibration and time evolution

The physical source predicates allow different response laws. In the
two-vector sector, a zero-frequency test decides whether a free light
mode exists once the energy comparison has been made.
-/
namespace Theory.FieldCalibration
noncomputable section
open Set Filter Topology Forces

section Metric
open WeakField VariationalResponse

theorem cover_of_packets {K : Symbol} {Ω : Set Vec}
    (packets : ∀ k h, Free K k h → ∃ p : ℕ → Vec,
      (∀ n, p n ∈ Ω ∨ -p n ∈ Ω) ∧ Tendsto p atTop (𝓝 k)) : CoversWaves K Ω := by
  intro k h free
  obtain ⟨p,hp,lim⟩ := packets k h free
  let U := closure Ω ∪ (fun x : Vec => -x) ⁻¹' closure Ω
  have hc : IsClosed U := isClosed_closure.union (isClosed_closure.preimage continuous_neg)
  exact hc.mem_of_tendsto lim (Eventually.of_forall fun n =>
    (hp n).imp (fun a => subset_closure a) (fun a => subset_closure a))
end Metric

section Electromagnetism
open LocalInertial

/-- Simple flat divergence has exactly the affine-field calibration.
This specifies one law, and does not force all laws to have its order. -/
theorem divergence_law {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (p : A →ₐ[ℝ] ℝ) (x : Fin 4 → A)
    (hx : Coordinates δ x) : Calibrated δ p x (fun _ _ _ d => source d) := by
  intro M N _ _
  exact congrArg source (funext (slope δ p x hx M N))
end Electromagnetism
section Light
open PhotonFromStability PhotonElimination PhotonAction PhotonEnergy MassiveResponse

/-- A homogeneous, source-free, static solution with a nonzero light
component is enough. Its field strength can vanish. The conclusion is
a propagating null solution with nonzero field strength. -/
theorem static_iff_light_of_bound {M g b d u v L : ℝ}
    (bound : PremiseLinks.EnergyFloor (range (energy M g b d u v)) L) (mass : 0 < M) :
    lightMode M g b d u v ↔
      ∃ A B, A ≠ 0 ∧ extremum M g b d u v 0 0 A B := by
  have hk : |ksq (0 : Vec)| < M^2 := by simpa [ksq,kdot] using sq_pos_of_pos mass
  have zero (A : Vec) : effective M g 0 A = 0 := by
    have h : leading 0 A = 0 := by simpa [leading] using maxwell_scale 0 0 A
    rw [effective,h,smul_zero]
  rw [massless_iff bound mass]
  constructor
  · intro hu
    obtain ⟨B,hB⟩ := (solved bound mass hk 0 1).mpr (by rw [zero,hu,zero_smul,add_zero])
    exact ⟨1,B,one_ne_zero,hB⟩
  · rintro ⟨A,B,ha,hb⟩
    have eq := (solved bound mass hk 0 A).mp ⟨B,hb⟩
    rw [zero,zero_add] at eq
    exact (smul_eq_zero.mp eq).resolve_right ha
end Light
end
end Theory.FieldCalibration
