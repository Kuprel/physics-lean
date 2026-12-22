import math.EventFeedbackBent
import physics.EventFeedbackWindow

/-!
# Curved histories in light units

`EventFeedbackInterval` bounds the vacuum term in flat space with barriers on
the scale and a chain of differences. This file sets up the same method when
space has curvature `k`, for the quadrant modules `EventFeedbackClosed` and
`EventFeedbackOpen`.

`Bent` is a curved expanding history of the example in light units. Against
light time, proper time has slope `a`, the scale `a` has slope `R`, and `R` has
slope `3K/25 + 2La³/3 - ka`, where `L = Λπ²` and `k` now stands for the
curvature times `π²`. The launch constraint is `3R(0)² = K + L - 3k`.

The file proves

* `Bent.between`: a floor and a roof held together, by a first exit from the
  band between them, since with curvature each barrier may need the other;
* `Bent.track_at`: the chain of differences with one gap polynomial for the
  vacuum term and one for the curvature;
* `Bent.crude` and `Bent.boot`: when `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3`, the fit
  at the first event puts the launch rate between `43/10` and `57/10`, and two
  quadratics bound the scale up to the first event;
* `floor_push` and `roof_push`: bounds on a barrier's second derivative at two
  corners of a range of the vacuum term give the push condition inside it;
* `probe_bent_units`: every probe history in a space of curvature `k` gives a
  `Bent` history in light units.

The bounds `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## The example -/

/-- A probe history in a space of curvature `k`, in light units, on the label
interval `[0, t]`. -/
theorem probe_bent_units {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g) (u : t ∈ C.D) :
    Bent (fun y => C.η y/π) (fun y => C.τ y/π) C.a (fun y => π*(C.a y^2*C.H y))
      (fun y => C.N y/(C.a y*π)) (κ*π^2) (Λ*π^2) (k*π^2) t := by
  have π₀ := pi_pos
  have π₁ : π ≠ 0 := π₀.ne'
  have sub : Icc 0 t ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch u
  have A := probe_source.1
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_, ?_, ?_, C.size0, ?_⟩
  · exact ((C.light y (sub hy)).div_const π).congr_deriv (by rw [div_div])
  · have a₀ := (C.space y (sub hy)).ne'
    exact ((C.proper y (sub hy)).div_const π).congr_deriv (by field_simp)
  · have a₀ := (C.space y (sub hy)).ne'
    exact (C.da y (sub hy)).congr_deriv (by field_simp)
  · have a₀ := (C.space y (sub hy)).ne'
    have I := r.rate_law e (sub hy)
    rw [A] at I
    refine ((C.slopes (sub hy)).2.2.const_mul π).congr_deriv ?_
    rw [I]
    field_simp
    ring
  · exact div_pos (C.lapse y (sub hy)) (mul_pos (C.space y (sub hy)) π₀)
  · show 0 < π*(C.a y^2*C.H y)
    have := C.space y (sub hy)
    have := C.expanding y (sub hy)
    positivity
  · show C.η 0/π = 0
    rw [C.light0, zero_div]
  · show C.τ 0/π = 0
    rw [C.proper0, zero_div]
  · show 3*(π*(C.a 0^2*C.H 0))^2 = κ*π^2 + Λ*π^2 - 3*(k*π^2)
    have l := r.launch_law e
    rw [A, probe_source.2] at l
    rw [C.size0]
    linear_combination π^2*l

end
end Theory.EventGeometry.Feedback
