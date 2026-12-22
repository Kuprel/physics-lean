import math.EventFeedbackInterval
import physics.EventFeedbackVacuum

/-!
# The held-out return bounds the vacuum term

`EventFeedbackVacuum` reads the sign of the vacuum term `Λ` from the fourth
return of the example. This file turns the same reading into an interval.

Write `D = τ_t/π - 20/9` for the gap between proper time at the second
event, in units of `π`, and its calibrated forecast `20/9`. Suppose
`|Λ|π² ≤ 1/10`. Then `D` has the sign of `Λ`, and

* `19Λπ²/50 < D < 41Λπ²/100` when `Λ > 0`;
* `2Λπ²/5 < D < 9Λπ²/25` when `Λ < 0`.

So the ratio `Λπ²/D` lies strictly between `100/41` and `25/9`. A measured
return, read on its half cycle, gives `D` and hence an interval for `Λ`.

The proof works in light units: `X = η/π`, `T = τ/π`, the rate `R = π a²H`,
the coupling `K = κπ²` and `L = Λπ²`. Against light time, proper time has
slope `a`, the scale has slope `R`, and `R` has slope `3K/25 + 2La³/3`.

* The fit at the first event pins `R(0)` near `5`: between `5 - 0.211L` and
  `5` when `L > 0`, between `5` and `5.027` when `L < 0`.
* Polynomial barriers in light time keep the scale between two curves. An
  upper barrier needs a first-exit argument, because the vacuum term feeds
  back through `a³`.
* The chain of differences from `EventFeedbackVacuum` carries the bound from
  the first event to the second.

Each barrier step reduces to finitely many rational inequalities, checked by
`norm_num`. Two of them are certified on a mesh of 39 nodes.

The range `|Λ|π² ≤ 1/10` is an assumption of the proof. No existence theory
for the sourced equations is used: the bounds hold for every history that
reaches the readings.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## The example -/

/-- Under any natural response, a coupled history of the example is, in light
units, a flat history: `X = η/π`, `T = τ/π`, `R = π a²H`, `w = N/(aπ)`,
`K = κπ²` and `L = Λπ²`. -/
theorem probe_light_units {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g) (u : t ∈ C.D) :
    Flat (fun y => C.η y/π) (fun y => C.τ y/π) C.a (fun y => π*(C.a y^2*C.H y))
      (fun y => C.N y/(C.a y*π)) (κ*π^2) (Λ*π^2) t := by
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
  · show 3*(π*(C.a 0^2*C.H 0))^2 = κ*π^2 + Λ*π^2
    have l := (r.launch_law e).1
    rw [A, probe_source.2] at l
    rw [C.size0]
    linear_combination π^2*l

/-- Under any natural response with `|Λ|π² ≤ 1/10`, the readings of
`probe_vacuum` bound the vacuum term by proper time at the second event.
With `D = τ_t/π - 20/9`, `D` lies strictly between `19Λπ²/50` and `41Λπ²/100`
when `Λ > 0`, and strictly between `2Λπ²/5` and `9Λπ²/25` when `Λ < 0`. -/
theorem probe_interval {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (small : |Λ| * π^2 ≤ 1/10) :
    (0 < Λ → 19/50*(Λ*π^2) < C.τ t/π - 20/9 ∧ C.τ t/π - 20/9 < 41/100*(Λ*π^2)) ∧
    (Λ < 0 → 2/5*(Λ*π^2) < C.τ t/π - 20/9 ∧ C.τ t/π - 20/9 < 9/25*(Λ*π^2)) := by
  have π₀ := pi_pos
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have τ₀ : 0 < C.τ s := by
    have q := (C.time_increases.lt_iff_lt C.launch us).mpr s₀
    rwa [C.proper0] at q
  have ηs : C.η s = π/3 := by
    have q := probe.reads (x := C.η s) (by rw [ν₁,one_mul]; exact l₀.le)
      (by rw [ν₁,one_mul]; exact l₁)
    rw [← (r.toMotion.probabilities us).2,L,probe_times.1] at q
    exact q.symm
  have τs : C.τ s = 2*π/3 := by
    have q := probe.clocks (x := C.τ s) (by rw [m₃]; positivity) (by rw [m₃]; linarith)
    rw [← (r.toMotion.probabilities us).1,M,probe_times.2.1] at q
    exact q.symm
  have ηt : C.η t = 2*π/3 := by
    have q := probe.reads (x := C.η t) (by rw [ν₁,one_mul]; exact b₀)
      (by rw [ν₁,one_mul]; exact b₁)
    rw [← (r.toMotion.probabilities u).2,N,probe_times.2.2] at q
    exact q.symm
  have st : s < t := (C.light_increases.lt_iff_lt us u).mp (by rw [ηs, ηt]; linarith)
  have U := probe_light_units e r u
  have hs : s ∈ Icc 0 t := ⟨s₀.le, st.le⟩
  have Xs : C.η s/π = 1/3 := by rw [ηs, div_eq_iff π₀.ne']; ring
  have Ts : C.τ s/π = 2/3 := by rw [τs, div_eq_iff π₀.ne']; ring
  have Xb : C.η t/π = 2/3 := by rw [ηt, div_eq_iff π₀.ne']; ring
  have Tb : C.τ t/π ≤ 8/3 := by rw [div_le_iff₀ π₀]; linarith
  have π₂ : 0 < π^2 := by positivity
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [abs_of_pos p] at small
    exact U.above hs Xs Ts Xb (mul_pos p π₂) small
  · rw [abs_of_neg p] at small
    exact U.below hs Xs Ts Xb Tb (mul_neg_of_neg_of_pos p π₂) (by linarith)

/-- The same readings give an interval for `Λ`: unless `Λ = 0`, the gap
`D = τ_t/π - 20/9` is nonzero and `Λπ²/D` lies strictly between `100/41` and
`25/9`. -/
theorem probe_ratio {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (small : |Λ| * π^2 ≤ 1/10) (Λ₀ : Λ ≠ 0) :
    C.τ t/π - 20/9 ≠ 0 ∧ 100/41 < Λ*π^2/(C.τ t/π - 20/9) ∧
      Λ*π^2/(C.τ t/π - 20/9) < 25/9 := by
  obtain ⟨pos, neg⟩ := probe_interval e r us l₀ l₁ m₁ u b₀ b₁ n₁ L M N small
  have π₂ : 0 < π^2 := by positivity
  rcases Λ₀.lt_or_gt with p | p
  · obtain ⟨h₁, h₂⟩ := neg p
    have q := mul_neg_of_neg_of_pos p π₂
    have D₀ : C.τ t/π - 20/9 < 0 := by linarith
    refine ⟨D₀.ne, ?_, ?_⟩
    · rw [lt_div_iff_of_neg D₀]
      linarith
    · rw [div_lt_iff_of_neg D₀]
      linarith
  · obtain ⟨h₁, h₂⟩ := pos p
    have q := mul_pos p π₂
    have D₀ : 0 < C.τ t/π - 20/9 := by linarith
    refine ⟨D₀.ne', ?_, ?_⟩
    · rw [lt_div_iff₀ D₀]
      linarith
    · rw [div_lt_iff₀ D₀]
      linarith

end
end Theory.EventGeometry.Feedback
