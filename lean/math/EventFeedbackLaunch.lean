import math.EventFeedbackReadout

/-!
# The response constants read at the launch

The classification of natural local responses in four dimensions leaves
two constants: a vacuum term `Λ` and a coupling `κ`. Under any such
response, every coupled history fixes both through its launch values.
These are the expansion rate `H` and its proper time derivative `K`:
`κ = -6K/(3A+4B)` and `Λ = 3H^2 - κ(A+B)`. The response attracts exactly
when the expansion rate is falling at the launch.

The combination `H^2 (3A+4B) + 2K(A+B)` equals `Λ(3A+4B)/3`. The
calibrated Einstein law holds exactly when it vanishes. Against light
time, proper time has slope `1`, then `H` and `2H^2+K` at the launch, and
the two clocks read both times. The calibration hypothesis of the readout
module thus becomes a test on the readings. When the test passes, every
forecast there follows for any natural response.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

variable {T : Natural} {Λ κ : ℝ}

/-- Any natural response with constants `Λ` and `κ`, on the isotropic jet
with diagonal stress. -/
theorem Represents.law (e : T.Represents Λ κ) (H K ρ p : ℝ) :
    T.components (jet H K) = diagonal ρ p ↔ 3*H^2 = κ*ρ + Λ ∧ 2*K + 3*H^2 = Λ - κ*p := by
  rw [e _ _]
  simp only [response]
  constructor
  · intro h
    have a := h 0 0
    have b := h 1 1
    simp [diagonal,eta,Lovelock.sign] at a b
    constructor <;> linarith
  rintro ⟨a,b⟩ i j
  by_cases c : i = j
  · subst j
    by_cases z : i = 0
    · simp [diagonal,eta,Lovelock.sign,z]
      linarith
    · simp [diagonal,eta,Lovelock.sign,z]
      linarith
  simp [diagonal,eta,c]

namespace History

/-- In any time label the rates of proper time, of the scale and of `a^2 H`
are `a`, `a^2 H` and `a^3 (2H^2+K)` times the rate of light time. These are
the first three slopes of proper time against light time. -/
theorem slopes (C : History) {t : ℝ} (u : t ∈ C.D) :
    HasDerivAt C.τ (C.a t*(C.N t/C.a t)) t ∧
    HasDerivAt C.a (C.a t^2*C.H t*(C.N t/C.a t)) t ∧
    HasDerivAt (fun i => C.a i^2*C.H i) (C.a t^3*(2*C.H t^2+C.K t)*(C.N t/C.a t)) t := by
  have p := C.space t u
  have q := mul_div_cancel₀ (C.N t) p.ne'
  have e : (fun i => C.a i^2*C.H i) = fun i => C.a i*C.a i*C.H i := by
    funext i
    ring
  refine ⟨(C.proper t u).congr_deriv q.symm,
    (C.da t u).congr_deriv (by linear_combination (-(C.a t*C.H t))*q),?_⟩
  rw [e]
  exact (((C.da t u).mul (C.da t u)).mul (C.dH t u)).congr_deriv
    (by simp only [Pi.mul_apply]; linear_combination (-(C.a t^2*(2*C.H t^2+C.K t)))*q)

/-- At the launch light time advances at the lapse. Relative to that rate,
proper time, the scale and `a^2 H` advance at `1`, `H 0` and `2 H 0^2 + K 0`. -/
theorem launch_slopes (C : History) :
    HasDerivAt C.η (C.N 0) 0 ∧ HasDerivAt C.τ (C.N 0) 0 ∧ HasDerivAt C.a (C.H 0*C.N 0) 0 ∧
    HasDerivAt (fun i => C.a i^2*C.H i) ((2*C.H 0^2+C.K 0)*C.N 0) 0 := by
  have s := C.slopes C.launch
  have l := C.light 0 C.launch
  rw [C.size0] at s l
  exact ⟨l.congr_deriv (div_one _),s.1.congr_deriv (by ring),s.2.1.congr_deriv (by ring),
    s.2.2.congr_deriv (by ring)⟩

end History

namespace Pair
variable {P : Pair} {C : History} {f g : ℝ → Spin}

/-- The stress of the clocks at the launch. -/
theorem Coupled.stress_launch (r : P.Coupled T C f g) :
    P.stress (f 0) (g 0) (C.a 0) = diagonal (P.source.A+P.source.B) (P.source.B/3) := by
  rw [stress,(r.toMotion.components C.launch).1,(r.toMotion.components C.launch).2,C.size0,
    P.at_launch.1,P.at_launch.2]
  rfl

/-- Under any natural response with constants `Λ` and `κ`, the launch values
satisfy both source equations. -/
theorem Coupled.launch_law (r : P.Coupled T C f g) (e : T.Represents Λ κ) :
    3*C.H 0^2 = κ*(P.source.A+P.source.B) + Λ ∧
    2*C.K 0 + 3*C.H 0^2 = Λ - κ*(P.source.B/3) := by
  have s := r.law 0 C.launch
  rw [r.stress_launch] at s
  exact (Represents.law e _ _ _ _).mp s

/-- A response without an Einstein part admits no coupled history. -/
theorem Coupled.slope_ne (r : P.Coupled T C f g) : T.slope ≠ 0 := by
  intro z
  have d := P.source.dust
  have w := P.source.radiation
  have s := r.law 0 C.launch
  rw [r.stress_launch] at s
  have a := congrFun (congrFun s 0) 0
  have b := congrFun (congrFun s 1) 1
  rw [T.calibrated,z,zero_mul,add_zero] at a b
  simp [diagonal,eta,Lovelock.sign] at a b
  linarith

/-- Under any natural response, the launch values of a coupled history fix the
coupling and the vacuum term. -/
theorem Coupled.constants (r : P.Coupled T C f g) (e : T.Represents Λ κ) :
    κ = -6*C.K 0/(3*P.source.A+4*P.source.B) ∧ Λ = 3*C.H 0^2 - κ*(P.source.A+P.source.B) := by
  obtain ⟨a,b⟩ := r.launch_law e
  have d := P.source.dust
  have w := P.source.radiation
  constructor
  · rw [eq_div_iff (by positivity)]
    linarith
  · linarith

/-- The launch defect `H^2 (3A+4B) + 2K(A+B)` is the vacuum term times `(3A+4B)/3`. -/
theorem Coupled.defect (r : P.Coupled T C f g) (e : T.Represents Λ κ) :
    C.H 0^2*(3*P.source.A+4*P.source.B) + 2*C.K 0*(P.source.A+P.source.B) =
      Λ*(3*P.source.A+4*P.source.B)/3 := by
  obtain ⟨a,b⟩ := r.launch_law e
  linear_combination (P.source.B/3)*a + (P.source.A+P.source.B)*b

/-- The response attracts exactly when the expansion rate is falling at the launch. -/
theorem Coupled.attracts_iff (r : P.Coupled T C f g) (e : T.Represents Λ κ) :
    0 < κ ↔ C.K 0 < 0 := by
  obtain ⟨a,b⟩ := r.launch_law e
  have d := P.source.dust
  have w := P.source.radiation
  have q : κ*(3*P.source.A+4*P.source.B) = -6*C.K 0 := by linarith
  constructor
  · intro k
    have : 0 < κ*(3*P.source.A+4*P.source.B) := by positivity
    linarith
  · intro k
    exact pos_of_mul_pos_left (by linarith : 0 < κ*(3*P.source.A+4*P.source.B)) (by positivity)

/-- Under any natural response, a coupled history obeys the calibrated
Einstein law exactly when its launch defect vanishes. The coupling is then
`3 H^2/(A+B)`. -/
theorem Coupled.calibrated_iff (r : P.Coupled T C f g) :
    (∃ κ, 0 < κ ∧ Calibrated T κ) ↔
      C.H 0^2*(3*P.source.A+4*P.source.B) + 2*C.K 0*(P.source.A+P.source.B) = 0 := by
  have d := P.source.dust
  have w := P.source.radiation
  have hs := r.slope_ne
  constructor
  · rintro ⟨κ,-,v⟩
    have e : T.Represents 0 κ := (T.represents_iff 0 κ).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩
    rw [r.defect e]
    ring
  intro h
  have e := T.standard_form hs
  have q := r.defect e
  rw [h] at q
  have Λ₀ : T.offset/T.slope = 0 := by
    have m : T.offset/T.slope*(3*P.source.A+4*P.source.B) = 0 := by linarith
    exact (mul_eq_zero.mp m).resolve_right (by positivity)
  have a := (r.launch_law e).1
  rw [Λ₀,add_zero] at a
  have x := C.expanding 0 C.launch
  refine ⟨T.slope⁻¹,pos_of_mul_pos_left (b:=P.source.A+P.source.B) (by rw [← a]; positivity)
    (by positivity),?_,inv_mul_cancel₀ hs⟩
  rcases div_eq_zero_iff.mp Λ₀ with o | o
  · exact o
  · exact absurd o hs

end Pair

/-! ## The example -/

/-- Under any natural response, the probe forecast `601/625` follows once the
launch values pass the calibration test `82 H^2 + 50 K = 0`. The coupling is
not supplied. -/
theorem probe_launch {T : Natural} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (r : probe.Coupled T C f g) (h : 82*C.H 0^2 + 50*C.K 0 = 0)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    probe.matter.transition (f t) = 601/625 := by
  obtain ⟨κ,k,v⟩ := r.calibrated_iff.mpr (by rw [probe_source.1,probe_source.2]; linarith)
  exact (probe_predicts k v r us l₀ l₁ m₁ u b₀ b₁ L M N).1

end
end Theory.EventGeometry.Feedback
