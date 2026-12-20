import math.NullPacketGeometry

/-!
# Testing Einstein's equation with the launch of a Gaussian packet

For each null ray use the two axial Fourier powers of the position density.
Their logarithms give the trace of the width matrix. Its initial acceleration,
after subtracting the free spreading term, tests the null Ricci contraction.
The result is local at every point and independent of the extension used to
implement the quantum evolution.
-/

namespace Theory.EinsteinGeometry.NullPacket
noncomputable section
open Matrix Curvature RayTransport Horizon JacobiEvolution
open scoped Matrix.Norms.Operator Real

/-- The sum of the two normalized log readings, for launch at parameter zero. -/
def total (F : Tidal 2) (t : ℝ) : ℝ :=
  ∑ i : Fin 2, -Real.log (F.reading 0 t (Pi.single i 1)) / π

/-- Correct for the two free transverse degrees of freedom. -/
def response (F : Tidal 2) : ℝ := 2 - deriv (deriv (total F)) 0 / 2

theorem total_eq (F : Tidal 2) : total F = fun t => (F.width 0 t).trace := by
  funext t
  simp [total,Tidal.log_reading,trace]

theorem response_eq (F : Tidal 2) : response F = (F.K 0).trace := by
  have h : deriv (total F) = fun t => (deriv (F.width 0) t).trace := by
    rw [total_eq]
    funext t
    exact (Raychaudhuri.hasDerivAt_trace (F.width_rate 0 t).differentiableAt.hasDerivAt).deriv
  rw [response,h,(Raychaudhuri.hasDerivAt_trace (F.width_acceleration 0 0)).deriv,
    (F.start 0).1,(F.start 0).2.2,mul_one,one_mul,trace_sub,trace_add,trace_add,
    trace_one,Fintype.card_fin]
  push_cast
  ring

variable {g q : Field} (hg : gᵀ = g) (hi : g * q = 1)

include hg hi in
theorem response_ricci {x k : Pt} {F : Tidal 2} (h : Launch g q x k F) :
    response F = quad (ric (Rays.LC g q) x) k :=
  (response_eq F).trans (trace_at_launch hg hi h)

/-- There is a launch for each test by `launch`. The definition quantifies
over all allowed screen frames and continuous extensions. -/
def Tests (g q : Field) (E : Pt → Null.Form 3) (κ : ℝ) (T : Field) : Prop :=
  ∀ x i F, Launch g q x (Null.directions (E x) i) F →
    response F = κ * quad (atPoint T x) (Null.directions (E x) i)

variable {E : Pt → Null.Form 3} (fr : ∀ x, Null.Frame ((point x).mapMatrix g) (E x))

include fr in
theorem tests_iff (κ : ℝ) (T : Field) :
    Tests g q E κ T ↔ (smooth g q hg hi).NullTests point E κ T := by
  constructor
  · intro test x
    funext i
    obtain ⟨F,h⟩ := launch hg hi (fr x) i
    exact (response_ricci hg hi h).symm.trans (test x i F h)
  · intro h x i F hF
    exact (response_ricci hg hi hF).trans (congrFun (h x) i)

include fr in
/-- In a smooth four-dimensional chart with symmetric source and nonzero
coupling, the packet tests on nine directions per event plus conservation
are equivalent to Einstein's equation for a unique constant Λ. -/
theorem einstein_iff {κ : ℝ} (hk : κ ≠ 0) {T : Field} (hs : T.IsSymm) :
    let P := smooth g q hg hi
    Tests g q E κ T ∧ P.div T = 0 ↔ ∃! Λ : ℝ, P.Equation Λ κ T := by
  rw [tests_iff hg hi fr]
  exact einstein_from_null hg hi fr hk hs

include fr in
/-- One arbitrary allowed launch for each of the nine directions suffices.
The choice may vary independently with the event and direction. -/
theorem selected_iff {κ : ℝ} (hk : κ ≠ 0) {T : Field} (hs : T.IsSymm)
    (F : Pt → Null.Label 3 → Tidal 2)
    (a : ∀ x i, Launch g q x (Null.directions (E x) i) (F x i)) :
    let P := smooth g q hg hi
    (∀ x i, response (F x i) = κ * quad (atPoint T x) (Null.directions (E x) i)) ∧
      P.div T = 0 ↔ ∃! Λ : ℝ, P.Equation Λ κ T := by
  refine Iff.trans ?_ (einstein_iff hg hi fr hk hs)
  apply and_congr_left'
  constructor
  · intro h x i G b
    rw [response_ricci hg hi b, ← response_ricci hg hi (a x i)]
    exact h x i
  · exact fun h x i => h x i _ (a x i)

end
end Theory.EinsteinGeometry.NullPacket
