import math.EventFeedbackReadout

/-!
# The matter fraction read from two events

Along the light clock, proper time is a cubic in the light time. Its
quadratic and cubic coefficients carry the expansion rate and the
deceleration, and both enter linearly. Two events give two linear
equations, so the four returns there determine both coefficients. Their
ratio is the fraction of the source that dilutes like matter.

In every coupled history this fraction equals the clocks' own share
`m p/(m p + ν q)` of the energy, whatever the coupling. A different
share would change the fourth return, so the readings test whether the
clocks themselves drive the expansion.

A return probability fixes a phase only up to its half cycle. When the
half cycle is known, as when a clock is followed through its turning
points, the inverse extends to every phase.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

/-- The phase on half cycle `n` at which population `p` returns with probability `L`. -/
def unfringeOn (n : ℕ) (p L : ℝ) :=
  if Even n then n*π + unfringe p L else (n+1)*π - unfringe p L

theorem unfringeOn_zero (p L : ℝ) : unfringeOn 0 p L = unfringe p L := by
  simp [unfringeOn]

theorem unfringeOn_fringe {p z : ℝ} {n : ℕ} (h : p ∈ Ioo (0:ℝ) 1) (z₀ : n*π ≤ z)
    (z₁ : z ≤ (n+1)*π) : unfringeOn n p (fringe p z) = z := by
  obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' n
  · have e : fringe p z = fringe p (z-j*(2*π)) := by
      rw [fringe,fringe,cos_sub_nat_mul_two_pi]
    push_cast at z₀ z₁
    rw [unfringeOn,if_pos (even_two_mul j),e,unfringe_fringe h (by linarith) (by linarith)]
    push_cast
    ring
  · have e : fringe p z = fringe p ((j+1:ℕ)*(2*π)-z) := by
      rw [fringe,fringe,cos_nat_mul_two_pi_sub]
    push_cast at z₀ z₁ e
    rw [unfringeOn,if_neg (Nat.not_even_two_mul_add_one j),e,
      unfringe_fringe h (by linarith) (by linarith)]
    push_cast
    ring

namespace Pair
variable (P : Pair)

/-- The light time read from a light return on half cycle `n`. -/
def lightTimeOn (n : ℕ) (L : ℝ) := unfringeOn n P.light.chance L/P.ν

/-- The proper time read from a matter return on half cycle `n`. -/
def matterTimeOn (n : ℕ) (M : ℝ) := unfringeOn n P.matter.chance M/P.m

theorem lightTimeOn_zero (L : ℝ) : P.lightTimeOn 0 L = P.lightTime L := by
  rw [lightTimeOn,unfringeOn_zero]
  rfl

theorem matterTimeOn_zero (M : ℝ) : P.matterTimeOn 0 M = P.matterTime M := by
  rw [matterTimeOn,unfringeOn_zero]
  rfl

theorem readsOn {n : ℕ} {x : ℝ} (b : P.ν*x ∈ Icc (n*π) ((n+1)*π)) :
    P.lightTimeOn n (fringe P.light.chance (P.ν*x)) = x := by
  rw [lightTimeOn,unfringeOn_fringe P.visible b.1 b.2,mul_div_cancel_left₀ _ P.mode.ne']

theorem clocksOn {n : ℕ} {x : ℝ} (b : P.m*x ∈ Icc (n*π) ((n+1)*π)) :
    P.matterTimeOn n (fringe P.matter.chance (P.m*x)) = x := by
  rw [matterTimeOn,unfringeOn_fringe P.mixing b.1 b.2,mul_div_cancel_left₀ _ P.mass.ne']

/-- Light time and proper time read from a light return on half cycle `i` and
a matter return on half cycle `j`. -/
def event (i j : ℕ) (L M : ℝ) : ℝ × ℝ := (P.lightTimeOn i L,P.matterTimeOn j M)

end Pair

/-! ## The linear readout -/

/-- The expansion rate from light times and proper times at two events. -/
def growth (a b : ℝ × ℝ) :=
  2*((a.2-a.1)*b.1^3-(b.2-b.1)*a.1^3)/(a.1^2*b.1^2*(b.1-a.1))

/-- The cubic coefficient from the same data. In a coupled history it is `κ A/3`. -/
def braking (a b : ℝ × ℝ) :=
  12*(a.1^2*(b.2-b.1)-b.1^2*(a.2-a.1))/(a.1^2*b.1^2*(b.1-a.1))

/-- The fraction of the source that dilutes like matter. -/
def fraction (a b : ℝ × ℝ) := braking a b/growth a b^2

/-- Two events with distinct nonzero light times recover both coefficients of
any such cubic. -/
theorem readout_cubic {u w x y : ℝ} (x₀ : x ≠ 0) (y₀ : y ≠ 0) (d : x ≠ y) :
    growth (x,x+u*x^2/2+w*x^3/12) (y,y+u*y^2/2+w*y^3/12) = u ∧
    braking (x,x+u*x^2/2+w*x^3/12) (y,y+u*y^2/2+w*y^3/12) = w := by
  have c : x^2*y^2*(y-x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 x₀) (pow_ne_zero 2 y₀)) (sub_ne_zero.mpr (Ne.symm d))
  simp only [growth,braking]
  constructor
  · rw [div_eq_iff c]
    ring
  · rw [div_eq_iff c]
    ring

theorem World.proper_cubic (W : World) (x : ℝ) :
    W.proper x = x + W.h*x^2/2 + (W.κ*W.F.A/3)*x^3/12 := by
  rw [World.proper]
  ring

theorem World.matter_fraction (W : World) : (W.κ*W.F.A/3)/W.h^2 = W.F.A/(W.F.A+W.F.B) := by
  have a := W.F.dust
  have b := W.F.radiation
  have k := W.gravity
  rw [W.h_sq,div_eq_div_iff (by positivity) (by positivity)]
  ring

namespace Pair
variable {P : Pair} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin} {κ s t : ℝ}

/-- Returns on known half cycles give the light time and proper time of an event. -/
theorem Motion.event (r : P.Motion C f g) (u : t ∈ C.D) {i j : ℕ}
    (l : P.ν*C.η t ∈ Icc (i*π) ((i+1)*π)) (m : P.m*C.τ t ∈ Icc (j*π) ((j+1)*π)) :
    P.event i j (P.light.transition (g t)) (P.matter.transition (f t)) = (C.η t,C.τ t) := by
  rw [Pair.event,(r.probabilities u).1,(r.probabilities u).2,P.readsOn l,P.clocksOn m]

/-- In every coupled history the light times and proper times at two events
give the expansion rate, the cubic coefficient `κ A/3` and the matter
fraction `A/(A+B)`, whatever the coupling. -/
theorem Coupled.composition (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (us : s ∈ C.D) (ut : t ∈ C.D) (x₀ : C.η s ≠ 0) (x₁ : C.η t ≠ 0) (d : C.η s ≠ C.η t) :
    growth (C.η s,C.τ s) (C.η t,C.τ t) = (P.world k).h ∧
    braking (C.η s,C.τ s) (C.η t,C.τ t) = κ*P.source.A/3 ∧
    fraction (C.η s,C.τ s) (C.η t,C.τ t) = P.source.A/(P.source.A+P.source.B) := by
  have F := r.field k v
  rw [F.1.elapsed us,F.1.elapsed ut,(P.world k).proper_cubic,(P.world k).proper_cubic]
  have c := readout_cubic (u:=(P.world k).h) (w:=(P.world k).κ*(P.world k).F.A/3) x₀ x₁ d
  refine ⟨c.1,c.2,?_⟩
  rw [fraction,c.1,c.2]
  exact (P.world k).matter_fraction

/-- Four returns on known half cycles at two events determine the matter
fraction. In every coupled history it is the clocks' share `m p/(m p + ν q)`
of the energy, for every coupling. The same returns give the coupling as
three times the cubic coefficient divided by `m p`. -/
theorem Coupled.reads_fraction (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    {i j l n : ℕ} (us : s ∈ C.D) (ut : t ∈ C.D) (x₀ : 0 < C.η s) (d : C.η s < C.η t)
    (ls : P.ν*C.η s ∈ Icc (i*π) ((i+1)*π)) (ms : P.m*C.τ s ∈ Icc (j*π) ((j+1)*π))
    (lt : P.ν*C.η t ∈ Icc (l*π) ((l+1)*π)) (mt : P.m*C.τ t ∈ Icc (n*π) ((n+1)*π)) :
    fraction (P.event i j (P.light.transition (g s)) (P.matter.transition (f s)))
      (P.event l n (P.light.transition (g t)) (P.matter.transition (f t))) =
      P.m*P.matter.chance/(P.m*P.matter.chance+P.ν*P.light.chance) ∧
    κ = 3*braking (P.event i j (P.light.transition (g s)) (P.matter.transition (f s)))
      (P.event l n (P.light.transition (g t)) (P.matter.transition (f t)))/
        (P.m*P.matter.chance) := by
  have e := r.composition k v us ut x₀.ne' (x₀.trans d).ne' d.ne
  have a : 0 < P.m*P.matter.chance := mul_pos P.mass P.mixing.1
  rw [r.toMotion.event us ls ms,r.toMotion.event ut lt mt,e.2.2,e.2.1]
  refine ⟨rfl,?_⟩
  change κ = 3*(κ*(P.m*P.matter.chance)/3)/(P.m*P.matter.chance)
  rw [mul_div_cancel₀ _ three_ne_zero,mul_div_cancel_right₀ _ a.ne']

end Pair

/-! ## The example -/

theorem probe_share : probe.source.A/(probe.source.A+probe.source.B) = 18/25 := by
  rw [probe_source.1,probe_source.2]
  norm_num

/-- The four returns of the example, the last on the second half cycle of the
matter clock, give expansion rate `5/π`, cubic coefficient `18/π^2` and matter
fraction `18/25`. -/
theorem probe_fraction :
    growth (probe.event 0 0 (499/625) (577/625)) (probe.event 0 1 (247/625) (601/625)) = 5/π ∧
    braking (probe.event 0 0 (499/625) (577/625)) (probe.event 0 1 (247/625) (601/625)) =
      18/π^2 ∧
    fraction (probe.event 0 0 (499/625) (577/625)) (probe.event 0 1 (247/625) (601/625)) =
      18/25 := by
  have := pi_pos
  have m₃ : probe.m = 3/4 := rfl
  have late : probe.matterTimeOn 1 (601/625) = 20*π/9 := by
    rw [← probe_returns.2.2.2]
    refine probe.clocksOn (Set.mem_Icc.mpr ⟨?_,?_⟩)
    · rw [m₃]
      push_cast
      linarith
    · rw [m₃]
      push_cast
      linarith
  have e₁ : probe.event 0 0 (499/625) (577/625) = (π/3,2*π/3) := by
    rw [Pair.event,probe.lightTimeOn_zero,probe.matterTimeOn_zero,probe_times.1,probe_times.2.1]
  have e₂ : probe.event 0 1 (247/625) (601/625) = (2*π/3,20*π/9) := by
    rw [Pair.event,probe.lightTimeOn_zero,late,probe_times.2.2]
  have c := readout_cubic (u:=5/π) (w:=18/π^2) (x:=π/3) (y:=2*π/3) (by positivity)
    (by positivity) (ne_of_lt (by linarith))
  have q₁ : π/3+5/π*(π/3)^2/2+18/π^2*(π/3)^3/12 = 2*π/3 := by
    field_simp
    ring
  have q₂ : 2*π/3+5/π*(2*π/3)^2/2+18/π^2*(2*π/3)^3/12 = 20*π/9 := by
    field_simp
    ring
  rw [q₁,q₂] at c
  rw [e₁,e₂,fraction,c.1,c.2]
  refine ⟨rfl,rfl,?_⟩
  rw [div_eq_iff (by positivity),div_pow]
  ring

/-- In every admissible history, for every coupling, the returns `499/625` and
`577/625` at one event and `247/625` and `601/625` at another, the last on the
second half cycle of the matter clock, force matter fraction `18/25`, the
clocks' own share, and coupling `75/π^2`. -/
theorem probe_composition {κ : ℝ} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin}
    {s t : ℝ} (k : 0 < κ) (v : Calibrated T κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (ut : t ∈ C.D) (x₀ : 0 < C.η s) (d : C.η s < C.η t)
    (ms : C.τ s ≤ 4*π/3) (lt : C.η t ≤ π) (mt₀ : 4*π/3 ≤ C.τ t)
    (mt₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.matter.transition (f t) = 601/625) :
    fraction (C.η s,C.τ s) (C.η t,C.τ t) = 18/25 ∧ κ = 75/π^2 := by
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have F := r.field k v
  have y : C.η s < C.τ s := by
    rw [F.1.elapsed us]
    exact (probe.world k).longer x₀
  have e₁ := r.toMotion.event (i:=0) (j:=0) us
    (by rw [ν₁,Set.mem_Icc]; push_cast; constructor <;> linarith)
    (by rw [m₃,Set.mem_Icc]; push_cast; constructor <;> linarith)
  have e₂ := r.toMotion.event (i:=0) (j:=1) ut
    (by rw [ν₁,Set.mem_Icc]; push_cast; constructor <;> linarith)
    (by rw [m₃,Set.mem_Icc]; push_cast; constructor <;> linarith)
  rw [L,M] at e₁
  rw [N,O] at e₂
  have c := r.composition k v us ut x₀.ne' (x₀.trans d).ne' d.ne
  rw [← e₁,← e₂] at c
  refine ⟨?_,?_⟩
  · rw [← e₁,← e₂]
    exact probe_fraction.2.2
  have b := c.2.1
  rw [probe_fraction.2.1,probe_source.1] at b
  rw [eq_div_iff (by positivity)]
  field_simp at b
  linarith

end
end Theory.EventGeometry.Feedback
