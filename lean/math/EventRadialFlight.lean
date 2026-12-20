import math.EventRadialPath
import math.EventRadialTravel

/-!
# Geodesics from one event to one worldline

The time and azimuth vanish at the common emission event. The
angular coordinate is unwrapped, so targets differing by 2π describe
the same point on the receiver's circle. Either orientation is allowed.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set intervalIntegral Orbital Optics

variable {G : Exterior} (U : Factor G)

def Flight (s o L τ α : ℝ) :=
  ∃ (I : Set ℝ) (T R φ v : ℝ → ℝ) (a b : ℝ), IsOpen I ∧ Convex ℝ I ∧
    (∀ t ∈ I, U.NullAt 1 L T R φ v t ∧ 0 < v t) ∧
    a ∈ I ∧ b ∈ I ∧ a < b ∧ T a = 0 ∧ R a = s ∧ φ a = 0 ∧
    T b = τ ∧ R b = o ∧ φ b = α

variable {L u a b σ : ℝ}

theorem shift {T R φ v : ℝ → ℝ} {t : ℝ} (h : U.NullAt 1 L T R φ v t) (x y : ℝ) :
    U.NullAt 1 L (fun r => T r-x) R (fun r => φ r-y) v t := by
  refine ⟨h.outside,?_,h.geodesic,h.null⟩
  have e : path (fun r => T r-x) R (fun r => φ r-y) =
      fun r => path T R φ r - ![x,0,0,y] := by
    funext r i
    fin_cases i <;> simp [path]
  rw [e]
  exact h.velocity.sub_const _

theorem flight (F : Flash G) (k : Clear G 1 u (√G.h)) :
    U.Flight F.s F.o u (U.duration F u) (U.bend F u) := by
  let s := U.velocity 1 u
  let R := Optics.radius (√G.h) s
  let T := integrate (√G.h) s (fun r => 1 / G.F (r^2))
  let φ := integrate (√G.h) s (fun r => u / r^2)
  let t := elapsed (√G.h) s
  have e := F.inner.trans F.span
  have w : R (t F.o) = F.o := (U.positive k).inverse e
  have z : R (t F.s) = F.s := (U.positive k).inverse F.inner
  refine ⟨_,fun r => T r-T (t F.s),R,fun r => φ r-φ (t F.s),s ∘ R,t F.s,t F.o,
    (U.positive k).isOpen,(U.positive k).convex,fun r p => ⟨U.shift (U.solution k p).1 _ _,(U.solution k p).2⟩,
    ⟨_,F.inner,rfl⟩,⟨_,e,rfl⟩,(U.positive k).mono F.inner e F.span,sub_self _,z,sub_self _,?_,w,?_⟩
  · have e₁ : (fun r => 1/G.F (r^2)/s r) = U.time u := by
      funext r
      simp only [s,velocity,time,weight,delayRate,div_eq_mul_inv,mul_inv_rev]
      ring
    simp only [T,integrate,e₁]
    change primitive (√G.h) (U.time u) (R (t F.o)) -
      primitive (√G.h) (U.time u) (R (t F.s)) = _
    rw [w,z]
    exact primitive_delta (U.time_cont k) F.inner e
  · have e₁ : (fun r => u/r^2/s r) = U.turn u := by
      funext r
      simp only [s,velocity,turn,weight,turnRate,div_eq_mul_inv,mul_inv_rev]
      ring
    simp only [φ,integrate,e₁]
    change primitive (√G.h) (U.turn u) (R (t F.o)) -
      primitive (√G.h) (U.turn u) (R (t F.s)) = _
    rw [w,z]
    exact primitive_delta (U.turn_cont k) F.inner e

theorem oriented (F : Flash G) (h : Valid G u) (k : σ^2 = 1) :
    U.Flight F.s F.o (σ*u) (U.duration F u) (σ*U.bend F u) := by
  have g : speed G 1 (σ*u) = speed G 1 u := by
    funext r
    simp only [speed,potential,mul_pow,k,one_mul]
  have l : Clear G 1 (σ*u) (√G.h) := by
    refine ⟨le_rfl,fun r p => ?_⟩
    simpa only [potential,mul_pow,k,one_mul] using! h.clear.gap _ p
  have y : U.bend F (σ*u) = σ*U.bend F u := by
    unfold bend
    rw [← integral_const_mul]
    apply integral_congr
    intro r _
    simp only [turn,turnRate,g]
    ring
  have e := U.flight F l
  rw [y] at e
  simpa only [duration,time,delayRate,g] using e

theorem hit (F : Flash G) (R : Receiver G) (z : R.toTravel = U.trace F)
    (h : 0 ≤ a) (k : σ^2 = 1) :
    U.Flight F.s F.o (σ*R.impact a) (R.arrival a)
      (σ*a + σ*R.Ω*(R.arrival a-R.arrival 0)) := by
  have x : R.bend = U.bend F := congrArg Travel.bend z
  have y : R.duration = U.duration F := congrArg Travel.duration z
  have e : σ*U.bend F (R.impact a) = σ*a + σ*R.Ω*(R.arrival a-R.arrival 0) := by
    have d := R.solves h
    rw [Receiver.phase,x,y] at d
    simp only [Receiver.arrival,Receiver.impact_zero,y]
    linear_combination σ*d
  rw [← e,Receiver.arrival,y]
  exact U.oriented F (R.valid h) k

end
end Theory.EventGeometry.Spherical.Radial.Factor
