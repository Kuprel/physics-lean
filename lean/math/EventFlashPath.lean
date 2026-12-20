import math.EventFlashReceiver

/-!
# Geodesics from one event to one worldline

The time and azimuth vanish at the common emission event. The
angular coordinate is unwrapped, so targets differing by 2π describe
the same point on the receiver's circle. Either orientation is allowed.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set intervalIntegral Orbital

def Flight (G : Exterior) (s o L τ α : ℝ) :=
  ∃ (I : Set ℝ) (T R φ v : ℝ → ℝ) (a b : ℝ), IsOpen I ∧ Convex ℝ I ∧
    (∀ t ∈ I, NullAt G 1 L T R φ v t ∧ 0 < v t) ∧
    a ∈ I ∧ b ∈ I ∧ a < b ∧ T a = 0 ∧ R a = s ∧ φ a = 0 ∧
    T b = τ ∧ R b = o ∧ φ b = α

variable {G : Exterior} {L u a b σ : ℝ}

theorem NullAt.shift {T R φ v : ℝ → ℝ} {t : ℝ} (h : NullAt G 1 L T R φ v t) (x y : ℝ) :
    NullAt G 1 L (fun r => T r-x) R (fun r => φ r-y) v t := by
  refine ⟨h.outside,?_,h.geodesic,h.null⟩
  have e : path (fun r => T r-x) R (fun r => φ r-y) =
      fun r => path T R φ r - ![x,0,0,y] := by
    funext r i
    fin_cases i <;> simp [path]
  rw [e]
  exact h.velocity.sub_const _

theorem Flash.flight (F : Flash G) (k : Clear G 1 u (√G.h)) :
    Flight G F.s F.o u (travel G F.s F.o u) (angle G F.s F.o u) := by
  let s := speed G 1 u
  let R := radius (√G.h) s
  let T := integrate (√G.h) s (fun r => 1 / G.F (r^2))
  let φ := integrate (√G.h) s (fun r => u / r^2)
  let t := elapsed (√G.h) s
  have e := F.inner.trans F.span
  have w : R (t F.o) = F.o := k.good.inverse e
  have z : R (t F.s) = F.s := k.good.inverse F.inner
  refine ⟨_,fun r => T r-T (t F.s),R,fun r => φ r-φ (t F.s),s ∘ R,t F.s,t F.o,
    k.good.isOpen,k.good.convex,fun r p => ⟨(k.solution p).1.shift _ _,(k.solution p).2⟩,
    ⟨_,F.inner,rfl⟩,⟨_,e,rfl⟩,k.good.mono F.inner e F.span,sub_self _,z,sub_self _,?_,w,?_⟩
  · change primitive (√G.h) (delayRate G u) (R (t F.o)) -
      primitive (√G.h) (delayRate G u) (R (t F.s)) = _
    rw [w,z]
    exact primitive_delta k.delay F.inner e
  · change primitive (√G.h) (turnRate G u) (R (t F.o)) -
      primitive (√G.h) (turnRate G u) (R (t F.s)) = _
    rw [w,z]
    exact primitive_delta k.turn F.inner e

theorem Flash.oriented (F : Flash G) (h : Valid G u) (k : σ^2 = 1) :
    Flight G F.s F.o (σ*u) (travel G F.s F.o u) (σ*angle G F.s F.o u) := by
  have g : speed G 1 (σ*u) = speed G 1 u := by
    funext r
    simp only [speed,potential,mul_pow,k,one_mul]
  have l : Clear G 1 (σ*u) (√G.h) := by
    refine ⟨le_rfl,fun r p => ?_⟩
    simpa only [potential,mul_pow,k,one_mul] using! h.clear.gap _ p
  have y : angle G F.s F.o (σ*u) = σ*angle G F.s F.o u := by
    unfold angle
    rw [← integral_const_mul]
    apply integral_congr
    intro r _
    simp only [turnRate,g,mul_div_assoc]
  have e := F.flight l
  rw [y] at e
  simpa only [travel,delayRate,g] using e

theorem Flash.hit (F : Flash G) (R : Receiver G) (z : R.toTravel = F.trace)
    (h : 0 ≤ a) (k : σ^2 = 1) :
    Flight G F.s F.o (σ*R.impact a) (R.arrival a)
      (σ*a + σ*R.Ω*(R.arrival a-R.arrival 0)) := by
  have x : R.bend = angle G F.s F.o := congrArg Travel.bend z
  have y : R.duration = travel G F.s F.o := congrArg Travel.duration z
  have e : σ*angle G F.s F.o (R.impact a) = σ*a + σ*R.Ω*(R.arrival a-R.arrival 0) := by
    have d := R.solves h
    rw [Receiver.phase,x,y] at d
    simp only [Receiver.arrival,Receiver.impact_zero,y]
    linear_combination σ*d
  rw [← e,Receiver.arrival,y]
  exact F.oriented (R.valid h) k

end
end Theory.EventGeometry.Spherical.Optics
