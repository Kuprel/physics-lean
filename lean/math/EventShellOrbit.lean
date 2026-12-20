import math.EventShellMatter
import math.EventFlashCopy

/-!
# Observable exterior of the shell

All geometry from radius 11/4 out is exactly the same as for the
mass-one Schwarzschild profile. This includes the photon sphere
and every freely orbiting laboratory considered here.
-/
namespace Theory.EventGeometry.Spherical.Radial.Shell
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

variable {R : ℝ} (h : Layer.Allowed R)

theorem outside {x : ℝ} (m : 11/4 ≤ √x) :
    (profile R h).F x = vacuum.F x ∧ (profile R h).A x = vacuum.A x ∧
    (profile R h).J x = vacuum.J x := by
  obtain ⟨p,q,v⟩ := outer_values R m
  have y : 0 < √x := by linarith only [m]
  have t := sqrt_pos.mp y
  simp only [profile,vacuum,a,j,p,q,v]
  rw [show (√x)^4 = x^2 by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt t.le],sq_sqrt t.le]
  refine ⟨trivial,?_,?_⟩ <;> field_simp
  all_goals ring

theorem shared : Shared vacuum (profile R h) := by
  refine ⟨rfl,fun x b => outside h ?_⟩
  exact (le_sqrt (by norm_num) (le_trans (by norm_num : (0:ℝ) ≤ 9) b)).mpr
    (by change 9 ≤ x at b; linarith only [b])

theorem unit {r : ℝ} (b : 11/4 ≤ r) :
    (factor R h).D r = 1 ∧ (factor R h).weight r = 1 := by
  obtain ⟨_,u,_⟩ := outer_values R b
  simp [factor,u,Factor.weight,Factor.root]

variable (F : Flash vacuum)

def copy (w : 11/4 ≤ F.s) : Flash (profile R h) :=
  ⟨F.s,F.o,by rw [outer]; linarith only [h.upper,w],F.below,F.outer⟩

variable (w : 11/4 ≤ F.s)

theorem scaled : (factor R h).small (copy h F w) := by
  have z : (copy h F w).orbit = F.orbit := (shared h).site F.above (copy h F w).above
  rw [Factor.small,z,show (copy h F w).o = F.o from rfl,(unit h (w.trans F.span.le)).1,one_mul]
  exact F.orbit.hsmall

theorem same_site : (factor R h).site (copy h F w) (scaled h F w) = F.orbit := by
  have z : (copy h F w).orbit = F.orbit := (shared h).site F.above (copy h F w).above
  have d : (factor R h).D (copy h F w).o = 1 := (unit h (w.trans F.span.le)).1
  have eq (S : Site) (v : ℝ) (a : 0 < v) (b : v*S.q < 1) (c : v = 1) :
      scale S v a b = S := by subst v; cases S; simp [scale]
  exact (eq _ _ _ _ d).trans z

theorem all_times (Q : Mat) (t : ℝ) :
    Full.sample (((factor R h).site (copy h F w) (scaled h F w)).experiment Q) t =
      Full.sample (F.orbit.experiment Q) t := by rw [same_site]

theorem all_directions (x : ℝ) (a : vacuum.p < x) (O : Observer) :
    (factor R h).receives x O = vacuum.Pass x O := by
  rw [← (factor R h).threshold a O]
  exact (shared h).sky a O

theorem integrals :
    (factor R h).bend (copy h F w) = angle vacuum F.s F.o ∧
    (factor R h).duration (copy h F w) = travel vacuum F.s F.o := by
  have x (r : ℝ) (p : r ∈ uIcc F.s F.o) :
      (factor R h).weight r = 1 ∧ (profile R h).F (r^2) = vacuum.F (r^2) := by
    rw [uIcc_of_le F.span.le] at p
    have q := w.trans p.1
    exact ⟨(unit h q).2,(outside h (by rw [sqrt_sq (by linarith only [q])]; exact q)).1⟩
  constructor <;> funext v <;> apply intervalIntegral.integral_congr <;> intro r k
  · have m := x r k
    rw [Factor.turn,m.1,one_mul,turnRate,turnRate,Optics.speed,Optics.speed,potential,potential,m.2]
  · have m := x r k
    rw [Factor.time,m.1,one_mul,delayRate,delayRate,m.2,Optics.speed,Optics.speed,potential,potential,m.2]

end
end Theory.EventGeometry.Spherical.Radial.Shell
