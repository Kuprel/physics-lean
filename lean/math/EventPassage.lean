import math.EventRaySolution
import math.EventAreaAmbiguity

/-!
# The optical test is a dynamical threshold

A clear direction gives an outgoing null geodesic covering the
whole open exterior. At the limiting value there are both a
circular geodesic and an outgoing one strictly above the circle.
Only the latter can meet an observer outside the photon sphere.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Orbital

def Circular (G : Exterior) (E L : ℝ) :=
  ∀ t : ℝ, NullAt G E L (fun s => s*(E/G.F G.p)) (fun _ => √G.p)
    (fun s => s*(L/G.p)) (fun _ => 0) t

variable {G : Exterior} {E L x : ℝ}

theorem peak (G : Exterior) : √G.h < √G.p := sqrt_lt_sqrt G.hh.le G.hp

theorem at_peak (G : Exterior) (L : ℝ) : potential G L (√G.p) = L^2*G.A G.p := by
  rw [potential,sq_sqrt G.p_pos.le,G.photon,mul_div_cancel_left₀ _ G.p_pos.ne']

theorem clear (k : L^2*G.A G.p < E^2) : Clear G E L (√G.h) := by
  refine ⟨le_rfl,fun r h => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (G.optical_maximum (inside h).le).1 (sq_nonneg L)) k

theorem passes : Passage G E L (√G.h) ↔ L^2*G.A G.p < E^2 := by
  constructor
  · rintro ⟨I,T,R,φ,v,_,_,w,h⟩
    obtain ⟨t,u,y⟩ := (show √G.p ∈ R '' I from by rw [w]; exact peak G)
    obtain ⟨a,b⟩ := h t u
    have g := (null_iff a.outside).mp a.null
    rw [y,at_peak] at g
    exact sub_pos.mp (g ▸ sq_pos_of_pos b)
  · exact fun k => (clear k).passage

theorem edge_clear (a : 0 < E) (k : L^2*G.A G.p = E^2) :
    Clear G E L (√G.p) := by
  have v : L ≠ 0 := by
    rintro rfl
    norm_num at k
    exact (sq_pos_of_pos a).ne k
  refine ⟨(peak G).le,fun r h => ?_⟩
  have w := pow_lt_pow_left₀ h (sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_sqrt G.p_pos.le] at w
  obtain ⟨m,u⟩ := G.optical_maximum (G.hp.trans w).le
  rw [← k]
  exact mul_lt_mul_of_pos_left (lt_of_le_of_ne m (mt u.mp w.ne')) (sq_pos_of_ne_zero v)

theorem circular : Circular G E L ↔ L^2*G.A G.p = E^2 := by
  constructor
  · intro h
    have g : (0:ℝ)^2 = E^2-potential G L (√G.p) := (null_iff (peak G)).mp (h 0).null
    rw [at_peak] at g
    linarith only [g]
  · intro e t
    apply assemble (R:=fun _ => √G.p) (V₁:=fun _ => 0) (t:=t) (peak G) (hasDerivAt_const _ _)
    · rw [sq_sqrt G.p_pos.le,Exterior.Q,G.photon,sub_self,mul_zero,zero_div]
      exact hasDerivAt_const _ _
    · rw [sq_sqrt G.p_pos.le]
      simpa using (hasDerivAt_id' t).mul_const (E/G.F G.p)
    · rw [sq_sqrt G.p_pos.le]
      simpa using (hasDerivAt_id' t).mul_const (L/G.p)
    · rw [at_peak,e,sub_self]
      norm_num

def energy (G : Exterior) (x : ℝ) (O : Observer) (d : Sky) := √(G.F x)*O.T d
def angularMomentum (x : ℝ) (O : Observer) (d : Sky) := √(x*(d.h^2+(O.Y d)^2))

def receives (G : Exterior) (x : ℝ) (O : Observer) (d : Sky) :=
  let E := energy G x O d
  let L := angularMomentum x O d
  0 ≤ d.x ∧ (Passage G E L (√G.h) ∨ (Circular G E L ∧ Passage G E L (√G.p)))

theorem threshold (h : G.p < x) (O : Observer) :
    G.Pass x O = receives G x O := by
  funext d
  apply propext
  have y := G.p_pos.trans h
  have z : 0 < G.F x := (G.site x h).lapse_pos
  have p : 0 < energy G x O d := mul_pos (sqrt_pos.mpr z) (O.future d)
  have e : energy G x O d ^ 2 = G.F x * O.T d ^ 2 := by rw [energy,mul_pow,sq_sqrt z.le]
  have l : angularMomentum x O d ^ 2 = x*(d.h^2+(O.Y d)^2) :=
    sq_sqrt (by positivity)
  rw [G.pass_iff h,← e,← l]
  simp only [receives,passes,circular]
  apply and_congr_right
  intro _
  constructor
  · intro k
    exact k.lt_or_eq.imp_right fun w => ⟨w,(edge_clear p w).passage⟩
  · rintro (k|⟨k,_⟩)
    · exact k.le
    · exact k.le

end
end Theory.EventGeometry.Spherical.Optics
