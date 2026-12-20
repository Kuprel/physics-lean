import math.EventAxisDeficit
import math.EventAxisEnvelope

/-!
# The radial derivative of the observable phase deficit

All stations receive light from the same unknown emission radius.
Its contribution is a common additive constant in the total deficit.
At the photon circle use the derivative from outside.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {G : Exterior} {I : Type*}

namespace Factor
variable (U : Factor G)

def accumulation (s r : ℝ) :=
  √(G.A G.p)*(∫ t in s..r, U.actionRate (Optics.limit G) t)

theorem accumulates {s r : ℝ} (u : √G.h < s) (v : √G.h < r) :
    HasDerivAt (U.accumulation s) (√(G.A G.p)*U.actionRate (Optics.limit G) r) r := by
  have sub := (convex_Ioi (√G.h)).isPreconnected.ordConnected.uIcc_subset u v
  have c := U.rate_cont (Optics.limit G)
  exact (intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioi _ v) (isOpen_Ioi.continuousOn_iff.mp c v)).const_mul _

end Factor

namespace AxisSurvey

def path (P : I → Pairs) (r : ℝ) :=
  limUnder (comap (radius P) (𝓝 r)) (fun i => total (P i))
def change (P : I → Pairs) := derivWithin (path P) (Ici (√(edge P)))
def factor (P : I → Pairs) (r : ℝ) := 1 + √(1-lapse P (r^2)/r^2)
def scaleAt (P : I → Pairs) (r : ℝ) := ((r^2*factor P r*change P r)^2)⁻¹
def radial (P : I → Pairs) (r : ℝ) := scaleAt P r * lapse P (r^2)

namespace Survey
variable {P : I → Pairs} {U : Factor G} (f : Survey P U)
include f

theorem time {r : ℝ} (a : √G.p ≤ r) : lapse P (r^2) = G.F (r^2)/G.A G.p := by
  have v := pow_le_pow_left₀ (sqrt_nonneg G.p) a 2
  rw [sq_sqrt G.p_pos.le] at v
  exact f.profile v

theorem integral (i : I) {r : ℝ} (a : √G.p ≤ r) :
    path P r = U.accumulation (f.flash i).s r := by
  have : (comap (radius P) (𝓝 r)).NeBot := comap_neBot_iff.mpr fun _ b => f.near a b
  have k := (U.accumulates (f.flash i).inner ((Optics.peak G).trans_le a)).continuousAt.tendsto.comp
    (tendsto_comap (f:=radius P))
  apply Tendsto.limUnder_eq
  apply k.congr'
  filter_upwards with j
  rw [Function.comp_apply,f.distance,f.common i j,(f.fits j).measured]
  rfl

theorem derivative {r : ℝ} (a : √G.p ≤ r) :
    change P r = √(G.A G.p)*U.actionRate (Optics.limit G) r := by
  obtain ⟨i⟩ := f.ne
  rw [change,f.photon]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici _ _ a)
  exact (U.accumulates (f.flash i).inner ((Optics.peak G).trans_le a)).hasDerivWithinAt.congr_of_mem
    (fun _ k => f.integral i k) a

theorem correction {r : ℝ} (a : √G.p ≤ r) :
    factor P r = 1+speed G 1 (Optics.limit G) r := by
  rw [factor,f.time a,speed,potential,Optics.limit,inv_pow,sq_sqrt (G.rising _ G.hp.le).le,one_pow]
  congr 3
  ring

theorem slope {r : ℝ} (a : √G.p ≤ r) :
    r^2*factor P r*change P r = (U.root r * √(G.A G.p))⁻¹ := by
  have o := (sqrt_pos.mpr G.p_pos).trans_le a
  have z := U.root_pos ((Optics.peak G).trans_le a)
  have t := sqrt_pos.mpr (G.rising _ G.hp.le)
  have k : 0 < 1+speed G 1 (Optics.limit G) r :=
    add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)
  rw [f.correction a,f.derivative a,Factor.actionRate,Factor.kernel,Factor.weight]
  field_simp
  rw [Optics.limit,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 t.ne')]

theorem scale {r : ℝ} (a : √G.p ≤ r) : scaleAt P r = U.D r * G.A G.p := by
  rw [scaleAt,f.slope a,inv_pow,inv_inv,mul_pow,U.root_sq ((Optics.peak G).trans_le a),
    sq_sqrt (G.rising _ G.hp.le).le]

end Survey
end AxisSurvey
end
end Theory.EventGeometry.Spherical.Radial
