import math.EventRaySpiral

/-!
# Predictions per turn

The two limits are uniform over pairs of points on any one critical
outgoing geodesic close to the photon sphere. The second is a log
ratio of radial offsets, not a ratio of observed image angles.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology

def rate (G : Exterior) := G.p * √(-2*G.J G.p)
def period (G : Exterior) := 2*π/√(G.A G.p)
def offset (a r : ℝ) := log (r-a)

theorem source (G : Exterior) : rate G ^ 2 = 1 - (G.D G.p + G.T G.p) := by
  have j := G.falling G.p G.hp.le
  rw [rate,mul_pow,sq_sqrt (by linarith),Exterior.D,Exterior.T,densityTerm,
    pressureTerm,G.photon]
  ring

theorem rate_pos (G : Exterior) : 0 < rate G :=
  mul_pos G.p_pos (sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) (G.falling _ G.hp.le)))

theorem rate_le_one {G : Exterior} (n : G.Weak) : rate G ≤ 1 := by
  nlinarith only [source G,n.2 G.p G.hp.le]

namespace Critical
variable {G : Exterior} {E L : ℝ} (h : Critical G E L)
include h

theorem ratio : E = L*√(G.A G.p) := by
  have v := congrArg Real.sqrt h.edge
  rwa [sqrt_mul (sq_nonneg _),sqrt_sq h.positive.le,sqrt_sq h.future.le,eq_comm] at v

theorem time_ratio :
    Tendsto (fun r => E/G.F (r^2)/speed G E L r/(L/r^2/speed G E L r))
      (𝓝[>] (√G.p)) (𝓝 (√(G.A G.p))⁻¹) := by
  have s := G.p_pos
  have t := G.rising _ G.hp.le
  have e := h.positive
  have u : 0 < G.F G.p := by rw [G.photon]; positivity
  have w : E/G.F G.p/(L/G.p) = (√(G.A G.p))⁻¹ := by
    rw [G.photon,h.ratio]
    field_simp
    rw [sq_sqrt t.le]
  rw [← w]
  have a := (G.first _ G.hp.le).continuousAt.tendsto.comp (sq_limit G)
  apply ((tendsto_const_nhds.div a u.ne').div (tendsto_const_nhds.div (sq_limit G) s.ne')
    (div_pos e s).ne').congr'
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  exact (div_div_div_cancel_right₀ (h.clear.positive hr).ne' _ _).symm

theorem offset_ratio :
    Tendsto (fun r => (r-√G.p)⁻¹/(L/r^2/speed G E L r))
      (𝓝[>] (√G.p)) (𝓝 (rate G)) := by
  have z : exponent G L/(L/G.p) = rate G := by
    rw [exponent,show -2*L^2*G.J G.p = L^2*(-2*G.J G.p) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq h.positive.le,rate,div_div_eq_mul_div]
    have l := h.positive
    field_simp
  rw [← z]
  apply ((critical_rate h.edge).div (tendsto_const_nhds.div (sq_limit G) G.p_pos.ne')
    (div_pos h.positive G.p_pos).ne').congr'
  filter_upwards with r
  change speed G E L r/(r-√G.p)/(L/r^2) = _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem one_turn :
    Increment (√G.p) (azimuth G E L) (time G E L) (2*π) (period G) ∧
    Increment (√G.p) (azimuth G E L) (offset (√G.p)) (2*π) (2*π*rate G) := by
  rw [period,div_eq_mul_inv]
  exact ⟨increment (fun _ p => h.dt p) (fun _ p => h.dφ p)
    (fun _ p => (h.spin p).ne') h.time_ratio _,
    increment (fun _ p => log_rate p) (fun _ p => h.dφ p)
    (fun _ p => (h.spin p).ne') h.offset_ratio _⟩

end Critical
end
end Theory.EventGeometry.Spherical.Optics
