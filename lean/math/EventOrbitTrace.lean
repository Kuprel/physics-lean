import math.EventGlobalVacuum

/-!
# What a trace-free tidal signal requires of the source

Trace-free readings do not by themselves imply vacuum. In the
one-function spherical metric, either angular pressure and density
can cancel in the clock frame, or both vanish.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital

def Site.balanced (S : Site) := S.radial + S.vertical + S.a = 0

theorem Exterior.balance (G : Exterior) {x : ℝ} (u : G.p < x) :
    (G.site x u).balanced ↔ G.D x * (x*G.A x) + G.F x * G.T x = 0 := by
  let S := G.site x u
  have h : x*(G.Q x*(S.radial + S.vertical + S.a)) =
      G.D x * (x*G.A x) + G.F x * G.T x := by
    have b : S.q = G.Q x := G.site_q u
    have k := G.intercept_pos u
    rw [Site.radial,Site.vertical,S.gamma_sq,b]
    field_simp
    simp only [S,Exterior.site,Exterior.D,Exterior.T,densityTerm,pressureTerm,Exterior.Q]
    ring
  rw [← h,mul_eq_zero_iff_left (G.p_pos.trans u).ne',mul_eq_zero_iff_left (G.intercept_pos u).ne']
  rfl

theorem Exterior.vacuum_balance (G : Exterior) (n : G.Dominant)
    (e : G.D G.h = 0) {x : ℝ} (u : G.p < x) : (G.site x u).balanced := by
  obtain ⟨a,b,_⟩ := G.vacuum_at n le_rfl e (G.hp.trans u).le
  rw [G.balance,a,b,zero_mul,mul_zero,add_zero]

theorem Site.identical {U V : Site} (u : U.balanced) (v : V.balanced)
    (a : U.a = V.a) (q : U.q = V.q) (Q : Mat) : U.experiment Q = V.experiment Q := by
  have b : U.vertical = V.vertical := by rw [vertical,vertical,q,a]
  have l : U.radial = V.radial := by
    rw [balanced] at u v
    linarith only [u,v,a,b]
  have e : U.matrix Q = V.matrix Q := by
    funext t
    simp only [matrix,rotate,spin,tides,a,b,l]
  simp [experiment,e]

end
end Theory.EventGeometry.Spherical
