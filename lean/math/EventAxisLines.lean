import math.EventAxisStream

/-!
# Ordering and bracketing receiver radii by phase comparisons

A pair of distinct phase limits already orders the two stations.
The crossing of their measured tangents gives a strict separating
radius squared. Neither a common emitter nor alignment is needed
for this part.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

def tilt (p : Pairs) := (relative p)⁻¹
def base (p : Pairs) := label p * tilt p
def line (p : Pairs) (x : ℝ) := base p + x*tilt p
def crossing (p q : Pairs) := (base q-base p)/(tilt p-tilt q)
def rim (p : Pairs) := base p/(1-tilt p)
def long (p : Pairs) := 2*π/(√(Normal.strength (p 0))*(1/fraction p-2))
def short (p : Pairs) := 2*π*fraction p/√(Normal.strength (p 0))

namespace Recorded
variable {G : Exterior} {U : Factor G} {F B : Flash G} {p q : Pairs} {d e : ℝ}
variable (h : Recorded p U F d) (k : Recorded q U B e)
include h

theorem slope : tilt p = G.A F.x/G.A G.p := by rw [tilt,h.scale,inv_div]

theorem origin : base p = G.Q F.x/G.A G.p := by
  have a := G.rising _ (G.hp.trans F.above).le
  rw [base,h.tag,h.slope]
  field_simp

theorem normalized (x : ℝ) : line p x = G.line F.x x / G.A G.p := by
  rw [line,h.origin,h.slope,Exterior.line,add_div,mul_div_assoc]

theorem rim_eq : rim p = G.Q F.x / (G.A G.p - G.A F.x) := by
  have y := G.rising _ G.hp.le
  rw [rim,h.origin,h.slope,show 1-G.A F.x/G.A G.p =
    (G.A G.p-G.A F.x)/G.A G.p by rw [sub_div,div_self y.ne'],
    div_div_div_cancel_right₀ y.ne']

theorem bracket : G.p < rim p ∧ rim p < F.x := by
  have a := G.anti G.hp.le (G.hp.trans F.above).le F.above
  have v := G.strict_support G.hp.le F.above
  simp only [Exterior.line,Exterior.Q,G.photon] at v
  rw [h.rim_eq,lt_div_iff₀ (sub_pos.mpr a),div_lt_iff₀ (sub_pos.mpr a),Exterior.Q]
  constructor <;> linarith only [v.1,v.2]

theorem sky : Cap (U.receives F.x (U.site F h.small).rider) (rim p / F.x) := by
  rw [h.rim_eq,div_div,mul_comm (G.A G.p-G.A F.x)]
  exact U.silhouette F h.small

theorem periods : long p = F.longer ∧ short p = F.shorter := by
  have a := F.omega_pos
  have b := sqrt_pos.mpr (G.rising _ G.hp.le)
  have c := F.clock_pos
  rw [long,short,(h.reads 0).2.1,h.ratio,F.oscillator,rate,Flash.longer,Flash.shorter,
    show 1/(F.ω/(√(G.A G.p)+F.ω))-2 = (√(G.A G.p)-F.ω)/F.ω by field_simp; ring]
  constructor <;> field_simp

theorem predict {δ : ℝ} (a : δ ∈ Icc 0 (2*π)) :
    Spacing (U.withMotion F δ) (long p) ∧ Spacing (U.against F δ) (short p) := by
  rw [h.periods.1,h.periods.2]
  exact U.delays F a

include k

theorem order : tilt q < tilt p ↔ F.x < B.x := by
  rw [h.slope,k.slope,div_lt_div_iff_of_pos_right (G.rising _ G.hp.le)]
  exact G.anti.lt_iff_gt (G.hp.trans B.above).le (G.hp.trans F.above).le

theorem separate (a : tilt q < tilt p) :
    F.x < crossing p q ∧ crossing p q < B.x := by
  have w := (h.order k).mp a
  obtain ⟨j,l⟩ := G.strict_support (G.hp.trans F.above).le w
  have y := G.rising _ G.hp.le
  have m : line p F.x < line q F.x := by
    rw [h.normalized,k.normalized,G.contact]
    exact div_lt_div_of_pos_right l y
  have n : line q B.x < line p B.x := by
    rw [h.normalized,k.normalized,G.contact]
    exact div_lt_div_of_pos_right j y
  rw [crossing,lt_div_iff₀ (sub_pos.mpr a),div_lt_iff₀ (sub_pos.mpr a)]
  unfold line at m n
  constructor <;> linarith only [m,n]

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
