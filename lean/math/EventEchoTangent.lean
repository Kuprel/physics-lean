import math.EventGateTables
import math.EventRadialMatter

/-!
# A tangent to the normalized lapse from one stream of probabilities

Only the with-motion direction is needed. The other direction gives
a prediction. No area, radius, angular size or duration occurs in
the definitions of the five readings below.
-/
namespace Theory.EventGeometry.Spherical.Radial.Echo
noncomputable section
open Real Set Filter Topology Orbital Optics Matrix

def long (L : Tables) := read L Solver.elapsed
def short (L : Tables) := (1 / long L + √(read L upright)/π)⁻¹
def weight (L : Tables) := (√(read L slope)+2*π*√(read L intercept)/long L)^2
def line (L : Tables) (x : ℝ) := (read L intercept + x*read L slope)/weight L
def rim (L : Tables) := read L intercept / (weight L - read L slope)

variable {G : Exterior} {U : Factor G} {F : Flash G} {L : Tables}

structure Observed (L : Tables) (U : Factor G) (F : Flash G) : Prop where
  small : U.small F
  stream : ∃ (δ : ℝ) (_ : δ ∈ Icc (0:ℝ) (2*π)) (Q : Mat) (_ : Q*Qᵀ = 1),
    Collected L (gates (U.site F small) Q (U.withMotion F δ))

namespace Observed
variable (h : Observed L U F)
include h

theorem local_data :
    long L = F.longer ∧ read L slope = U.D F.o * G.A F.x ∧
    read L intercept = U.D F.o * G.Q F.x ∧ read L upright = F.orbit.vertical := by
  obtain ⟨_,p,_,o,m⟩ := h.stream
  obtain ⟨a,b,c,e,_⟩ := ((U.delays F p).1.untimed o m)
  rw [U.scaled,Flash.orbit,G.site_q] at e
  exact ⟨a,b,e,c.trans (U.vertical F h.small)⟩

theorem representative :
    ∃ p ∈ L, Match ⟨p,long L,F.shadow⟩ U F ∧
      slope p = read L slope ∧ upright p = read L upright ∧ intercept p = read L intercept := by
  obtain ⟨d,p,Q,o,m⟩ := h.stream
  have a := (U.delays F p).1
  have : (cofinite ⊓ 𝓟 L).NeBot := m.many.cofinite_inf_principal_neBot
  have c : ∀ᶠ t in cofinite ⊓ 𝓟 L, t ∈ L := mem_inf_of_right (mem_principal_self _)
  obtain ⟨t,b,k,n,_,s⟩ := (c.and (a.untimed o m).2.2.2.2).exists
  have z : Match ⟨t,long L,F.shadow⟩ U F :=
    ⟨h.small,k,⟨_,s⟩,⟨d,p,by dsimp only; rw [h.local_data.1]; exact a.2.2⟩,U.silhouette F h.small⟩
  obtain ⟨_,i,j,l⟩ := h.local_data
  exact ⟨t,b,z,z.readings.1.trans i.symm,z.readings.2.2.trans l.symm,z.readings.2.1.trans j.symm⟩

theorem scale : weight L = U.D F.o * G.A G.p := by
  obtain ⟨t,_,z,i,_,k⟩ := h.representative
  rw [weight,← i,← k]
  exact z.scale

theorem opposite : short L = F.shorter := by
  obtain ⟨t,_,z,_,i,_⟩ := h.representative
  rw [short,← i]
  exact z.opposite

theorem predict {δ : ℝ} (p : δ ∈ Icc 0 (2*π)) :
    Spacing (U.against F δ) (short L) := by
  rw [h.opposite]; exact (U.delays F p).2

theorem normalized (x : ℝ) : line L x = G.line F.x x / G.A G.p := by
  rw [line,h.scale,h.local_data.2.1,h.local_data.2.2.1,mul_left_comm x,← mul_add,
    mul_div_mul_left _ _ (U.at_receiver F).ne']
  rfl

theorem rim_eq : rim L = G.Q F.x / (G.A G.p - G.A F.x) := by
  rw [rim,h.local_data.2.2.1,h.scale,h.local_data.2.1,← mul_sub,
    mul_div_mul_left _ _ (U.at_receiver F).ne']

theorem bracket : G.p < rim L ∧ rim L < F.x := by
  have e := G.anti G.hp.le (G.hp.trans F.above).le F.above
  have v := G.strict_support G.hp.le F.above
  simp only [Exterior.line,Exterior.Q,G.photon] at v
  rw [h.rim_eq,lt_div_iff₀ (sub_pos.mpr e),div_lt_iff₀ (sub_pos.mpr e),Exterior.Q]
  constructor <;> linarith only [v.1,v.2]

theorem sky : Cap (U.receives F.x (U.site F h.small).rider) (rim L / F.x) := by
  rw [h.rim_eq,div_div, mul_comm (G.A G.p-G.A F.x)]
  exact U.silhouette F h.small

end Observed
end
end Theory.EventGeometry.Spherical.Radial.Echo
