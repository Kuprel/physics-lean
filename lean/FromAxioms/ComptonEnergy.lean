import FromAxioms.ComptonAverage
import FromAxioms.BeamFlux

/-!
# Resolving the final energy constraint in the laboratory

At photon energy v the recoil energy is E(v). The sublevel condition
v + E(v) ≤ H has a single radial endpoint. Differentiating the
corresponding phase volume supplies the Jacobian of the delta function.
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open Filter Topology MeasureTheory Real PacketScattering

def root (m w c H : ℝ) := (H^2-m^2-w^2)/(2*(H-w*c))
def energy (m w c v : ℝ) := √(m^2+w^2+v^2-2*w*v*c)
def ratio (m w c : ℝ) := (1+w*(1-c)/m)⁻¹
def outgoing (m w c : ℝ) := m*w/(m+w*(1-c))

variable {m w c H : ℝ}

theorem denom (hm : 0 < m) (hw : 0 < w) (hc : c ≤ 1) :
    0 < m+w*(1-c) := add_pos_of_pos_of_nonneg hm (mul_nonneg hw.le (sub_nonneg.mpr hc))

theorem central (hm : 0 < m) (hw : 0 < w) (hc : c ≤ 1) :
    let v := outgoing m w c
    0 < v ∧ v ≤ w ∧ m*(w-v) = w*v*(1-c) ∧ v/w = ratio m w c ∧
      root m w c (m+w) = v := by
  have hd := denom hm hw hc
  have hd' : 0 < m+w-w*c := by linarith
  have he : 0 < 1+w*(1-c)/m := by
    have := sub_nonneg.mpr hc
    positivity
  unfold outgoing
  refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_,?_,?_,?_⟩
  · nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hc)]
  · field_simp; ring
  · unfold ratio; field_simp
  · unfold root; field_simp; ring

theorem energy_pos (hm : 0 < m) (hc : c^2 ≤ 1) (w v : ℝ) :
    0 < m^2+w^2+v^2-2*w*v*c := by
  nlinarith [sq_pos_of_pos hm,sq_nonneg (v-w*c),mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hc)]

theorem sublevel (hm : 0 < m) (hc : c^2 ≤ 1) (hH : w*c < H) (v : ℝ) :
    v + energy m w c v ≤ H ↔ v ≤ root m w c H := by
  have h₁ : 0 < H-w*c := by linarith
  have h₂ : root m w c H < H := by
    rw [root,div_lt_iff₀ (by positivity)]
    nlinarith [energy_pos hm hc w H]
  rw [← le_sub_iff_add_le',energy,Real.sqrt_le_iff]
  constructor
  · rintro ⟨_,h⟩
    rw [root,le_div_iff₀ (by positivity)]
    nlinarith
  · intro h
    refine ⟨by linarith,?_⟩
    rw [root,le_div_iff₀ (by positivity)] at h
    nlinarith

theorem energy_value (hm : 0 < m) (hw : 0 < w) (hc : c ≤ 1) :
    energy m w c (outgoing m w c) = m+w-outgoing m w c := by
  obtain ⟨_,hv,he,_⟩ := central hm hw hc
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith : 0 < m+w-outgoing m w c)).mpr
  nlinarith

theorem root_derivative (hH : w*c < H) (m : ℝ) :
    HasDerivAt (root m w c) ((H-root m w c H)/(H-w*c)) H := by
  have hh : 0 < H-w*c := by linarith
  unfold root
  convert ((((hasDerivAt_id' H).pow 2).sub_const (m^2)).sub_const (w^2)).div
    (((hasDerivAt_id' H).sub_const (w*c)).const_mul 2) (by dsimp; positivity) using 1
  all_goals try rfl
  norm_num
  field_simp


end
end FromAxioms.Compton
