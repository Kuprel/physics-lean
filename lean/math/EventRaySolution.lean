import math.EventSurveyExample
import math.EventRayGeometry
import math.EventOpticalParameter

/-!
# Building an affine light path on the open radial range

For energies strictly above the potential along the chosen radial
half-line, invert the radial integral. Integrating the rates of the
other coordinates yields a single null geodesic on an open interval.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set

def speed (G : Exterior) (E L r : ℝ) := √(E^2-potential G L r)

structure Clear (G : Exterior) (E L a : ℝ) : Prop where
  above : √G.h ≤ a
  gap : ∀ r > a, potential G L r < E^2

def Passage (G : Exterior) (E L a : ℝ) :=
  ∃ (I : Set ℝ) (T R φ v : ℝ → ℝ), IsOpen I ∧ Convex ℝ I ∧ R '' I = Ioi a ∧
    ∀ t ∈ I, NullAt G E L T R φ v t ∧ 0 < v t

variable {G : Exterior} {a r E L t : ℝ}

theorem potential_rate (L : ℝ) (h : √G.h < r) :
    HasDerivAt (potential G L) (-2*(L^2*G.Q (r^2)/r^3)) r := by
  have b := radial_pos h
  have k := (G.radial_derivatives (inside h).le).1
  apply ((k.div ((hasDerivAt_id' r).pow 2)
    (show r^2 ≠ 0 by positivity)).const_mul (L^2)).congr_deriv
  norm_num [Exterior.Q]
  field_simp
  ring

namespace Clear
variable (h : Clear G E L a)
include h

theorem positive (u : a < r) : 0 < speed G E L r :=
  sqrt_pos.mpr (sub_pos.mpr (h.gap _ u))

theorem square (u : a < r) : (speed G E L r)^2 = E^2 - potential G L r :=
  sq_sqrt (sub_nonneg.mpr (h.gap _ u).le)

theorem slope (u : a < r) :
    HasDerivAt (speed G E L) ((L^2*G.Q (r^2)/r^3) / speed G E L r) r := by
  apply (((potential_rate L (h.above.trans_lt u)).const_sub (E^2)).sqrt
    (sub_pos.mpr (h.gap _ u)).ne').congr_deriv
  change -(-2*_)/(2*speed G E L r) = _
  have k := h.positive u
  field_simp

theorem good : PositiveSpeed a (speed G E L) :=
  ⟨fun _ p => h.positive p,fun _ p => (h.slope p).continuousAt.continuousWithinAt⟩

theorem solution (u : t ∈ window a (speed G E L)) :
    let s := speed G E L
    let R := radius a s
    let T := integrate a s (fun x => E / G.F (x^2))
    let φ := integrate a s (fun x => L / x^2)
    NullAt G E L T R φ (s ∘ R) t ∧ 0 < s (R t) := by
  have g : radius a (speed G E L) t ∈ Ioi a := Function.invFunOn_mem u
  have b := h.above.trans_lt g
  have n := h.positive g
  have d := h.good.dr u
  refine ⟨assemble b d ?_ (h.good.coord ?_ u) (h.good.coord ?_ u) (h.square g),n⟩
  · apply ((h.slope g).comp t d).congr_deriv
    exact div_mul_cancel₀ _ n.ne'
  · intro r p
    have z := h.above.trans_lt p
    exact (continuousAt_const.div (G.radial_derivatives (inside z).le).1.continuousAt
      (lapse_pos z).ne').continuousWithinAt
  · intro r p
    have z := radial_pos (h.above.trans_lt p)
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (show r^2 ≠ 0 by positivity)).continuousWithinAt

theorem passage : Passage G E L a :=
  ⟨_,_,_,_,_,h.good.isOpen,h.good.convex,h.good.cover,fun _ => h.solution⟩

end Clear
end
end Theory.EventGeometry.Spherical.Optics
