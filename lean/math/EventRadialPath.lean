import math.EventRadialRay

/-!
# Affinely parameterized light paths for an arbitrary radial factor
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics

variable {G : Exterior} (U : Factor G) {a E L r t : ℝ}

def velocity (E L r : ℝ) := U.root r*speed G E L r

theorem square (h : Clear G E L a) (b : a < r) :
    U.velocity E L r ^ 2 = U.D r*(E^2-potential G L r) := by
  rw [velocity,mul_pow,U.root_sq (h.above.trans_lt b),h.square b]

theorem droot (b : √G.h < r) : HasDerivAt U.root (U.E r/U.root r) r := by
  apply (((U.deriv r b).sqrt (U.pos r b).ne')).congr_deriv
  unfold root
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem change (h : Clear G E L a) (b : a < r) :
    HasDerivAt (U.velocity E L) (U.E r/U.root r*speed G E L r +
      U.root r*((L^2*G.Q (r^2)/r^3)/speed G E L r)) r :=
  (U.droot (h.above.trans_lt b)).mul (h.slope b)

theorem positive (h : Clear G E L a) : PositiveSpeed a (U.velocity E L) :=
  ⟨fun _ b => mul_pos (U.root_pos (h.above.trans_lt b)) (h.positive b),
    fun _ b => (U.change h b).continuousAt.continuousWithinAt⟩

theorem solution (h : Clear G E L a) (u : t ∈ window a (U.velocity E L)) :
    let s := U.velocity E L
    let R := Optics.radius a s
    let T := integrate a s (fun x => E/G.F (x^2))
    let φ := integrate a s (fun x => L/x^2)
    U.NullAt E L T R φ (s ∘ R) t ∧ 0 < s (R t) := by
  let R := Optics.radius a (U.velocity E L)
  have g : R t ∈ Ioi a := Function.invFunOn_mem u
  have b := h.above.trans_lt g
  have e := U.positive h
  have d := e.dr u
  refine ⟨U.assemble b d ?_ (e.coord ?_ u) (e.coord ?_ u) (U.square h g),e.positive _ g⟩
  · apply ((U.change h g).comp t d).congr_deriv
    have z := h.positive g
    have k := U.root_pos b
    rw [radialRate,← h.square g,← U.root_sq b]
    change (_+_)*U.velocity E L (R t) = _
    rw [velocity]
    field_simp
    ring
  · intro r p
    have z := h.above.trans_lt p
    exact (continuousAt_const.div (G.radial_derivatives (inside z).le).1.continuousAt
      (lapse_pos z).ne').continuousWithinAt
  · intro r p
    have z := radial_pos (h.above.trans_lt p)
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (show r^2 ≠ 0 by positivity)).continuousWithinAt

def Passage (E L a : ℝ) :=
  ∃ (I : Set ℝ) (T R φ v : ℝ → ℝ), IsOpen I ∧ Convex ℝ I ∧ R '' I = Ioi a ∧
    ∀ t ∈ I, U.NullAt E L T R φ v t ∧ 0 < v t

theorem passage (h : Clear G E L a) : U.Passage E L a :=
  ⟨_,_,_,_,_,(U.positive h).isOpen,(U.positive h).convex,(U.positive h).cover,
    fun _ => U.solution h⟩

theorem passes : U.Passage E L (√G.h) ↔ L^2*G.A G.p < E^2 := by
  constructor
  · rintro ⟨I,T,R,φ,v,_,_,w,h⟩
    obtain ⟨t,u,y⟩ := (show √G.p ∈ R '' I from by rw [w]; exact Optics.peak G)
    obtain ⟨k,b⟩ := h t u
    have g := (U.null_iff k.outside).mp k.null
    rw [y,at_peak] at g
    exact sub_pos.mp (pos_of_mul_pos_right (g ▸ sq_pos_of_pos b)
      (U.pos _ (Optics.peak G)).le)
  · exact fun k => U.passage (clear k)

end
end Theory.EventGeometry.Spherical.Radial.Factor
