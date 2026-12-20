import math.EventSkyFrame

/-!
# The shadow as a circular cap on a moving observer's sky

The inputs are a direction and a local frame. The criterion uses the
radial first integral, evaluated along the entire interval from the
horizon to the orbit. No angular size is inserted in this criterion.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Real Set

def Sky.dot (a b : Sky) := a.x*b.x + a.y*b.y + a.h*b.h

namespace Circle
variable (C : Circle) (O : Observer)

def shadow (d : Sky) : Prop :=
  let p := C.ingoing (O.ray d)
  0 ≤ p 1 ∧ C.allowed ((Orbit.energy C.m C.r (p 0) (p 1))^2)
    ((Orbit.angular C.r (p 2))^2 + (Orbit.angular C.r (p 3))^2)

theorem shadow_test (d : Sky) :
    C.shadow O d ↔ 0 ≤ d.x ∧ d.h^2 + (O.Y d)^2 ≤ C.fraction * (O.T d)^2 := by
  have hr := C.hr
  unfold shadow
  dsimp only
  rw [C.energy,C.angular,C.allowed_iff (mul_nonneg (sq_nonneg _) (add_nonneg
    (sq_nonneg _) (sq_nonneg _))),mul_pow C.lapse,C.lapse_sq]
  change 0 ≤ C.lapse*d.x ∧ C.r^2 * (d.h^2+(O.Y d)^2) ≤ 27*C.m^2*(C.f*(O.T d)^2) ↔ _
  rw [mul_nonneg_iff_of_pos_left C.lapse_pos]
  have e : 27*C.m^2*(C.f*(O.T d)^2) = C.r^2*(C.fraction*(O.T d)^2) := by
    rw [fraction,u]
    field_simp
  rw [e,mul_le_mul_iff_right₀ (sq_pos_of_pos hr)]

theorem shadow_plane (d : Sky) : C.shadow O d ↔ C.edge*O.T d ≤ d.x := by
  have b := mul_pos C.edge_pos (O.future d)
  rw [C.shadow_test]
  have e : (C.edge*O.T d)^2 = d.x^2 + (d.h^2+(O.Y d)^2) - C.fraction*(O.T d)^2 := by
    rw [mul_pow,edge_sq,← add_assoc,O.null]; ring
  constructor
  · rintro ⟨p,h⟩
    rw [← sq_le_sq₀ b.le p,e]
    linarith
  · intro h
    have a := b.le.trans h
    refine ⟨a,?_⟩
    rw [← sq_le_sq₀ b.le a,e] at h
    linarith

def length := √(1+(C.edge*O.w)^2)

theorem length_pos : 0 < C.length O := sqrt_pos.mpr (by positivity)
theorem length_sq : (C.length O)^2 = 1+(C.edge*O.w)^2 := sq_sqrt (by positivity)

def center : Sky where
  x := 1 / C.length O
  y := -(C.edge*O.w) / C.length O
  h := 0
  unit := by
    have n := C.length_pos O
    rw [div_pow,div_pow,neg_sq,one_pow,← add_div,← C.length_sq]
    rw [div_self (by positivity)]
    norm_num

def cosine := C.edge*O.g / C.length O

theorem cosine_pos : 0 < C.cosine O := div_pos (mul_pos C.edge_pos O.pos) (C.length_pos O)

theorem complement : 1 - (C.cosine O)^2 = C.fraction / (C.length O)^2 := by
  have l := C.length_pos O
  rw [cosine,div_pow,mul_pow,O.norm]
  field_simp
  rw [length_sq,mul_pow,edge_sq]
  ring

theorem cosine_lt : C.cosine O < 1 := by
  have h := C.complement O
  have k := div_pos C.fraction_pos (sq_pos_of_pos (C.length_pos O))
  nlinarith

def radius := arccos (C.cosine O)

theorem radius_range : C.radius O ∈ Ioo 0 (π/2) :=
  ⟨arccos_pos.mpr (C.cosine_lt O),arccos_lt_pi_div_two.mpr (C.cosine_pos O)⟩

theorem radius_cos : cos (C.radius O) = C.cosine O :=
  cos_arccos (by linarith [C.cosine_pos O]) (C.cosine_lt O).le

theorem cap (d : Sky) : C.shadow O d ↔ cos (C.radius O) ≤ (C.center O).dot d := by
  have l := C.length_pos O
  rw [shadow_plane,radius_cos]
  simp only [Observer.T,cosine,Sky.dot,center]
  field_simp
  constructor <;> intro h <;> linarith

theorem radius_sin : sin (C.radius O)^2 = C.fraction / (1 + (1-C.fraction)*O.w^2) := by
  rw [sin_sq,radius_cos,complement,length_sq,mul_pow,edge_sq]

theorem hover_radius : sin (C.radius hover)^2 = (1-C.z)^2*(1+2*C.z) := by
  rw [radius_sin,fraction_eq]
  simp [hover]

theorem rider_radius : sin (C.radius C.rider)^2 =
    3*(1-C.z)^2/(3 - 3*C.z + C.z^2) := by
  rw [radius_sin,fraction_eq]
  have p : 0 < 3 - 3*C.z + C.z^2 := by nlinarith [C.z_lt]
  have n : 0 < 1+(1-C.fraction)*C.w^2 :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (sub_nonneg.mpr C.fraction_lt.le) (sq_nonneg _))
  rw [fraction_eq] at n
  change _ / (1 + (1 - (1-C.z)^2*(1+2*C.z))*C.w^2) = _
  rw [div_eq_div_iff n.ne' p.ne']
  have h : 3*C.w^2*C.z = 1-C.z := by rw [mul_assoc,w_rule]; unfold z; ring
  linear_combination -C.z*(1-C.z)^2*(3-2*C.z)*h

end Circle
end
end Theory.EventGeometry.Orbital
