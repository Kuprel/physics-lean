import FromAxioms.PhotonAction

/-!
# Applying the vacuum energy floor to the two-vector action

Leave both longitudinal coefficients, the longitudinal mixing and the
light mass term free. Work in a mass eigenbasis with unit diagonal
transverse normalizations. The massive eigenvalue is M². The trial
states are homogeneous velocities at zero displacement and static
longitudinal Fourier displacements at zero velocity.

For a homogeneous velocity, the real-time Lagrangian is the negative
of the time symbol with the zero-derivative part removed. For a static
displacement the energy is the spatial symbol, including its mass term.
-/
namespace FromAxioms.PhotonEnergy
noncomputable section
open Matrix Forces MassiveResponse PhotonAction

/-- v measures the departure of the heavy longitudinal coefficient from -1. -/
def density (M g b d u v : ℝ) (k A B : Vec) :=
  action M g b d u k A B + v * (kdot k B)^2 / 2

/-- Frame independence of this model under any simultaneous transformation
of the momenta and fields preserving the Minkowski pairing. -/
theorem invariant (L : Vec → Vec) (h : ∀ X Y, kdot (L X) (L Y) = kdot X Y)
    (M g b d u v : ℝ) (k A B : Vec) :
    density M g b d u v (L k) (L A) (L B) = density M g b d u v k A B := by
  have hs : ksq (L k) = ksq k := h k k
  simp only [density, action, hs, h]

def lagrangian (M g b d u v : ℝ) (U V : Vec) :=
  density M g b d u v 0 U V - density M g b d u v ![1,0,0,0] U V

/-- The radial derivative computes the momentum-velocity pairing. -/
def kinetic (M g b d u v : ℝ) (U V : Vec) :=
  deriv (fun t : ℝ => lagrangian M g b d u v (t • U) (t • V)) 1 -
    lagrangian M g b d u v U V

theorem legendre (M g b d u v : ℝ) (U V : Vec) :
    kinetic M g b d u v U V = lagrangian M g b d u v U V := by
  have hp (k : Vec) (t : ℝ) :
      density M g b d u v k (t • U) (t • V) = t^2 * density M g b d u v k U V := by
    simp only [density, action, scale_right]
    rw [symmetric (t • U) U, symmetric (t • U) V, symmetric (t • V) V,
      scale_right, scale_right, scale_right, symmetric V U]
    ring
  have he : (fun t : ℝ => lagrangian M g b d u v (t • U) (t • V)) =
      fun t : ℝ => t^2 * lagrangian M g b d u v U V := by
    funext t
    rw [lagrangian, hp, hp, ← mul_sub, lagrangian]
  rw [kinetic, he, ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).deriv]
  norm_num
  ring

/-- Time components, transverse spatial components, and one spatial
longitudinal mode of arbitrary wave number r. -/
inductive Trial where
  | temporal (x y : ℝ)
  | transverse (x y : ℝ)
  | longitudinal (r x y : ℝ)

def energy (M g b d u v : ℝ) : Trial → ℝ
  | .temporal x y => kinetic M g b d u v ![x,0,0,0] ![y,0,0,0]
  | .transverse x y => kinetic M g b d u v ![0,x,0,0] ![0,y,0,0]
  | .longitudinal r x y => density M g b d u v ![0,r,0,0] ![0,x,0,0] ![0,y,0,0]

def longitudinalForm (g b d v x y : ℝ) :=
  (1 + b) * x^2 + 2 * (g + d) * x * y + v * y^2

variable (M g b d u v : ℝ)

theorem temporal (x y : ℝ) :
    energy M g b d u v (.temporal x y) = -longitudinalForm g b d v x y / 2 := by
  rw [energy, legendre]
  simp [lagrangian, density, action, longitudinalForm, ksq_eq, kdot, Fin.sum_univ_four,
    sgn_0, sgn_1, sgn_2, sgn_3, vec4_2, vec4_3]
  ring

theorem transverse_energy (x y : ℝ) :
    energy M g b d u v (.transverse x y) = (x^2 + 2 * g * x * y + y^2) / 2 := by
  rw [energy, legendre]
  simp [lagrangian, density, action, ksq_eq, kdot, Fin.sum_univ_four,
    sgn_0, sgn_1, sgn_2, sgn_3, vec4_2, vec4_3]
  ring

theorem longitudinal (r x y : ℝ) :
    energy M g b d u v (.longitudinal r x y) =
      (u * x^2 + M^2 * y^2 + r^2 * longitudinalForm g b d v x y) / 2 := by
  simp [energy, density, action, longitudinalForm, ksq_eq, kdot, Fin.sum_univ_four,
    sgn_0, sgn_1, sgn_2, sgn_3, vec4_2, vec4_3]
  ring

end
end FromAxioms.PhotonEnergy
