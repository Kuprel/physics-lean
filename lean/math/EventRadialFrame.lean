import math.EventRadialJet
import math.EventRadialSite

/-!
# The physical frame and connection at the orbit

S is the scaled set of local parameters of the clock decoder.
The true coefficient of dt² is -S.f/d. Multiplying just the
time component by the square root of d identifies the frames
at this fixed radius. This map does not equate the two metrics
on a radial neighbourhood.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Matrix Orbital

structure Frame where
  S : Site
  d : ℝ
  e : ℝ
  pos : 0 < d

namespace Frame
variable (B : Frame)

def g := metric B.S.r (B.S.f/B.d) B.S.f⁻¹ 1
def coefficients := gamma B.S.r B.S.r⁻¹ (B.S.f/B.d) (B.d*B.S.f⁻¹) B.d B.d⁻¹
  1 0 1 (B.S.r*B.S.a/B.d) B.e
def sec := planes B.S.r⁻¹ (B.S.f/B.d) B.d (B.S.r*B.S.a/B.d) (B.S.l/B.d) B.e
def rm (i j a b : Fin 4) :=
  B.sec i j * ((if a = i then B.g j b else 0) - if a = j then B.g i b else 0)

def cast (p : V) : V := ![√B.d*p 0,p 1,p 2,p 3]
def staticFrame (p : V) := B.cast (B.S.staticFrame p)
def velocity := B.cast B.S.velocityVector
def lower (p : V) := B.g *ᵥ p
def along (p : V) : V := fun a =>
  ∑ i, B.velocity i * ∑ j, B.coefficients i a j * p j

theorem covariant (p : V) : B.along (B.cast p) = B.cast (B.S.along p) := by
  have h := B.pos
  have z : B.S.velocityVector 1 = 0 := by rw [Site.motion]; rfl
  funext i
  fin_cases i <;> simp [along,velocity,coefficients,cast,Site.along,Site.coefficients,
    gamma,connection,Fin.sum_univ_four,z] <;> field_simp
  all_goals ring_nf
  all_goals rw [sq_sqrt h.le]
  all_goals ring

theorem geodesic : B.along B.velocity = 0 := by
  rw [velocity,B.covariant,Site.geodesic]
  funext i
  fin_cases i <;> simp [cast]

theorem cancel (p q : V) (i : Fin 4) :
    B.cast p i * B.lower (B.cast q) i = p i * B.S.lower q i := by
  have h := B.pos
  fin_cases i <;> simp [cast,lower,g,Site.lower,Site.g,metric,Matrix.mulVec,dotProduct,
    Fin.sum_univ_four]
  field_simp
  ring_nf
  rw [sq_sqrt h.le]
  ring

theorem pairing (p q : V) :
    B.lower (B.cast p) ⬝ᵥ B.cast q = B.S.lower p ⬝ᵥ q := by
  rw [dotProduct_comm,dotProduct_comm (B.S.lower p)]
  exact Finset.sum_congr rfl fun i _ => B.cancel q p i

theorem unit : B.lower B.velocity ⬝ᵥ B.velocity = -1 := by
  rw [velocity,B.pairing,Site.velocityVector,Site.localFrame,Site.static_isometry,Observer.isometry]
  change -(1:ℝ)*1+0*0+0*0+0*0 = -1
  norm_num

def transported (x : Axis) (t : ℝ) := B.cast (B.S.parallelFrame x t)

theorem orthogonal (x y : Axis) (t : ℝ) :
    B.lower (B.transported x t) ⬝ᵥ B.transported y t = x ⬝ᵥ y ∧
    B.lower (B.transported x t) ⬝ᵥ B.velocity = 0 := by
  rw [transported,transported,velocity,B.pairing,B.pairing]
  exact ⟨B.S.frame_metric x y t,B.S.frame_orthogonal x t⟩

theorem parallel (x : Axis) (t : ℝ) :
    HasDerivAt (B.transported x) (-B.along (B.transported x t)) t := by
  have k := hasDerivAt_pi.mp (B.S.parallel x t)
  rw [transported,B.covariant]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [transported,cast]
  · simpa using (k 0).const_mul (√B.d)
  · exact k 1
  · exact k 2
  · exact k 3

end Frame
end
end Theory.EventGeometry.Spherical.Radial
