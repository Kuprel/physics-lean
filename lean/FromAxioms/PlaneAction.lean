import FromAxioms.SchwartzAction
import FromAxioms.FreeKernel

/-!
# Rotations and boosts in plane coordinates

The infinitesimal matrices differ in the sign of the second component.
Their pullbacks act continuously on the same real Schwartz space.
-/
namespace FromAxioms.PlaneAction
open BulkDistribution (Plane Test)
open Real Filter Topology
noncomputable section

structure Flow where
  sign : ℝ
  C : ℝ → ℝ
  S : ℝ → ℝ
  C_zero : C 0 = 1
  S_zero : S 0 = 0
  C_add : ∀ a b, C (a+b) = C a * C b + sign*S a*S b
  S_add : ∀ a b, S (a+b) = S a * C b + C a * S b
  C_deriv : ∀ a, HasDerivAt C (sign*S a) a
  S_deriv : ∀ a, HasDerivAt S (C a) a

def rotation : Flow where
  sign := -1
  C := cos
  S := sin
  C_zero := cos_zero
  S_zero := sin_zero
  C_add a b := by rw [cos_add]; ring
  S_add := sin_add
  C_deriv a := by simpa using hasDerivAt_cos a
  S_deriv := hasDerivAt_sin

def boost : Flow where
  sign := 1
  C := cosh
  S := sinh
  C_zero := cosh_zero
  S_zero := sinh_zero
  C_add a b := by rw [cosh_add,one_mul]
  S_add := sinh_add
  C_deriv a := by simpa using hasDerivAt_cosh a
  S_deriv := hasDerivAt_sinh

namespace Flow
variable (G : Flow)

def J : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (G.sign • ContinuousLinearMap.fst ℝ ℝ ℝ)

def L (a : ℝ) : Plane →L[ℝ] Plane :=
  G.C a • ContinuousLinearMap.id ℝ Plane + G.S a • G.J

theorem coord (a : ℝ) (x : Plane) :
    G.L a x = (G.C a*x.1 + G.S a*x.2, G.C a*x.2 + G.S a*(G.sign*x.1)) := rfl

theorem zero (x : Plane) : G.L 0 x = x := by
  simp [coord,G.C_zero,G.S_zero]

theorem add (a b : ℝ) (x : Plane) : G.L (a+b) x = G.L a (G.L b x) := by
  simp only [coord,G.C_add,G.S_add]
  ext <;> ring

def act (a : ℝ) : Plane ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.equivOfInverse (G.L a) (G.L (-a))
    (fun x => by rw [← G.add,neg_add_cancel,G.zero])
    (fun x => by rw [← G.add,add_neg_cancel,G.zero])

theorem L_cont : Continuous G.L := by
  have c : Continuous G.C := continuous_iff_continuousAt.mpr fun a => (G.C_deriv a).continuousAt
  have s : Continuous G.S := continuous_iff_continuousAt.mpr fun a => (G.S_deriv a).continuousAt
  unfold L
  fun_prop

def pull (a : ℝ) : Test →L[ℝ] Test := SchwartzAction.pull (G.act a)

theorem read (f : Test) (a : ℝ) (x : Plane) : G.pull a f x = f (G.L a x) := rfl

theorem pull_zero (f : Test) : G.pull 0 f = f := by
  ext x
  rw [read,G.zero]

theorem pull_add (f : Test) (a b : ℝ) : G.pull (a+b) f = G.pull b (G.pull a f) := by
  ext x
  rw [read,read,read,add]

theorem continuous (f : Test) : Continuous (fun a => G.pull a f) :=
  SchwartzAction.continuous G.act G.L_cont (G.L_cont.comp continuous_neg) f

theorem velocity (x : Plane) (a : ℝ) :
    HasDerivAt (fun b => G.L b x) (G.J (G.L a x)) a := by
  have e : G.J (G.L a x) = (G.sign*G.S a) • x + G.C a • G.J x := by
    rw [coord]
    change (_ + _,G.sign * (_ + _)) =
      (_ * x.1 + _ * x.2,_ * x.2 + _ * (G.sign * x.1))
    ext <;> ring
  rw [e]
  exact ((G.C_deriv a).smul_const x).add ((G.S_deriv a).smul_const (G.J x))

end Flow

def turn (a : ℝ) : GreenLimit.Rotation where
  toLinearEquiv := (FreeKernel.plane.toLinearEquiv.trans (rotation.act a).toLinearEquiv).trans
    FreeKernel.plane.symm.toLinearEquiv
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← GreenLimit.length,← GreenLimit.length]
    change GreenWaves.lengthSq (rotation.L a x.ofLp) = GreenWaves.lengthSq x.ofLp
    simp only [Flow.coord,rotation,GreenWaves.lengthSq]
    linear_combination (x.ofLp.1^2+x.ofLp.2^2) * (Real.sin_sq_add_cos_sq a)

theorem euclidean (a : ℝ) (f : Test) : FreeKernel.pull (turn a) f = rotation.pull a f := rfl

theorem boost_coordinates (a : ℝ) (x : Plane) :
    boost.L a x = (cosh a*x.1+sinh a*x.2,cosh a*x.2+sinh a*x.1) := by
  simp [Flow.coord,boost]

end
end FromAxioms.PlaneAction
