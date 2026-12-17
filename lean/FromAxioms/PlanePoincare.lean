import FromAxioms.PlaneAction
import FromAxioms.SchwartzMoves

/-!
# The connected Poincaré group of the plane

Use translation and rapidity as global coordinates. A scalar test
transforms by pullback along the inverse affine transformation.
-/
namespace FromAxioms
open BulkDistribution (Plane Test)
open PlaneAction (boost)
open SchwartzMoves (move)
open Real
noncomputable section

@[ext] structure PlanePoincare where
  shift : Plane
  angle : ℝ

namespace PlanePoincare

instance : Group PlanePoincare where
  one := ⟨0,0⟩
  mul g h := ⟨g.shift + boost.L g.angle h.shift,g.angle+h.angle⟩
  inv g := ⟨-boost.L (-g.angle) g.shift,-g.angle⟩
  one_mul g := by
    refine PlanePoincare.ext ?_ (zero_add g.angle)
    change 0 + boost.L 0 g.shift = _
    rw [zero_add,boost.zero]
  mul_one g := by
    refine PlanePoincare.ext ?_ (add_zero g.angle)
    change g.shift + boost.L g.angle 0 = _
    rw [map_zero,add_zero]
  mul_assoc g h k := by
    refine PlanePoincare.ext ?_ (add_assoc _ _ _)
    change (g.shift + boost.L g.angle h.shift) + boost.L (g.angle+h.angle) k.shift =
      g.shift + boost.L g.angle (h.shift + boost.L h.angle k.shift)
    rw [boost.add,map_add,add_assoc]
  inv_mul_cancel g := PlanePoincare.ext (neg_add_cancel (boost.L (-g.angle) g.shift))
    (neg_add_cancel g.angle)

def event (g : PlanePoincare) (x : Plane) := g.shift + boost.L g.angle x

theorem event_mul (g h : PlanePoincare) (x : Plane) : (g*h).event x = g.event (h.event x) := by
  change g.shift + boost.L g.angle h.shift + boost.L (g.angle+h.angle) x =
    g.shift + boost.L g.angle (h.shift + boost.L h.angle x)
  rw [boost.add,map_add,add_assoc]

theorem event_one (x : Plane) : (1 : PlanePoincare).event x = x := by
  change 0 + boost.L 0 x = _
  rw [zero_add,boost.zero]

theorem event_inv (g : PlanePoincare) (x : Plane) :
    (g⁻¹).event x = boost.L (-g.angle) (x-g.shift) := by
  change -boost.L (-g.angle) g.shift + boost.L (-g.angle) x = _
  rw [map_sub,sub_eq_add_neg,add_comm]

def interval (x : Plane) := x.1^2-x.2^2

theorem isometry (g : PlanePoincare) (x y : Plane) :
    interval (g.event x - g.event y) = interval (x-y) := by
  rw [event,event,add_sub_add_left_eq_sub,← map_sub,PlaneAction.boost_coordinates]
  simp only [interval]
  linear_combination ((x-y).1^2-(x-y).2^2) * cosh_sq_sub_sinh_sq g.angle

instance : TopologicalSpace PlanePoincare :=
  TopologicalSpace.induced (fun g => (g.shift,g.angle)) inferInstance

def coords : PlanePoincare ≃ₜ Plane × ℝ where
  toFun g := (g.shift,g.angle)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space PlanePoincare := coords.isEmbedding.t2Space

theorem shift_cont : Continuous shift := continuous_fst.comp coords.continuous
theorem angle_cont : Continuous angle := continuous_snd.comp coords.continuous

instance : IsTopologicalGroup PlanePoincare where
  continuous_mul := continuous_induced_rng.mpr
    (((shift_cont.comp continuous_fst).add
      ((boost.L_cont.comp (angle_cont.comp continuous_fst)).clm_apply
        (shift_cont.comp continuous_snd))).prodMk
      ((angle_cont.comp continuous_fst).add (angle_cont.comp continuous_snd)))
  continuous_inv := continuous_induced_rng.mpr
    (((boost.L_cont.comp angle_cont.neg).clm_apply shift_cont).neg.prodMk angle_cont.neg)

def pull (g : PlanePoincare) (f : Test) := move g.shift (boost.pull (-g.angle) f)

theorem read (g : PlanePoincare) (f : Test) (x : Plane) : pull g f x = f ((g⁻¹).event x) := by
  rw [event_inv]
  rfl

instance : MulAction PlanePoincare Test where
  smul := pull
  one_smul f := by
    ext z
    change pull 1 f z = f z
    rw [read,inv_one,event_one]
  mul_smul g h f := by
    ext z
    change pull (g*h) f z = pull g (pull h f) z
    rw [read,read,read,mul_inv_rev,event_mul]

theorem test_cont (f : Test) : Continuous (fun g : PlanePoincare => g • f) :=
  SchwartzMoves.joint.comp (shift_cont.prodMk ((boost.continuous f).comp angle_cont.neg))

def translate (x : Plane) : PlanePoincare := ⟨x,0⟩
def turn (a : ℝ) : PlanePoincare := ⟨0,a⟩
def clock (a s : ℝ) := translate (boost.L a (s,0))

theorem translate_test (x : Plane) (f : Test) : translate x • f = move x f := by
  change move x (boost.pull (-0) f) = _
  rw [neg_zero,boost.pull_zero]

theorem clock_cont (a : ℝ) : Continuous (clock a) :=
  continuous_induced_rng.mpr (((boost.L a).continuous.comp
    (continuous_id.prodMk continuous_const)).prodMk continuous_const)

theorem clock_add (a s t : ℝ) : clock a (s+t) = clock a s * clock a t := by
  apply PlanePoincare.ext
  · change boost.L a (s+t,0) = boost.L a (s,0) + boost.L 0 (boost.L a (t,0))
    rw [boost.zero,← map_add]
    simp
  exact (zero_add _).symm

theorem clock_zero (a : ℝ) : clock a 0 = 1 := by
  apply PlanePoincare.ext
  · exact map_zero (boost.L a)
  rfl

theorem conjugate (a s : ℝ) :
    turn (-a) * clock a s = clock 0 s * turn (-a) := by
  apply PlanePoincare.ext
  · change 0 + boost.L (-a) (boost.L a (s,0)) = boost.L 0 (s,0) + boost.L 0 0
    rw [← boost.add,neg_add_cancel,map_zero,zero_add,add_zero]
  exact add_comm _ _

theorem proper_time {u : Plane} (p : 0 < u.1) (h : interval u = 1) :
    ∃ a, ∀ s : ℝ, clock a s = translate (s • u) := by
  have e : (u.1+u.2)*(u.1-u.2) = 1 := by rw [← h,interval]; ring
  have d : 0 < u.1+u.2 := by
    by_contra! k
    nlinarith [mul_nonpos_of_nonpos_of_nonneg k (by linarith : 0 ≤ u.1-u.2)]
  let a := log (u.1+u.2)
  have b : exp a = u.1+u.2 := exp_log d
  have q : exp (-a) = u.1-u.2 := by
    rw [exp_neg,b,inv_eq_of_mul_eq_one_right e]
  refine ⟨a,fun s => congrArg translate ?_⟩
  rw [PlaneAction.boost_coordinates,cosh_eq,sinh_eq,b,q]
  ext <;> simp <;> ring

end PlanePoincare
end
end FromAxioms
