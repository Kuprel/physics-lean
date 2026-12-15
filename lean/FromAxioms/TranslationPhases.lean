import FromAxioms.CentralPhases
import FromAxioms.SpinAffine

/-!
# Commuting lifts of the spacetime translations

A projective translation group alone could have a central commutator.
Rotations by π fix one direction and reverse the other for all pairs
of distinct coordinate axes. On individual axes continuity suffices.
An invertible difference of a Lorentz transformation and the identity
then gives an explicit continuous homomorphic lift.
-/
namespace FromAxioms.TranslationPhases

open SpinFrame SpinElementary SpinAffine CentralPhases
open scoped commutatorElement
noncomputable section

variable {U Q : Type*} [Group U] [Group Q] [TopologicalSpace U] [TopologicalSpace Q]

structure Action (D : Extension U Q) where
  S : Spinor →* U
  T : Four → Q
  cont : Continuous T
  add : ∀ v w, T (v+w) = T v * T w
  cov : ∀ a v, D.π (S a) * T v * (D.π (S a))⁻¹ = T (change a v)

namespace Action

variable {D : Extension U Q} (A : Action D)

theorem commute (v w : Four) : Commute (A.T v) (A.T w) := by
  show A.T v * A.T w = A.T w * A.T v
  rw [← A.add, ← A.add, add_comm]

def pair (v w : Four) := D.comm (A.T v) (A.T w)

theorem first (u v w : Four) : A.pair (u+v) w = A.pair v w * A.pair u w := by
  rw [pair, A.add, D.mul_left _ _ _ (A.commute v w)]
  rfl

theorem second (u v w : Four) : A.pair u (v+w) = A.pair u v * A.pair u w := by
  rw [pair, A.add, D.mul_right _ _ _ (A.commute u w)]
  rfl

theorem reverse {v w : Four} (h : A.pair v w = 1) : A.pair w v = 1 := by
  rw [pair, ← D.flip, ← pair, h, inv_one]

theorem rotate (g : Spinor) (v w : Four) :
    A.pair (change g v) (change g w) = A.pair v w := by
  rw [pair, ← A.cov, ← A.cov, D.invariant (A.commute v w)]
  rfl

theorem opposite {v w : Four} (a : Spinor) (hv : change a v = v) (hw : change a w = -w) :
    A.pair v w = 1 := by
  let z := (1/2 : ℝ) • w
  have he : z + z = w := by unfold z; rw [← add_smul]; norm_num
  have hz : change a z = -z := by rw [show z = (1/2 : ℝ) • w from rfl, map_smul, hw, smul_neg]
  have h := A.rotate a v z
  rw [hv,hz] at h
  have h0 : A.pair v 0 = 1 := by
    have et : A.T 0 = 1 := by
      apply mul_right_cancel (b := A.T 0)
      rw [← A.add, zero_add, one_mul]
    rw [pair, et, D.comm_one]
  rw [← he, A.second, ← h]
  have hh := A.second v (-z) z
  rw [neg_add_cancel, h0, ← h] at hh
  exact hh.symm

variable [IsTopologicalGroup U] [T2Space U]

theorem collinear (v : Four) (r s : ℝ) : A.pair (r • v) (s • v) = 1 :=
  D.line (fun t : ℝ => A.T (t • v)) (A.cont.comp (by fun_prop))
    (fun a b => by rw [add_smul, A.add]) r s

theorem all (v w : Four) : A.pair v w = 1 := by
  let t := time 1
  let z := axis 1
  let x := plane 1
  let y := plane Complex.I
  have tr : change rot t = t := by rw [rot_action]; simp [t,time]
  have ts : change swap t = t := by rw [swap_action]; simp [t,time]
  have zr : change rot z = z := by rw [rot_action]; simp [z,axis]
  have zs : change swap z = -z := by
    rw [swap_action]; ext i; fin_cases i <;> simp [z,axis]
  have xr : change rot x = -x := by
    rw [rot_action]; ext i; fin_cases i <;> simp [x,plane]
  have xs : change swap x = -x := by
    rw [swap_action]; ext i; fin_cases i <;> simp [x,plane]
  have yr : change rot y = -y := by
    rw [rot_action]; ext i; fin_cases i <;> simp [y,plane]
  have ys : change swap y = y := by rw [swap_action]; simp [y,plane]
  have op {a : Spinor} {u v : Four} (hu : change a u = u) (hv : change a v = -v)
      (r s : ℝ) : A.pair (r • u) (s • v) = 1 :=
    A.opposite a (by rw [map_smul,hu]) (by rw [map_smul,hv,smul_neg])
  have decomp (b : Four) : b = b 0 • t + b 3 • z + b 1 • x + b 2 • y := by
    ext i; fin_cases i <;> simp [t,z,x,y,time,axis,plane]
  rw [decomp v, decomp w]
  simp only [first, second, A.collinear, op ts zs, op tr xr, op tr yr, op zr xr,
    op zr yr, op ys xs, A.reverse (op ts zs _ _), A.reverse (op tr xr _ _),
    A.reverse (op tr yr _ _), A.reverse (op zr xr _ _), A.reverse (op zr yr _ _),
    A.reverse (op ys xs _ _), one_mul]

/-- The unique representative of a translation obtained as a commutator
with the fixed boost and half turn. -/
def lift (v : Four) := D.comm (D.π (A.S boost)) (A.T (pre v))

omit [T2Space U] in
theorem continuous_lift : Continuous A.lift :=
  D.continuous_comm.comp (continuous_const.prodMk (A.cont.comp continuous_pre))

omit [IsTopologicalGroup U] [T2Space U] in
theorem project (v : Four) : D.π (A.lift v) = A.T v := by
  rw [lift, D.project_comm, commutatorElement_def, A.cov, mul_inv_eq_iff_eq_mul, ← A.add,
    sub_eq_iff_eq_add.mp (pre_right v)]

theorem add_lift (v w : Four) : A.lift (v+w) = A.lift v * A.lift w := by
  let f := D.rep (A.T (pre v))
  let g := D.rep (A.T (pre w))
  have fv : D.π f = A.T (pre v) := D.project _
  have gw : D.π g = A.T (pre w) := D.project _
  have h : D.comm (A.T (pre v)) (A.T w) = 1 := A.all _ _
  rw [D.comm_eq fv (A.project w), commutatorElement_eq_one_iff_mul_comm] at h
  have hp : D.π (f*g) = A.T (pre (v+w)) := by rw [map_mul,fv,gw,pre_add,A.add]
  rw [lift, D.comm_eq rfl hp, commutatorElement_mul_right_eq_mul_conj,
    ← D.comm_eq (show D.π (A.S boost) = D.π (A.S boost) from rfl) fv,
    ← D.comm_eq (show D.π (A.S boost) = D.π (A.S boost) from rfl) gw]
  change A.lift v * f * A.lift w * f⁻¹ = _
  rw [mul_assoc (A.lift v) f, h]
  group

end Action

end
end FromAxioms.TranslationPhases
