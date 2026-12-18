import CheckAverage

/-!
# The actual transferred single insertion as a conditional mean

The marked density and the unmarked weight use the very same Wilson
history. The identity is pointwise in every blocked configuration.
It includes the scaling factor in the native convention and works for
both real and imaginary parts.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

variable {C : YM.Family G} (h : C.Makes) (N p : ℕ) {d : ℕ}
  (v : C.label d) (L : ℂ →L[ℝ] ℝ)

def localRead (o : YM.Lattice.Site (C.side N p)) : C(Config G (C.side N p),ℝ) :=
  ⟨fun U => L (C.O N p v o U),L.continuous.comp (C.continuousO N p d v o)⟩

def marker (m : ℕ) :=
  let D := C.factory d N p
  (D.entries m (D.terminal.symm v)).density 0 (C.localSection d) (C.path.rep N p m)

variable {m : ℕ}

theorem top_marker (a : C.ref d ≤ N) (U : Config G (C.side N p)) :
    L (marker N p v N U) =
      (C.S.a N)^d * (weight h.wilson N p N le_rfl U * localRead N p v L 0 U) := by
  unfold marker
  rw [(h.calibrated d N p a).encode]
  let w := (C.path.rep N p N).eval U
  let z := C.O N p v 0 U
  change L (((C.S.a N : ℂ)^d) * w * z) = (C.S.a N)^d * (w * L z)
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.real_smul,map_smul,
    smul_eq_mul,mul_assoc]

theorem push_linear (L : ℂ →L[ℝ] ℝ) {β : ℝ} (j : T.IsKernel β G)
    {F : Config G f → ℂ} (a : Integrable F (YM.Wilson.prior G f)) (V) :
    L (T.push β F V) = T.push β (fun U => L (F U)) V := by
  unfold StepData.push
  rw [← L.integral_comp_comm (StepData.push_slice j V F a)]
  simp only [map_smul]

theorem push_scale (β r : ℝ) (F : Config G f → ℝ) (V) :
    T.push β (fun U => r * F U) V = r * T.push β F V := by
  simp only [StepData.push,smul_eq_mul,mul_left_comm _ r,integral_const_mul]

include h in
theorem marker_step (a : C.ref d ≤ m) (b : m < N) (V : Config G (C.side m p)) :
    L (marker N p v m V) =
      (↑(C.S.block m).val : ℝ)^d * (C.path.levels.clock.op m p).push
        (C.path.β N p (m+1)) (fun U => L (marker N p v (m+1) U)) V := by
  have e := h.calibrated d N p (a.trans b.le)
  let F := marker N p v (m+1)
  let l : ℝ := (C.S.block m).val
  let T := C.path.levels.clock.op m p
  let β := C.path.β N p (m+1)
  have i : Integrable F (YM.Wilson.prior G (C.side (m+1) p)) :=
    YM.Source.TransferData.density_int h.wilson e _ _ (a.trans m.le_succ) b
  have t : marker N p v m V = ((l:ℂ)^d) * T.push β F V := by
    simpa only [marker,l,Complex.ofReal_natCast,Pi.smul_apply,smul_eq_mul] using!
      congrFun (e.unnormalized m a b ((C.factory d N p).terminal.symm v)) V
  rw [t,← Complex.ofReal_pow,← Complex.real_smul,map_smul,
    push_linear _ _ (C.path.levels.transition_mass ..) i,smul_eq_mul]

theorem marker_identity (a : C.ref d ≤ m) (b : m ≤ N) (U : Config G (C.side m p)) :
    L (marker N p v m U) =
      (C.S.a m)^d * (weight h.wilson N p m b U *
        (coarse h.wilson N p m b).op (localRead N p v L 0) U) := by
  induction b using Nat.decreasingInduction with
  | self =>
    rw [coarse_top]
    exact top_marker h N p v L a U
  | of_succ m j ih =>
    rw [marker_step h N p v L a j,coarse_step h.wilson N p m j,weighted]
    let F := weight h.wilson N p (m+1) j *
      (coarse h.wilson N p (m+1) j).op (localRead N p v L 0)
    have e : (fun x => L (marker N p v (m+1) x)) = fun x => (C.S.a (m+1))^d * F x :=
      funext fun x => ih (a.trans m.le_succ) x
    rw [e,push_scale,← mul_assoc,← mul_pow,C.S.a_step,mul_div_cancel₀]
    exact_mod_cast (C.S.block m).property.ne'

theorem marker_quotient (a : C.ref d ≤ m) (b : m ≤ N) (U : Config G (C.side m p)) :
    (coarse h.wilson N p m b).op (localRead N p v L 0) U =
      L (marker N p v m U) / ((C.S.a m)^d * weight h.wilson N p m b U) := by
  have z := mul_pos (pow_pos (C.S.a_pos m) d) (weight_pos h.wilson N p m b U)
  rw [eq_div_iff z.ne',marker_identity h N p v L a b]
  ring

/-- The normalized mark is continuous, even with the masks and the
forced terms in its defining expression. -/
def transferred (a : C.ref d ≤ m) (b : m ≤ N) : C(Config G (C.side m p),ℝ) :=
  ⟨fun U => L (marker N p v m U) / ((C.S.a m)^d * weight h.wilson N p m b U),by
    simp_rw [← marker_quotient h N p v L a b]
    exact ContinuousMap.continuous _⟩

theorem marked_split (a : C.ref d ≤ m) (b : m ≤ N) (F : C(Config G (C.side N p),ℝ)) :
    (state h.wilson N p N le_rfl).variance.pair (localRead N p v L 0) F =
      (state h.wilson N p m b).variance.pair (transferred h N p v L a b)
        ((coarse h.wilson N p m b).op F) +
      ∑ i ∈ Finset.Ico m N, residue h.wilson N p (localRead N p v L 0) F i := by
  have e : (coarse h.wilson N p m b).op (localRead N p v L 0) = transferred h N p v L a b :=
    ContinuousMap.ext (marker_quotient h N p v L a b)
  rw [← e,covariance_split h.wilson N p m b]

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.marker_identity
#print axioms WilsonPublicCheck.Blocking.marker_quotient
#print axioms WilsonPublicCheck.Blocking.marked_split
