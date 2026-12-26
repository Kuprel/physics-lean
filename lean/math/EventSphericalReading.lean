import math.EventSphericalTransport
import math.EventClockPrediction

/-!
# Reading a tangent line to the unknown lapse

The first ordinate a is the squared rotation rate. Adding the trace
of the force to the in-plane combination recovers the vertical tide,
including in a non-vacuum profile. Thus a single untimed table gives
the slope a and intercept q of a tangent in squared radius.
-/

namespace Theory.EventGeometry.Spherical
noncomputable section
open Matrix Orbital JacobiEvolution.Coupled Full Orbital.Solver
open scoped Matrix.Norms.Operator

def slope (p : Snapshot) := small (omega p)
def upright (p : Snapshot) := large (omega p) (force p) + (force p).trace
def intercept (p : Snapshot) := slope p / upright p

def Seen (p : Snapshot) (S : Site) (t : ℝ) :=
  ∃ Q : Mat, Q*Qᵀ = 1 ∧ p = Full.sample (S.experiment Q) t

namespace Site
variable (S : Site) (Q : Mat)

theorem rigid : Rigid S.tides := by
  apply simple_rigid
  intro i j
  obtain ⟨a,b⟩ := S.ordering
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem usable (o : Q*Qᵀ = 1) :
    ∀ᶠ t in nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ), Good (Full.sample (S.experiment Q) t) := by
  apply good_near
  change Rigid (S.matrix Q 0)
  rw [matrix,rotate_zero,one_mul]
  exact S.rigid.rotate _ o

theorem small_eq : small S.generator = S.a := by
  simp [small,generator,Matrix.trace,diag,Fin.sum_univ_three,Matrix.mul_apply]
  linarith [S.spin_sq]

theorem large_eq : large S.generator S.tides = -(S.radial+S.a) := by
  rw [large,S.small_eq,div_eq_iff S.ha.ne']
  simp [generator,Matrix.trace,diag,Fin.sum_univ_three,Matrix.mul_apply,tides]
  linear_combination -(S.radial+S.a)*S.spin_sq

theorem upright_eq : large S.generator S.tides + S.tides.trace = S.vertical := by
  rw [S.large_eq]
  simp [tides,Matrix.trace,diag,Fin.sum_univ_three]
  ring

end Site

namespace Seen
variable {p : Snapshot} {S : Site} {t : ℝ}

theorem recovered {Q : Mat} (g : Good p) (o : Q*Qᵀ = 1)
    (e : p = Full.sample (S.experiment Q) t) :
    omega p = basis Q S.generator ∧ force p = basis Q S.tides := by
  subst p
  have w := Full.solution (t := t) (S.rotating Q o) (S.rotation_skew Q)
  refine ⟨solve_eq g w,?_⟩
  have k : omega (Full.sample (S.experiment Q) t) = Full.spin (Full.sample (S.experiment Q) t) :=
    (solve_eq g w).trans (g.spin_eq w).symm
  rw [Solver.force,k]
  change Full.initialForce _ = _
  rw [(Full.recover (S.rotating Q o) (S.rotation_skew Q) g).2]
  change S.matrix Q 0 = _
  rw [Site.matrix,Site.rotate_zero,one_mul]; rfl

theorem line (d : Seen p S t) (g : Good p) :
    slope p = S.a ∧ upright p = S.vertical ∧ intercept p = S.q := by
  obtain ⟨Q,o,e⟩ := d
  obtain ⟨w,k⟩ := recovered g o e
  have a : slope p = S.a := by rw [slope,w,small_change o,S.small_eq]
  have b : upright p = S.vertical := by
    rw [upright,w,k,large_change o,change_trace o,S.upright_eq]
  refine ⟨a,b,?_⟩
  rw [intercept,a,b,Site.vertical,div_div_eq_mul_div,mul_div_cancel_left₀ _ S.ha.ne']

end Seen
end
end Theory.EventGeometry.Spherical
