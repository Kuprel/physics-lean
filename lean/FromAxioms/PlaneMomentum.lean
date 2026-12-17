import FromAxioms.AxisSpectrum
import FromAxioms.PlaneMass
import FromAxioms.TimeSpectrum

/-!
# Joint energy and momentum of the local field

Restrict the joint measure construction to the plane by letting the
two unused translation directions act trivially. The resulting finite
positive measures give all translation matrix elements by polarization.
Their supports lie above the same mass threshold, apart from the origin.
-/
namespace FromAxioms.PlaneMomentum
open MeasureTheory Filter
open BulkDistribution (Plane)
open TranslationAlgebra (Parameter Action axis)
open SpinFrame (Four)
open WightmanDomain (Motion)
open TimeRealization (Space)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht) (M : Space A) (D : Motion M PlanePoincare)

def project (p : Four) : Plane := (p 0,p 1)
def displacement (L : Parameter) : Plane := (-L (Pi.single 0 1),L (Pi.single 1 1))
def dual (u : Plane) : Parameter := u.1 • JointMomentum.coord 0 - u.2 • JointMomentum.coord 1
def pair (u p : Plane) := u.1*p.1-u.2*p.2

theorem eval (u : Plane) (p : Four) : dual u p = pair u (project p) := rfl

theorem line (s : ℝ) (u : Plane) : displacement ((-s) • dual u) = s • u := by
  ext <;> simp [displacement,eval,pair,project]

theorem translate_add (u v : Plane) :
    PlanePoincare.translate (u+v) = PlanePoincare.translate u * PlanePoincare.translate v := by
  apply PlanePoincare.ext
  · change u+v = u+PlaneAction.boost.L 0 v
    rw [PlaneAction.Flow.zero]
  exact (zero_add _).symm

theorem translate_cont : Continuous PlanePoincare.translate :=
  continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)

theorem disp_cont : Continuous displacement :=
  ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1 : Four)).continuous.neg).prodMk
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1 : Four)).continuous

def action : Action M.F where
  U L := D.U (PlanePoincare.translate (displacement L))
  zero x := by
    have z : displacement 0 = 0 := by ext <;> simp [displacement]
    rw [z,show PlanePoincare.translate 0 = 1 from rfl,map_one]
    rfl
  add L K x := by
    have e : displacement (L+K) = displacement L + displacement K := by
      ext <;> simp [displacement,add_comm]
    rw [e,translate_add,map_mul]
    rfl
  strong x := (TimeCovariance.strong A M D x).comp (translate_cont.comp disp_cont)

def observer (a : ℝ) : Plane := (Real.cosh a,Real.sinh a)

theorem flow_ext {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (F G : Stone.Flow X) (e : ∀ s, F.U s = G.U s) : F = G := by
  have h : F.U = G.U := funext e
  cases F
  cases G
  cases h
  rfl

theorem evolution (a : ℝ) :
    axis (action A M D) (dual (observer a)) = TimeGenerators.evolution A M D a := by
  apply flow_ext
  intro s
  change D.U (PlanePoincare.translate (displacement ((-s) • dual (observer a)))) =
    D.U (PlanePoincare.clock a s)
  have e : s • observer a = PlaneAction.boost.L a (s,0) := by
    rw [PlaneAction.boost_coordinates]
    ext <;> simp [observer,mul_comm]
  rw [line,e,PlanePoincare.clock]

theorem in_shell (x : M.F) {p : Four} (h : p ∈ (JointMomentum.law (action A M D) x).support) :
    project p ∈ PlaneMass.shell := by
  apply PlaneMass.massive
  intro a
  have b := AxisSpectrum.reading (action A M D) (dual (observer a)) x h
  unfold TranslationCoordinates.H at b
  rw [evolution] at b
  rcases (TimeSpectrum.massive A M D a).2 _ b with e|⟨r,v,e⟩
  · exact Or.inl (Complex.ofReal_eq_zero.mp e)
  exact Or.inr (v.trans_eq (Complex.ofReal_injective e).symm)

def law (x : M.F) := (JointMomentum.law (action A M D) x).map project

instance finite (x : M.F) : IsFiniteMeasure (law A M D x) := by unfold law; infer_instance

theorem project_cont : Continuous project := (continuous_apply 0).prodMk (continuous_apply 1)

theorem support (x : M.F) : (law A M D x).support ⊆ PlaneMass.shell := by
  apply Measure.support_subset_of_isClosed PlaneMass.closed
  refine (ae_map_iff project_cont.measurable.aemeasurable PlaneMass.closed.measurableSet).mpr ?_
  filter_upwards [Measure.support_mem_ae] with p h using in_shell A M D x h

theorem characteristic (x : M.F) (u : Plane) :
    (∫ p, Complex.exp (-(pair u p:ℂ)*Complex.I) ∂law A M D x) =
      ⟪x,D.U (PlanePoincare.translate u) x⟫_ℂ := by
  have c : Continuous (fun p => Complex.exp (-(pair u p:ℂ)*Complex.I)) := by
    unfold pair
    fun_prop
  rw [law,integral_map project_cont.measurable.aemeasurable c.aestronglyMeasurable]
  have h := JointMomentum.characteristic (action A M D) x ((-(1:ℝ)) • dual u)
  rw [charFunDual_apply] at h
  change _ = ⟪x,D.U (PlanePoincare.translate (displacement ((-(1:ℝ)) • dual u))) x⟫_ℂ at h
  simpa only [line,one_smul,smul_apply,smul_eq_mul,neg_one_mul,
    Complex.ofReal_neg,eval] using h

theorem mass (x : M.F) : (law A M D x).real Set.univ = ‖x‖^2 := by
  have h := characteristic A M D x 0
  rw [show PlanePoincare.translate 0 = 1 from rfl,map_one] at h
  change _ = ⟪x,x⟫_ℂ at h
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa [pair,Measure.real_def,-Complex.ofReal_pow,← Complex.ofReal_pow] using congrArg Complex.re h

end
end FromAxioms.PlaneMomentum
