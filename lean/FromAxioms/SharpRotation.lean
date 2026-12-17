import FromAxioms.SharpIntegration
import FromAxioms.SharpEuclidean

/-!
# The rotation identity with one localized slot

Hold the other sharp fields fixed. At ordered times the rotational
variation is the average of a continuous expression in the analytic
moments and their time derivatives. This removes the potentially
singular derivative of the shrinking bump.
-/
namespace FromAxioms.SharpRotation
open Filter Topology MeasureTheory Function Complex
open SmearFourth (Weak)
open ScalarTransfer (Model)
open BulkDistribution (Test Φ)
open BulkState (state)
open PlaneWard (X)
open SliceSmooth (time space)
open SliceMaps (restrict)
open SliceSections (insert)
open SharpEuclidean (others one_slot)
open SharpAnalytic (M D tube)
open FiniteTube (axis)
open SectionDecay (Times Profiles)
open SliceApprox (ρ)
open SharpBump (probe)
noncomputable section
variable {k : ℕ} {t r : ℝ} {ht : Weak t} (A : Model ht)

def K (i : Fin k) (f : Test) (s : Times k) (g : Profiles k) :=
  I * D A i (axis s) (update g i (restrict (s i) (X f))) -
    (s i : ℂ) * M A (axis s) (update g i (restrict (s i) (space f)))

theorem axis_cont : Continuous (axis : Times k → TimeGaps.Points k) := by
  apply continuous_pi
  intro i
  unfold axis
  fun_prop

theorem continuous {s : Times k} (h : axis s ∈ tube k) (g : Profiles k) (i : Fin k) (f : Test) :
    ContinuousAt (uncurry (K A i f)) (s,g) := by
  have u (a : Test) : Continuous (fun v : Times k × Profiles k =>
      (axis v.1,update v.2 i (restrict (v.1 i) a))) :=
    (axis_cont.comp continuous_fst).prodMk (continuous_snd.update i
      ((SliceSmooth.continuous a).comp ((continuous_apply i).comp continuous_fst)))
  let v (a : Test) (x : Times k × Profiles k) :=
    (axis x.1,update x.2 i (restrict (x.1 i) a))
  have d := (SharpAnalytic.joint_D A h i _).comp (x := (s,g)) (f := v (X f)) (u _).continuousAt
  have m := (SharpAnalytic.joint A h _).comp (x := (s,g)) (f := v (space f)) (u _).continuousAt
  have t : Continuous (fun x : Times k × Profiles k => (x.1 i : ℂ)) :=
    continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
  exact (continuousAt_const.mul d).sub (t.continuousAt.mul m)

variable (s : Times k) (g : Profiles k) (i : Fin k) (f : Test)

def L (u : ℝ) := M A (axis (update s i u)) (update g i (restrict u (X f)))

def J (ht : Weak t) (p : ℝ) (hr : 0 < r) (u : ℝ) :=
  (state ht (insert ht (probe f p hr) u * others ht s g i) : ℂ)

theorem derivative {u : ℝ} (h : axis (update s i u) ∈ tube k) :
    HasDerivAt (L A s g i f)
      (-I * D A i (axis (update s i u)) (update g i (restrict u (X f))) +
      M A (axis (update s i u)) (update g i (restrict u (time (X f))))) u := by
  have e : L A s g i f = fun x =>
      M A (SharpAnalytic.slide (axis (update s i u)) i (-I) u x)
        (update g i (restrict x (X f))) := by
    funext x
    rw [L,SharpEuclidean.axis_change s i u x]
  rw [e]
  exact SharpAnalytic.moving A h g i (-I) (SliceSmooth.smooth _ _)

theorem product (p : ℝ) (hr : 0 < r) {u : ℝ} (h : axis (update s i u) ∈ tube k) :
    HasDerivAt (fun x => ρ p hr x • L A s g i f x)
      (J s g i f ht p hr u - ρ p hr u • K A i f (update s i u) g) u := by
  have a := (SharpBump.deriv_at p hr u).smul (derivative A s g i f h)
  refine a.congr_deriv ?_
  have e (b : Test) :
      M A (axis (update s i u)) (update g i (restrict u b)) =
      ↑(state ht (insert ht b u * others ht s g i)) :=
    one_slot A h g _
  rw [K,L,update_self,J,SharpBump.split,add_mul,smul_mul_assoc,smul_mul_assoc,
    sub_mul,smul_mul_assoc,map_add,map_smul,map_smul,map_sub,map_smul]
  simp only [e,smul_eq_mul,Complex.real_smul,ofReal_mul,ofReal_add,ofReal_sub]
  ring

theorem estimate {p : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (a : ∀ u ∈ Set.Icc p (p+r), axis (update s i u) ∈ tube k)
    {z : ℂ} {ε : ℝ}
    (b : ∀ u ∈ Set.Icc p (p+r), ‖K A i f (update s i u) g - z‖ ≤ ε) :
    ‖(state ht (Φ ht (probe f p hr) * others ht s g i) : ℂ) - z‖ ≤ ε := by
  have h := SharpBump.compact f hp hr
  rw [SliceIntegral.integral ht _ h,← integral_complex_ofReal]
  refine SharpIntegration.estimate (J := J s g i f ht p hr) (L := L A s g i f)
    (K := fun u => K A i f (update s i u) g) hr
    (SliceIntegral.integrable ht _ h).ofReal ?_ ?_
    (fun u hu => product A s g i f p hr (a u hu)) b
  · intro u hu
    rw [J,SliceSections.zero ht _ _ (SharpBump.zero f p hr hu),zero_mul,map_zero,ofReal_zero]
  intro u hu
  exact (continuous A (a u hu) g i f).comp (x := u) (f := fun x => (update s i x,g))
    (((continuous_const.update i continuous_id).prodMk continuous_const).continuousAt)

end
end FromAxioms.SharpRotation
