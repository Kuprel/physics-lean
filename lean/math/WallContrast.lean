import math.WallProjection

/-!
# Comparing a detector and its translate

Take two reflections whose composition is a translation. Twice
the difference of the two odd overlaps is the change in the
original overlap. The cost of the reflected detector is unchanged.
-/
namespace Theory.WallContrast
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonPairing WilsonResampling WallProjection

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

def contrast (S : C(X,X)) (f a : C(X,ℂ)) :=
  2 * (moment μ f a - moment μ f (a.comp S)) - moment μ a a

def difference (R : C(X,X)) (f : C(X,ℂ)) := ((1:ℝ)/2) • (f - f.comp R)

omit [CompactSpace X] [IsFiniteMeasure μ] in
theorem move {S : C(X,X)} (u : MeasurePreserving S μ μ) (f a : C(X,ℂ)) :
    moment μ (f.comp S) (a.comp S) = moment μ f a := by
  have j := integral_map (μ := μ) u.measurable.aemeasurable
    (f.continuous.mul a.continuous.star).aestronglyMeasurable
  rw [u.map_eq] at j
  exact congrArg Complex.re j.symm

theorem target {S H : C(X,X)} (u : MeasurePreserving S μ μ)
    (h : ∀ x, H (S x) = x) (f a : C(X,ℂ)) :
    contrast μ S f a = score μ (f - f.comp H) a := by
  have e : (f.comp H).comp S = f := ContinuousMap.ext fun x => congrArg f (h x)
  have w := move μ u (f.comp H) a
  rw [e] at w
  rw [contrast,w,score,pairing,pairing (μ := μ) (f.comp H) a,
    pairing (μ := μ) (f-f.comp H) a,sub_right]

theorem scaled (S : C(X,X)) (f a : C(X,ℂ)) (r : ℝ) :
    contrast μ S f (r • a) =
      2*r * (moment μ f a - moment μ f (a.comp S)) - r^2 * moment μ a a := by
  have e : (r • a).comp S = r • a.comp S := rfl
  simp only [contrast,e,pairing,scale_left,scale_right]
  ring

variable {μ} {R Q S : C(X,X)}

theorem reflected (p : MeasurePreserving R μ μ) (q : MeasurePreserving Q μ μ)
    (u : Function.Involutive R) (v : Function.Involutive Q)
    (h : ∀ x, R (Q x) = S x) (f a : C(X,ℂ)) :
    let b := a.comp R
    contrast μ S f a = 8 * (score μ (difference Q f) ((1/4:ℝ) • b) +
      score μ (difference R f) ((-1/4:ℝ) • b)) := by
  intro b
  have z : b.comp R = a := ContinuousMap.ext fun x => congrArg a (u x)
  have y : b.comp Q = a.comp S := ContinuousMap.ext fun x => congrArg a (h x)
  have m : moment μ b b = moment μ a a := move μ p _ _
  have k {T : C(X,X)} (e : MeasurePreserving T μ μ) (i : Function.Involutive T) :
      moment μ (f.comp T) b = moment μ f (b.comp T) := by
    have j := move μ e (f.comp T) b
    rwa [show (f.comp T).comp T = f from ContinuousMap.ext fun x => congrArg f (i x),
      eq_comm] at j
  have w (T : C(X,X)) (c : ℝ) : score μ (difference T f) (c • b) =
      c * (moment μ f b - moment μ (f.comp T) b) - c^2 * moment μ b b := by
    simp only [score,difference,pairing,scale_left,scale_right,sub_right]
    ring
  rw [contrast,w,w,k p u,k q v,z,y,m]
  ring

theorem either_side (p : MeasurePreserving R μ μ) (q : MeasurePreserving Q μ μ)
    (u : Function.Involutive R) (v : Function.Involutive Q)
    (h : ∀ x, R (Q x) = S x) (f a : C(X,ℂ)) {c : ℝ} (e : c ≤ contrast μ S f a) :
    c/16 ≤ score μ (difference R f) ((-1/4:ℝ) • a.comp R) ∨
    c/16 ≤ score μ (difference Q f) ((1/4:ℝ) • a.comp R) := by
  rw [reflected p q u v h] at e
  by_contra! k
  linarith

end
end Theory.WallContrast
