import FromAxioms.TimeShift
import FromAxioms.PlanePoincare
import FromAxioms.WightmanCovariance

/-!
# Poincaré covariance of all words

Translations along two timelike axes span the plane. Conjugating the
time translations by a single nonzero boost therefore supplies every
spacetime translation. Continuity of the moments yields strong
continuity on any Hilbert realization of the word form.
-/
namespace FromAxioms.TimeCovariance
open Function
open BulkDistribution (Test Plane)
open PlaneAction (boost)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open SchwartzMoves (move)
open Real
open WightmanDomain (Motion)
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

theorem conjugate (a s : ℝ) (f : Test) :
    boost.pull (-a) (move (s,0) (boost.pull a f)) = move (boost.L a (s,0)) f := by
  ext x
  change f (boost.L a (boost.L (-a) x - (s,0))) = f (x-boost.L a (s,0))
  rw [map_sub,← boost.add,add_neg_cancel,boost.zero]

theorem timelike (h : 2*t ≤ UniformClustering.radius) (w : List Test) (a s : ℝ) :
    TimeWords.W A (w.map (move (boost.L a (s,0)))) = TimeWords.W A w := by
  have e := (TimeBoost.words A h ((w.map (boost.pull a)).map (move (s,0))) (-a)).trans
    ((TimeShift.invariant A _ s).trans (TimeBoost.words A h w a))
  simpa only [List.map_map,Function.comp_def,conjugate] using e

theorem move_add (x y : Plane) (f : Test) : move x (move y f) = move (x+y) f := by
  ext z
  change f (z-x-y) = f (z-(x+y))
  rw [sub_sub]

theorem translations (h : 2*t ≤ UniformClustering.radius) (w : List Test) (x : Plane) :
    TimeWords.W A (w.map (move x)) = TimeWords.W A w := by
  let s := x.2 / sinh 1
  let u := x.1 - cosh 1 * s
  have b : sinh 1 ≠ 0 := (sinh_pos_iff.mpr zero_lt_one).ne'
  have j : (u,0) + boost.L 1 (s,0) = x := by
    rw [PlaneAction.boost_coordinates]
    ext
    · simp [u]
    · simp [s,mul_div_cancel₀ _ b]
  have e := (TimeShift.invariant A (w.map (move (boost.L 1 (s,0)))) u).trans
    (timelike A h w 1 s)
  simpa only [List.map_map,Function.comp_def,move_add,j] using e

theorem invariant (h : 2*t ≤ UniformClustering.radius) (g : PlanePoincare) (w : List Test) :
    TimeWords.W A (w.map (g • ·)) = TimeWords.W A w := by
  have a := (translations A h (w.map (boost.pull (-g.angle))) g.shift).trans
    (TimeBoost.words A h w (-g.angle))
  rw [List.map_map] at a
  exact a

theorem families {X : Type} [TopologicalSpace X] (l : List C(X,Test)) :
    Continuous (fun x : X => TimeWords.W A (l.map (fun a => a x))) := by
  have b : Continuous (fun x : X => fun i : Fin l.length => l.get i x) :=
    continuous_pi fun i => (l.get i).continuous
  have e (x : X) : l.map (fun a => a x) = List.ofFn (fun i => l.get i x) := by
    simpa only [List.ofFn_get,Function.comp_def] using
      List.map_ofFn (f := l.get) (g := fun a => a x)
  simp_rw [e]
  exact (TimeWords.continuous A l.length).comp b

theorem coefficient (l r : List Test) :
    Continuous (fun g : PlanePoincare => TimeWords.W A (l ++ r.map (g • ·))) := by
  let orbit (f : Test) : C(PlanePoincare,Test) := ⟨_,PlanePoincare.test_cont f⟩
  simpa [List.map_map,Function.comp_def,orbit] using
    families A (l.map (ContinuousMap.const PlanePoincare) ++ r.map orbit)

variable (M : GramCompletion.Model (TimeWords.moments A).core)

def motion (h : 2*t ≤ UniformClustering.radius) : Motion M PlanePoincare :=
  (WightmanDomain.unitary M (G := PlanePoincare) (invariant A h)).some

theorem strong (D : Motion M PlanePoincare) (x : M.F) :
    Continuous (fun g => D.U g x) :=
  D.strong_continuity (coefficient A) x

end
end FromAxioms.TimeCovariance
