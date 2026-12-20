import math.ThermalStress
import math.ThermalGravity
import math.AdSConstantStress

/-!
# From evolving boundary packets to a periodic Einstein metric

The observations are local quantum stresses at angle x and time t,
with the opposite chirality at −x. Use the charge units of the BTZ
dictionary. Uniqueness is within the periodic subleading Bondi class.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Real AdSCylinder
open scoped ContDiff

abbrev Record := ℝ → ℝ → ℝ × ℝ

variable {d e : ℕ} {L : ℝ}

def observation (L G z w : ℝ) (a : Vector d) (b : Vector e) : Record :=
  fun t x => (4*G/L * stress w (evolve w t b) x, 4*G/L * stress z (evolve z t a) (-x))

def reads (s : Global L) (R : Record) :=
  ∀ t x, let T := stressTensor s (Circle.exp x,t)
         (T 0 0 + T 0 1,T 0 0 - T 0 1) = R t x

theorem characteristic (hL : L ≠ 0) (s : Global L) (t x : ℝ) :
    let F := (correspondenceOnCylinder hL s).val
    let T := stressTensor s (Circle.exp x,t)
    (T 0 0 + T 0 1,T 0 0 - T 0 1) = (F.1.val (t+x),F.2.val (t-x)) := by
  obtain ⟨u,v⟩ := waves hL s t 0 x
  exact Prod.ext u v

theorem measured_law (hL : L ≠ 0) {s : Global L} {R : Record} (h : reads s R)
    (t x : ℝ) :
    R t x = ((R 0 (t+x)).1,(R 0 (x-t)).2) := by
  rw [← h,← h,← h,characteristic hL,characteristic hL,characteristic hL]
  simp only [zero_add,zero_sub,neg_sub]

theorem unique (hL : L ≠ 0) {s u : Global L} {R : Record}
    (a : reads s R) (b : reads u R) : s = u := by
  apply (correspondenceOnCylinder hL).injective
  have h (t : ℝ) := (characteristic hL s t 0).symm.trans
    ((a t 0).trans ((b t 0).symm.trans (characteristic hL u t 0)))
  simp only [add_zero,sub_zero,Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (Subtype.ext (funext fun t => (h t).1))
    (Subtype.ext (funext fun t => (h t).2)))

def profiles (L G z w : ℝ) (a : Vector d) (b : Vector e) : Profiles :=
  ⟨(⟨fun x => 4*G/L * stress w b x,contDiff_const.mul (smooth w b)⟩,
    ⟨fun x => 4*G/L * stress z a x,contDiff_const.mul (smooth z a)⟩),
    fun x => congrArg (4*G/L * ·) (periodic w b x),
    fun x => congrArg (4*G/L * ·) (periodic z a x)⟩

def solution (hL : L ≠ 0) (G z w : ℝ) (a : Vector d) (b : Vector e) : Global L :=
  (correspondenceOnCylinder hL).symm (profiles L G z w a b)

theorem realizes (hL : L ≠ 0) (G z w : ℝ) (a : Vector d) (b : Vector e) :
    reads (solution hL G z w a b) (observation L G z w a b) := by
  intro t x
  refine (characteristic hL (solution hL G z w a b) t x).trans ?_
  rw [solution,Equiv.apply_symm_apply]
  simp only [profiles,observation,transport,sub_eq_add_neg]

theorem reconstruct (hL : L ≠ 0) (G z w : ℝ) (a : Vector d) (b : Vector e) :
    ∃! s : Global L, reads s (observation L G z w a b) := by
  exact ⟨_,realizes hL G z w a b,fun _ h => unique hL h (realizes hL G z w a b)⟩

theorem coefficients_eq (hL : L ≠ 0) {s : Global L} {R : Record} (h : reads s R)
    (t q x : ℝ) :
    coefficients s (Circle.exp x,t,q) =
      (((R t x).1+(R t x).2)/2,((R t x).1-(R t x).2)/2) := by
  rw [← h t x,characteristic hL]
  obtain ⟨a,b⟩ := waves hL s t q x
  apply Prod.ext <;> dsimp only <;> linarith

/-- A formula on the angular cover using only the observed stress,
the radial coordinate q, and the chosen length unit L. -/
def metric (L : ℝ) (R : Record) (t q x : ℝ) :=
  AdSGravity.bulk (exp q) (((R t x).1+(R t x).2)/2) (((R t x).1-(R t x).2)/2) L

theorem metric_eq (hL : L ≠ 0) {s : Global L} {R : Record} (h : reads s R)
    (t q x : ℝ) :
    metric L R t q x = metricTensor s (Circle.exp x,t,q) := by
  rw [metricTensor,coefficients_eq hL h]
  rfl

theorem dynamics (hL : L ≠ 0) (G z w : ℝ) (a : Vector d) (b : Vector e) :
    let s := solution hL G z w a b
    (∀ t q x, metric L (observation L G z w a b) t q x = metricTensor s (Circle.exp x,t,q)) ∧
    AdSGravity.Vacuum BTZ.radius BTZ.reciprocal s.val.val.1 s.val.val.2 AdSBoundary.D L ∧
    (∀ i j, ContDiff ℝ ∞ (fun p : Cover => metricTensor s (AngularCover.project p) i j)) := by
  exact ⟨metric_eq hL (realizes hL G z w a b),field_equation _,smooth_metric _⟩

end
end Theory.ThermalCircle.Wave
