import math.SchwingerSpatial
import physics.SchwingerClock

/-!
# Spatial translations on the reconstructed scalar Hilbert space

First pass simultaneous translations through the reflection form on
joint tests. A spatial displacement commutes with the reflection.
The induced isometries are strongly continuous on the whole space.
-/
namespace Theory.SchwingerSpatial
open Filter Topology Finset
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerBlocks (pair Fits W δ small dpos wpos)
open SchwingerApprox (Sums Local)
open SchwingerFunctions (value)
open SchwingerShift (pull move source push)
open SchwingerSpace (space test Index insertTest total flow)
open SchwingerPositive (norm_flip)
open PlaneReflection (θ)
open BulkDistribution (Plane)
open scoped InnerProductSpace
noncomputable section
variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

include ht hs in
theorem invariant (r : ℝ) (P : Joint k) (Q : Joint l) :
    value t (pair (move (0,r) P) (move (0,r) Q) θ 0) = value t (pair P Q θ 0) := by
  obtain ⟨f,u,v,a⟩ := fit_both P (0,r)
  obtain ⟨g,w,z,b⟩ := fit_both Q (0,r)
  choose c h using fun i => SchwingerFunctions.simple ht hs (products (a i) (b i))
  have d (i) := h i (SchwingerFunctions.origin (k+l))
  simp_rw [SchwingerFunctions.at_origin] at d
  have e (i) := h i (frame (k+l) r)
  unfold SchwingerFunctions.apply at e
  simp only [common] at e
  exact tendsto_nhds_unique (SchwingerBlocks.paired ht v z norm_flip 0 e).2
    (SchwingerBlocks.paired ht u w norm_flip 0 d).2

theorem unitary : ∃ V : Stone.Flow (space ht hs),
    ∀ r i, V.U r (test ht hs i) = test ht hs (changeSpace r i) := by
  refine represent (test ht hs) (total ht hs) changeSpace ?_ ?_ ?_ ?_
  · rintro ⟨k,P⟩
    exact congrArg (Sigma.mk k) (spatial_zero P)
  · rintro r s ⟨k,P⟩
    exact congrArg (Sigma.mk k) (spatial_add r s P)
  · intro r i j
    exact (SchwingerSpace.gram ht hs i.2 j.2).trans
      ((congrArg Complex.ofReal (invariant ht hs r i.2.val j.2.val).symm).trans
        (SchwingerSpace.gram ht hs (spatial r i.2) (spatial r j.2)).symm)
  · intro i
    exact (insertTest ht hs i.1).continuous.comp (spatial_cont i.2)

open SchwingerSpace (Ω)

def momentumFlow := (unitary ht hs).choose

theorem on_test (r : ℝ) (P : source k) :
    (momentumFlow ht hs).U r (insertTest ht hs k P) = insertTest ht hs k (spatial r P) :=
  (unitary ht hs).choose_spec r ⟨k,P⟩

theorem fixes (r : ℝ) : (momentumFlow ht hs).U r (Ω ht hs) = Ω ht hs := by
  have e : spatial r SchwingerSpace.unit = SchwingerSpace.unit := by
    apply Subtype.ext
    ext x
    exact congrArg SchwingerSpace.unit.val (Subsingleton.elim _ _)
  exact (on_test ht hs r SchwingerSpace.unit).trans (congrArg (insertTest ht hs 0) e)

theorem heat_commutes (r : ℝ) {s : ℝ} (p : 0 ≤ s) (x : space ht hs) :
    (flow ht hs).T s ((momentumFlow ht hs).U r x) =
      (momentumFlow ht hs).U r ((flow ht hs).T s x) := by
  let B := ((momentumFlow ht hs).U r).toLinearIsometry.toContinuousLinearMap
  refine agree (total ht hs) (((flow ht hs).T s).comp B) (B.comp ((flow ht hs).T s)) ?_ x
  rintro ⟨k,P⟩
  change (flow ht hs).T s ((momentumFlow ht hs).U r (insertTest ht hs k P)) =
    (momentumFlow ht hs).U r ((flow ht hs).T s (insertTest ht hs k P))
  exact (congrArg ((flow ht hs).T s) (on_test ht hs r P)).trans
    ((SchwingerSpace.shift ht hs (spatial r P) p).trans
      ((congrArg (insertTest ht hs k) (perpendicular P r s p).symm).trans
        (((on_test ht hs r _).symm).trans (congrArg ((momentumFlow ht hs).U r)
          (SchwingerSpace.shift ht hs P p).symm))))

open SchwingerClock (time)

theorem commutes (r u : ℝ) (x : space ht hs) :
    (time ht hs).U u ((momentumFlow ht hs).U r x) =
      (momentumFlow ht hs).U r ((time ht hs).U u x) := by
  exact continue_commutation (flow ht hs) (time ht hs) (momentumFlow ht hs)
    (SchwingerClock.generator ht hs) (SchwingerSpace.contraction ht hs)
    (fun r _ p => heat_commutes ht hs r p) r u x

/-- The two translation parameters are Minkowski time and space. -/
def translate (a : Plane) := ((momentumFlow ht hs).U a.2).trans ((time ht hs).U a.1)

theorem zero (x : space ht hs) : translate ht hs 0 x = x := by
  change (time ht hs).U 0 ((momentumFlow ht hs).U 0 x) = x
  rw [(momentumFlow ht hs).zero,(time ht hs).zero]

theorem add (a b : Plane) (x : space ht hs) :
    translate ht hs (a+b) x = translate ht hs a (translate ht hs b x) := by
  let T := time ht hs
  let V := momentumFlow ht hs
  change T.U (a.1+b.1) (V.U (a.2+b.2) x) =
    T.U a.1 (V.U a.2 (T.U b.1 (V.U b.2 x)))
  exact (T.add a.1 b.1 _).trans (congrArg (T.U a.1)
    ((congrArg (T.U b.1) (V.add a.2 b.2 x)).trans (commutes ht hs a.2 b.1 _)))

theorem vacuum (a : Plane) : translate ht hs a (Ω ht hs) = Ω ht hs := by
  exact (congrArg ((time ht hs).U a.1) (fixes ht hs a.2)).trans (SchwingerClock.fixed ht hs a.1)

theorem strong (x : space ht hs) : Continuous (fun a => translate ht hs a x) := by
  exact continuous_pair (time ht hs) (momentumFlow ht hs) x

set_option maxHeartbeats 700000 in
theorem continuation (P : source k) (Q : source l) (r : ℝ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f HeatBoundary.lower ∧ Continuous f ∧
      (∀ z ∈ HeatBoundary.lower, ‖f z‖ ≤ ‖insertTest ht hs k P‖ * ‖insertTest ht hs l Q‖) ∧
      (∀ s : ℝ, 0 ≤ s → f (-(s:ℂ)*Complex.I) = (value t (pair P.val Q.val θ (s,r)) : ℂ)) ∧
      ∀ u : ℝ, f u = ⟪insertTest ht hs k P,translate ht hs (u,r) (insertTest ht hs l Q)⟫_ℂ := by
  obtain ⟨f,d,c,b,h,w⟩ := SchwingerClock.continuation ht hs P (spatial r Q)
  refine ⟨f,d,c,fun z p => (b z p).trans_eq ?_,fun s p => (h s p).trans ?_,fun u => (w u).trans ?_⟩
  · exact congrArg (‖insertTest ht hs k P‖ * ·)
      ((congrArg norm (on_test ht hs r Q).symm).trans
        (((momentumFlow ht hs).U r).norm_map _))
  · exact congrArg (fun F => (value t F : ℂ)) (displaced P Q s r)
  · exact congrArg (inner ℂ (insertTest ht hs k P))
      (congrArg ((time ht hs).U u) (on_test ht hs r Q).symm)

end
end Theory.SchwingerSpatial
