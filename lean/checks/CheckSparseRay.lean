import checks.CheckSparseBasis
import math.TemperedRay

/-!
# Analytic rays of the November phase sources

The slice growth estimate supplies a uniform bound on every strip
above a fixed positive height. The complex displacement translates
each time coordinate by its own component of the ordered height.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction Set MeasureTheory
open scoped SchwartzMap

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {n : ℕ}
  (A : Phases T) (x : T.Character) (v : Fin n → C.Token)
  (y : Fin n → ℝ) (hy : StrictMono y)

def ray (r : ℝ) (p : Points n) :=
  wave A x v (complexShift r y p) (spatialPoints p)

theorem ray_arg (w : ℂ) (p : Points n) :
    complexShift w.im y (p + w.re • velocities y) =
      fun i => (time (p i):ℂ) + w * (y i:ℂ) := by
  funext i
  change (time ((p + w.re • velocities y) i):ℂ) + ((w.im*y i:ℝ):ℂ) * Complex.I = _
  rw [shifted_time]
  apply Complex.ext <;> simp

include hy in
theorem ray_strip (u : ℝ) (hu : 0 < u) :
    ∃ K : ℝ, ∀ r ≥ u, ∀ p, ‖ray A x v y r p‖ ≤ K := by
  have m : StrictMono fun i => u*y i := fun _ _ h => mul_lt_mul_of_pos_left (hy h) hu
  obtain ⟨δ,d,R,b,w⟩ := WilsonTube.near_order 0 _ m
  have h : WilsonTube.spaced δ (fun i => u*y i) := by
    simpa using w 0 (by simpa using b)
  obtain ⟨k,K,_,e⟩ := (A.source x).sliceGrowth n (fields T v)
  refine ⟨K*δ⁻¹^k,fun r hr p => ?_⟩
  have l : WilsonTube.spaced δ (fun i => r*y i) := by
    intro i j ij
    apply (h i j ij).trans
    change u*y j - u*y i ≤ r*y j - r*y i
    rw [← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hy ij).le)
  have c : complexShift 1 (fun i => r*y i) p = complexShift r y p := by
    funext i
    simp [complexShift]
  unfold ray wave
  rw [← c]
  exact e _ δ d l p

include hy in
theorem ray_analytic (p : Points n) (z : ℂ) (h : 0 < z.im) :
    DifferentiableAt ℂ (fun w : ℂ => ray A x v y w.im (p + w.re • velocities y)) z := by
  simp only [ray,shifted_space,ray_arg]
  have t := shifted_tube _ h y hy (p + z.re • velocities y)
  rw [ray_arg] at t
  let P := fun (w : ℂ) (i : Fin n) => (time (p i):ℂ) + w*(y i:ℂ)
  have d : DifferentiableAt ℂ P z := differentiableAt_pi.mpr fun i => by unfold P; fun_prop
  have g : DifferentiableAt ℂ (fun a => wave A x v a (spatialPoints p)) (P z) :=
    ((A.source x).holomorphic n (fields T v) (spatialPoints p)).differentiableAt
      ((WilsonTube.tube_open n).mem_nhds t)
  exact g.comp z d

include hy in
theorem ray_law :
    TemperedRay.Law (ray A x v y) (velocities y) ((A.source x).surface n (fields T v)) where
  regular r hr := ((A.source x).continuous n (fields T v)).comp_continuous (slice_coordinates r y)
    fun p => ⟨shifted_tube r hr y hy p,mem_univ _⟩
  strip := ray_strip A x v y hy
  analytic := ray_analytic A x v y hy
  edge := (A.source x).boundary n (fields T v) y hy

theorem on_product (f : Fin n → YangMills.TestFunction) (q : JointTest n)
    (e : ∀ p, q p = tensorTest f p) :
    (A.source x).surface n (fields T v) q =
      (A.phaseTheory x).2.fields.vacuumExpectation (fields T v) f := by
  obtain ⟨l,c,s⟩ := (A.source x).tensor n (fields T v) f
  have h : q = l := by ext p; rw [e,c]
  rw [h,s]

theorem product_move (f : Fin n → YangMills.TestFunction) (q : JointTest n)
    (e : ∀ p, q p = tensorTest f p) (t : ℝ) (p : Points n) :
    SchwartzMoves.move (t • velocities y) q p =
      tensorTest (fun i => SchwartzMoves.move (t • WilsonTime.along (y i)) (f i)) p := by
  change q (p - t • velocities y) = _
  rw [e]
  rfl

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.ray
#print axioms WilsonPublicCheck.Sparse.ray_arg
#print axioms WilsonPublicCheck.Sparse.ray_strip
#print axioms WilsonPublicCheck.Sparse.ray_analytic
#print axioms WilsonPublicCheck.Sparse.ray_law
#print axioms WilsonPublicCheck.Sparse.on_product
#print axioms WilsonPublicCheck.Sparse.product_move
