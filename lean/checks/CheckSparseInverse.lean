import checks.CheckSparseRay
import checks.CheckTokenWords
import math.TensorDetermination

/-!
# From Wightman products back to Wilson phase correlations

For every strictly ordered imaginary displacement, the two-point
comparison here is between two entire hierarchies at any arity.
Tensor products of smooth tests detect arbitrary continuous values
of each positive-height slice. This returns to the original Euclidean
sites, including equal times at distinct spatial points.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Wilson Hierarchy Reconstruction Set MeasureTheory
open WilsonData (physicalLabel)
open scoped SchwartzMap

variable {g : GaugeGroup} {C : WilsonFamily g} {T U : Hierarchy C} {n : ℕ}
  (A : Phases T) (x : T.Character) (B : Phases U) (y : U.Character)
  (v : Fin n → C.Token)

theorem ray_integrable {a : Fin n → ℝ} (ha : StrictMono a) {r : ℝ} (p : 0 < r)
    (f : Fin n → YangMills.TestFunction) :
    Integrable (fun z => ray A x v a r z * tensorTest f z) := by
  obtain ⟨q,c,_⟩ := (A.source x).tensor n (fields T v) f
  simp_rw [← c]
  exact (A.source x).integrable n (fields T v) a ha r p q

def agreesOnProducts :=
  TokenWords.Same (A.phaseTheory x).2 (B.phaseTheory y).2 (physicalLabel T) (physicalLabel U)

variable {A x B y} (h : agreesOnProducts A x B y)
include h

theorem ray_tests {a : Fin n → ℝ} (ha : StrictMono a) {r : ℝ} (p : 0 < r)
    (f : Fin n → YangMills.TestFunction) :
    (∫ z, ray A x v a r z * tensorTest f z) = ∫ z, ray B y v a r z * tensorTest f z := by
  obtain ⟨q,c,_⟩ := (A.source x).tensor n (fields T v) f
  simp_rw [← c]
  refine TemperedRay.recover (ray_law A x v a ha) (ray_law B y v a ha) q ?_ p
  intro t
  rw [on_product A x v _ _ (product_move a f q c t),
    on_product B y v _ _ (product_move a f q c t)]
  exact h n v _

theorem ray_equal {a : Fin n → ℝ} (ha : StrictMono a) {r : ℝ} (p : 0 < r) :
    ray A x v a r = ray B y v a r :=
  TensorDetermination.identify (PiLp.homeomorph 2 (fun _ : Fin n => Spacetime))
    (μ := volume) ((ray_law A x v a ha).regular r p) ((ray_law B y v a ha).regular r p)
    (ray_integrable A x v ha p) (ray_integrable B y v ha p) (ray_tests v h ha p)

theorem tube_equal {z : ComplexTimes n} (hz : z ∈ orderedTube n) (s : SpatialPoints n) :
    wave A x v z s = wave B y v z s := by
  obtain ⟨q,d,c⟩ := pure_configuration (fun i => (z i).re) s
  have e : complexShift 1 (fun i => (z i).im) q = z := by
    funext i
    simp only [complexShift,c,one_mul,Complex.re_add_im]
  have t := congrFun (ray_equal v h (a := fun i => (z i).im) hz zero_lt_one) q
  rw [ray,ray,e,d] at t
  exact t

omit h in
theorem probe_order {δ : ℕ → ℝ} {S : Set Space} (w : Probe C δ S) :
    StrictMono fun i => time ((locations w).val i) := by
  intro i j k
  exact (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/3)).trans_le
    ((locations w).property.2 _ _ k)

theorem readings_equal (δ : ℕ → ℝ) (S : Set Space) :
    reading δ S T x = reading δ S U y := by
  funext w
  let q := (locations w).val
  let t := fun i => (w.val.val.get i).2
  have m : imaginaryTimes q ∈ orderedTube w.val.val.length := by
    intro i j k
    simpa [imaginaryTimes] using probe_order w k
  have e := tube_equal t h m (spatialPoints q)
  rw [restriction A t q (probe_order w),restriction B t q (probe_order w)] at e
  exact e

theorem products_to_words (p : T.Reconstructed) (q : U.Reconstructed) :
    Wilson.ObservablePhases.signature T x = Wilson.ObservablePhases.signature U y :=
  all_words A B SparseTube.offset_grid dense_univ
    (readings_equal h SparseTube.offset univ) p q

omit h in
theorem products_iff_words (p : T.Reconstructed) (q : U.Reconstructed) :
    agreesOnProducts A x B y ↔
      Wilson.ObservablePhases.signature T x = Wilson.ObservablePhases.signature U y := by
  refine ⟨fun u => products_to_words u p q,fun e => ?_⟩
  have k : reading SparseTube.offset univ T x = reading SparseTube.offset univ U y :=
    funext fun w => congrFun e w.val
  exact fun _ a f => minkowski A B SparseTube.offset_grid dense_univ k a f

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.ray_integrable
#print axioms WilsonPublicCheck.Sparse.agreesOnProducts
#print axioms WilsonPublicCheck.Sparse.ray_tests
#print axioms WilsonPublicCheck.Sparse.ray_equal
#print axioms WilsonPublicCheck.Sparse.tube_equal
#print axioms WilsonPublicCheck.Sparse.probe_order
#print axioms WilsonPublicCheck.Sparse.readings_equal
#print axioms WilsonPublicCheck.Sparse.products_to_words
#print axioms WilsonPublicCheck.Sparse.products_iff_words
