import math.SchwingerPositive
import physics.SchwingerBlocks

/-!
# Reflection positivity for joint tests of arbitrary degree

Cut off each time coordinate inside the future after approximating
the kernel. The strip lost at the boundary has small weighted norm
because the original test vanishes when any time is zero.
-/
namespace Theory.SchwingerPositive
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open PlaneReflection (θ FutureTest Poly)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint sample tensor)
open SchwingerBlocks (Fits pair Reads W δ)
open SchwingerFunctions (value)
open SchwingerApprox (Sums Local Smooth)
open scoped ContDiff
noncomputable section

variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def form (p q : Poly) :=
  state ht (PlaneReflection.reflected ht p * PlaneReflection.eval ht q)
include hs in
theorem matrix {F : Points k → ℝ} {G : Points l → ℝ} {p q : Poly}
    (h : Built F p) (v : Built G q) :
    Reads t (pair F G θ 0) (form ht p q) := by
  induction h with
  | add _ _ a b =>
    simp only [SchwingerBlocks.add_first,form,map_add,add_mul] at a b ⊢
    exact a.add b
  | scale r _ a =>
    simp only [SchwingerBlocks.scale_first,form,map_smul,smul_mul_assoc,smul_eq_mul] at a ⊢
    exact a.scale r
  | pure f =>
    induction v with
    | add _ _ a b =>
      simp only [SchwingerBlocks.add_second,form,map_add,mul_add] at a b ⊢
      exact a.add b
    | scale r _ a =>
      simp only [SchwingerBlocks.scale_second,form,map_smul,mul_smul_comm,smul_eq_mul] at a ⊢
      exact a.scale r
    | pure g =>
      have a := SchwingerBlocks.pure_pair ht hs (fun i => PlaneReflection.reflect (f i).val)
        (fun j => (g j).val) 0
      have e (x : Test) : BulkTransport.translate 0 x = x := by
        ext z; exact congrArg x (sub_zero z)
      simp only [e] at a
      simp only [form,PlaneReflection.reflected,PlaneReflection.eval,map_prod,MvPolynomial.aeval_X]
      exact a

theorem finite {I : Type} [Fintype I] (p : I → Poly) :
    0 ≤ ∑ i, ∑ j, form ht (p i) (p j) := by
  rw [sum_comm]
  simpa only [map_sum,sum_mul,mul_sum,form] using PlaneReflection.positive ht (∑ i, p i)
include ht hs in
/-- Reflection positivity on a finite sequence of joint Schwartz kernels.
The degrees may differ, and degree zero includes the vacuum. -/
theorem positive {I : Type} [Fintype I] {d : I → ℕ}
    (F : ∀ i, Joint (d i)) (h : ∀ i, Future (F i)) :
    0 ≤ ∑ i, ∑ j, value t (pair (F i) (F j) θ 0) := by
  choose f a b using fun i m => approximate (h i) m
  choose p r using fun i m => polynomial (a i m)
  have c (i j : I) : Tendsto (fun m => form ht (p i m) (p j m)) atTop
      (𝓝 (value t (pair (F i) (F j) θ 0))) :=
    (SchwingerBlocks.paired ht (f := f i) (g := f j) (b i) (b j) norm_flip 0
      (fun m => matrix ht hs (r i m) (r j m))).2
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => c i j)
    (Eventually.of_forall fun m => finite ht (fun i => p i m))

theorem swap (p q : Poly) : form ht p q = form ht q p := by
  unfold form
  rw [← PlaneReflection.matching ht p,← PlaneReflection.matching ht q,mul_comm,
    mul_comm _ (PlaneReflection.eval ht p)]
  exact PositiveTime.symm ht _ _
include ht hs in
theorem symmetric (F : Joint k) (G : Joint l) (h : Future F) (v : Future G) :
    value t (pair F G θ 0) = value t (pair G F θ 0) := by
  choose f a b using fun m => approximate h m
  choose g c d using fun m => approximate v m
  choose p u using fun m => polynomial (a m)
  choose q w using fun m => polynomial (c m)
  have s := (SchwingerBlocks.paired ht (f := f) (g := g) b d norm_flip 0
    (fun m => matrix ht hs (u m) (w m))).2
  have r := (SchwingerBlocks.paired ht (f := g) (g := f) d b norm_flip 0
    (fun m => matrix ht hs (w m) (u m))).2
  exact tendsto_nhds_unique (s.congr fun m => swap ht (p m) (q m)) r

include ht hs in
theorem complex_positive {I : Type} [Fintype I] {d : I → ℕ}
    (F G : ∀ i, Joint (d i)) (h : ∀ i, Future (F i)) (v : ∀ i, Future (G i)) :
    let z := ∑ i, ∑ j, sesquilinear t (F i) (G i) (F j) (G j)
    0 ≤ z.re ∧ z.im = 0 := by
  dsimp only
  constructor
  · simp only [Complex.re_sum,sesquilinear,sum_add_distrib]
    exact add_nonneg (positive ht hs F h) (positive ht hs G v)
  simp only [Complex.im_sum,sesquilinear,sum_sub_distrib]
  rw [sub_eq_zero,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symmetric ht hs _ _ (h j) (v i)

end
end Theory.SchwingerPositive
