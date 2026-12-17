import FromAxioms.BulkRotation

/-!
# Reflection planes in arbitrary Euclidean frames

All polynomials use the actual interacting state. Transporting the tests
on both sides of the plane transports the full reflection pairing.
-/
namespace FromAxioms.ScalarFrames
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state algebra)
open GreenLimit (Rotation)
open PlaneReflection (reflect FutureTest Poly)
open FieldProducts (Packet)
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t) (R : Rotation) (a : Plane)

def move (f : Test) := BulkTransport.translate a (FreeKernel.pull R f)

def Matches (x y : algebra ht) :=
  ∀ (I : Type) [Fintype I] (f : I → Test),
    state ht (x * ∏ i, Φ ht (move R a (f i))) = state ht (y * ∏ i, Φ ht (f i))

variable {x y : algebra ht}

theorem unit (hs : 2*t ≤ UniformClustering.radius) : Matches ht R a 1 1 := by
  intro I inst f
  rw [one_mul,one_mul]
  exact BulkRotation.euclidean ht hs univ f R a

theorem read (h : Matches ht R a x y) : state ht x = state ht y := by
  simpa only [Fintype.prod_empty,mul_one] using h Empty (fun i => nomatch i)

theorem insert (h : Matches ht R a x y) (u : Test) :
    Matches ht R a (x * Φ ht (move R a u)) (y * Φ ht u) := by
  intro I inst f
  have e := h (Option I) (fun i => i.elim u f)
  rw [Fintype.prod_option,Fintype.prod_option] at e
  rw [mul_assoc,mul_assoc y]
  exact e

def applyPoly {I : Type} (f : I → Test) : MvPolynomial I ℝ →ₐ[ℝ] algebra ht :=
  MvPolynomial.aeval fun i => Φ ht (f i)

theorem polynomial {I : Type} (f : I → Test) (p : MvPolynomial I ℝ)
    (h : Matches ht R a x y) :
    Matches ht R a (applyPoly ht (move R a ∘ f) p * x) (applyPoly ht f p * y) := by
  induction p using MvPolynomial.induction_on generalizing x y with
  | C c =>
    intro J inst g
    rw [applyPoly,applyPoly,MvPolynomial.aeval_C,MvPolynomial.aeval_C,
      mul_assoc,mul_assoc (algebraMap _ _ c),← Algebra.smul_def,← Algebra.smul_def,
      map_smul,map_smul,h J g]
  | add p q u v =>
    intro J inst g
    rw [map_add,map_add,add_mul,add_mul,add_mul,add_mul,map_add,map_add,u h J g,v h J g]
  | mul_X p i u =>
    have e (k : I → Test) : applyPoly ht k (MvPolynomial.X i) = Φ ht (k i) :=
      MvPolynomial.aeval_X _ _
    rw [map_mul,map_mul,e,e,mul_assoc,mul_assoc,mul_comm _ x,mul_comm _ y]
    exact u (insert ht R a h _)

def front (p : Poly) := applyPoly ht (fun f : FutureTest => move R a f.val) p

def back (p : Poly) := applyPoly ht (fun f : FutureTest => move R a (reflect f.val)) p

theorem pairing (hs : 2*t ≤ UniformClustering.radius) (p q : Poly) :
    state ht (back ht R a p * front ht R a q) =
      state ht (PlaneReflection.reflected ht p * PlaneReflection.eval ht q) := by
  have e := polynomial ht R a (fun f : FutureTest => f.val) q (unit ht R a hs)
  rw [mul_one,mul_one] at e
  exact read ht R a (polynomial ht R a (fun f : FutureTest => reflect f.val) p e)

theorem positive (hs : 2*t ≤ UniformClustering.radius) (p : Poly) :
    0 ≤ state ht (back ht R a p * front ht R a p) := by
  rw [pairing ht R a hs]
  exact PlaneReflection.positive ht p

end
end FromAxioms.ScalarFrames

namespace FromAxioms.ScalarFrames
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state algebra)
open GreenLimit (Rotation)
open PlaneReflection (reflect FutureTest Poly)
open FieldProducts (Packet)
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t) (R : Rotation) (a : Plane)

open FieldProducts (obs vector ket)
open ScalarHamiltonian (realTime)
open scoped InnerProductSpace

def before (u : Packet) := ∏ i, Φ ht (move R a (reflect (u.f i)))

def after (v : Packet) (s : ℝ) :=
  ∏ i, Φ ht (move R a (BulkTransport.translate (s,0) (v.f i)))

theorem joint (hs : 2*t ≤ UniformClustering.radius) (u v : Packet) (s : ℝ) :
    state ht (before ht R a u * after ht R a v s) =
      state ht (FieldProducts.back ht u * FieldProducts.shifted ht v s) := by
  let f := Sum.elim (fun i => reflect (u.f i))
    (fun i => BulkTransport.translate (s,0) (v.f i))
  have h := BulkRotation.euclidean ht hs univ f R a
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at h
  exact h

theorem left (hs : 2*t ≤ UniformClustering.radius) (u : Packet) :
    state ht (before ht R a u) = state ht (obs ht u) := by
  have h := FieldProducts.reflect_obs ht u 1
  rw [mul_one,mul_one,BulkSymmetry.Motion.state_eq] at h
  exact (BulkRotation.euclidean ht hs univ (fun i => reflect (u.f i)) R a).trans h.symm

theorem right (hs : 2*t ≤ UniformClustering.radius) (v : Packet) (s : ℝ) :
    state ht (after ht R a v s) = state ht (obs ht v) :=
  (BulkRotation.euclidean ht hs univ
    (fun i => BulkTransport.translate (s,0) (v.f i)) R a).trans
    (BulkTransport.invariant ht univ v.f (s,0))

variable {ht} (A : ScalarTransfer.Model ht)

/-- One function continues all the simultaneously transported
configurations. The prefactor and the decay rate are independent of
the Euclidean orientation and origin of the separating plane. -/
theorem continuation (hs : 2*t ≤ UniformClustering.radius) (u v : Packet) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W HeatBoundary.lower ∧ Continuous W ∧
      (∀ (R : Rotation) (a : Plane) (s : ℝ), 0 ≤ s → W (-(s:ℂ)*Complex.I) =
        (state ht (before ht R a u * after ht R a v s) : ℂ)) ∧
      (∀ (R : Rotation) (a : Plane) (s : ℝ), 0 ≤ s →
        |state ht (before ht R a u * after ht R a v s) -
          state ht (before ht R a u) * state ht (after ht R a v s)| ≤
        ‖vector A u‖ * (Real.exp (-s/16)*‖vector A v‖)) ∧
      ∀ r : ℝ, Tendsto (fun s : ℝ => W (r-s*Complex.I)) (𝓝[>] 0)
        (𝓝 ⟪ket A u,(realTime A).U r (ket A v)⟫_ℂ) := by
  obtain ⟨W,d,c,y,h,b⟩ := FieldProducts.continuation A u v
  refine ⟨W,d,c,fun T x s p => ?_,fun T x s p => ?_,b⟩
  · rw [joint ht T x hs]
    exact y s p
  rw [joint ht T x hs,left ht T x hs,right ht T x hs]
  exact h s p

end
end FromAxioms.ScalarFrames
