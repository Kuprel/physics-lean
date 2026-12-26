import math.Curvature

/-!
# Radial decomposition of the Einstein action

In Gaussian normal coordinates at a timelike cutoff, the outward
coordinate is spacelike. Write h for the induced metric, K = h'/2,
W = h⁻¹ K and H = tr W. Index zero denotes the normal here.
-/

namespace Theory.GaussianSplit
noncomputable section
open Matrix Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
abbrev Mat (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A
abbrev Conn (n : ℕ) (A : Type*) := Fin n → Mat n A

def block (a : A) (b c : Fin n → A) (M : Mat n A) : Mat (n+1) A :=
  Matrix.of fun i j => Fin.cases (Fin.cases a b j) (fun u => Fin.cases (c u) (M u) j) i

def full (h : Mat n A) := block 1 0 0 h

def connection (C : Conn n A) (K W : Mat n A) : Conn (n+1) A :=
  Fin.cases (block 0 0 0 W) fun i =>
    block 0 (fun j => -K i j) (fun j => W j i) (C i)

variable (D : Fin (n+1) → Derivation ℝ A A) (C : Conn n A) (K W : Mat n A)

def tangent (i : Fin n) := D i.succ

theorem normal :
    ricci D (connection C K W) 0 0 = -D 0 W.trace - (W*W).trace := by
  simp [ricci,curvature,connection,block,Fin.sum_univ_succ,Matrix.mul_apply,trace,
    Finset.sum_sub_distrib,map_sum]

theorem parallel (hK : Kᵀ = K) (hw : (K*W)ᵀ = K*W) (b d : Fin n) :
    ricci D (connection C K W) b.succ d.succ = ricci (tangent D) C b d -
      D 0 (K b d) + 2*(K*W) b d - W.trace * K b d := by
  have hs (i j) : K i j = K j i := congrFun (congrFun hK j) i
  simp only [ricci,curvature,connection,block,tangent,Fin.sum_univ_succ,Matrix.mul_apply,
    Matrix.add_apply,Matrix.sub_apply,dMat_apply,of_apply,Fin.cases_zero,Fin.cases_succ,
    Pi.zero_apply,zero_mul,mul_zero,zero_add,map_zero,Finset.sum_const_zero,neg_mul,mul_neg,
    map_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    trace,diag_apply]
  rw [hs d b]
  have e : (∑ i, W i d * K i b) = ∑ j, K b j * W j d :=
    Finset.sum_congr rfl fun i _ => by rw [hs i b,mul_comm]
  have f : (∑ x, K d x * W x b) = ∑ j, K b j * W j d := by
    simpa only [Matrix.transpose_apply, Matrix.mul_apply] using congrFun (congrFun hw b) d
  rw [e,f,← Finset.sum_mul]
  ring

variable {h q : Mat n A}

omit [Algebra ℝ A] in
theorem contraction (hq : qᵀ = q) (B : Mat n A) :
    (∑ i, ∑ j, q i j * B i j) = (q * B).trace := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show q j i = q i j from congrFun (congrFun hq i) j]

theorem derivative (hk : K = h * W) (hd : dMat (D 0) h = K + K) :
    dMat (D 0) K = K*W + K*W + h*dMat (D 0) W := by
  conv_lhs => rw [hk,dMat_mul,hd,Matrix.add_mul]

theorem split (hi : q*h = 1) (hq : qᵀ = q) (hs : Kᵀ = K)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) :
    Curvature.scalar D (connection C K W) (full q) =
      Curvature.scalar (tangent D) C q - W.trace^2 - (W*W).trace - 2*D 0 W.trace := by
  have hW : q * K = W := by rw [hk,← Matrix.mul_assoc,hi,Matrix.one_mul]
  have hw : (K*W)ᵀ = K*W := by
    rw [← hW,Matrix.transpose_mul,Matrix.transpose_mul,hq,hs,Matrix.mul_assoc]
  have hd' := derivative D K W hk hd
  let B := h * dMat (D 0) W
  have he (b d : Fin n) : ricci D (connection C K W) b.succ d.succ =
      ricci (tangent D) C b d - B b d - W.trace*K b d := by
    rw [parallel D C K W hs hw,← dMat_apply,hd',Matrix.add_apply,Matrix.add_apply]
    unfold B
    ring
  have hB : (∑ i, ∑ j, q i j * B i j) = D 0 W.trace := by
    rw [contraction hq]
    unfold B
    rw [← Matrix.mul_assoc,hi,Matrix.one_mul]
    simp [Matrix.trace]
  have hC : ∀ i j, q i j * (W.trace * K i j) = W.trace * (q i j * K i j) := by
    intros;ring
  simp only [Curvature.scalar,full,block,Fin.sum_univ_succ,of_apply,Fin.cases_zero,
    Fin.cases_succ,Pi.zero_apply,zero_mul,one_mul,Finset.sum_const_zero,zero_add,add_zero,
    he,normal,mul_sub,hC,Finset.sum_sub_distrib,← Finset.mul_sum,hB]
  rw [contraction hq K,hW]
  ring

/-- The Gibbons–Hawking–York divergence cancels the second normal
derivatives. The intrinsic scalar and cosmological term are spectators. -/
theorem regulated (hi : q*h = 1) (hq : qᵀ = q) (hs : Kᵀ = K)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) (v Λ : A) (hv : D 0 v = v * W.trace) :
    v * (Curvature.scalar D (connection C K W) (full q) - 2*Λ) +
      2 * D 0 (v * W.trace) =
    v * (Curvature.scalar (tangent D) C q - 2*Λ + W.trace^2 - (W*W).trace) := by
  rw [split D C K W hi hq hs hk hd,Derivation.leibniz,hv,smul_eq_mul,smul_eq_mul]
  ring

omit [Algebra ℝ A] in
theorem torsion (hc : TorsionFree C) (hs : Kᵀ = K) : TorsionFree (connection C K W) := by
  intro a b c
  have he (i j) : K i j = K j i := congrFun (congrFun hs j) i
  cases a using Fin.cases <;> cases b using Fin.cases <;> cases c using Fin.cases <;>
    simp [connection,block] <;> first | exact hc _ _ _ | exact he _ _

theorem compatible (hc : Compatible (tangent D) C h) (hs : Kᵀ = K) (hh : hᵀ = h)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) :
    Compatible D (connection C K W) (full h) := by
  have hw : Wᵀ * h = K := by rw [← hh,← Matrix.transpose_mul,← hk,hs]
  have h1 (i j : Fin n) : ∑ k, W k i * h k j = K i j := by
    simpa only [Matrix.mul_apply,transpose_apply] using congrFun (congrFun hw i) j
  have h2 (i j : Fin n) : ∑ k, h i k * W k j = K i j := by
    simpa only [Matrix.mul_apply] using congrFun (congrFun hk.symm i) j
  have h3 (i j) : K i j = K j i := congrFun (congrFun hs j) i
  intro a
  ext i j
  cases a using Fin.cases <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Function.swap, connection,block,full,Fin.sum_univ_succ,Matrix.mul_apply,h1,h2]
  · simpa using congrFun (congrFun hd _ ) _
  · exact (neg_add_eq_zero.mpr (h3 _ _)).symm
  · simpa [tangent,Matrix.mul_apply] using congrFun (congrFun (hc _) _) _

end
end Theory.GaussianSplit
