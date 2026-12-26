import math.GaussianSplit

/-!
# Gauss–Codazzi and the spacelike constraints

Use unit lapse and zero shift in a Gaussian collar. The unit normal is
timelike, h is the spatial metric, q its inverse, K = ∂₀h/2, W = qK.
Both constraints below involve only spatial derivatives and slice data.
The projection identities are algebraic and also hold without positivity.
-/

namespace Theory.EinsteinConstraints
open Matrix Curvature GaussianSplit
noncomputable section
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

def lorentz (h : Mat n A) := block (-1) 0 0 h

variable (D : Fin (n+1) → Derivation ℝ A A) (C : Conn n A) (K W : Mat n A)

def ambient := connection C (-K) W

/-- The purely tangential part of the ambient curvature. -/
theorem gauss (i j a b : Fin n) :
    curvature D (ambient C K W) i.succ j.succ a.succ b.succ =
    curvature (tangent D) C i j a b + W a i * K j b - W a j * K i b := by
  simp [curvature, ambient, connection, block, tangent, Fin.sum_univ_succ, Matrix.mul_apply]
  ring

/-- The normal component is the alternating spatial derivative of K. -/
theorem codazzi (ht : TorsionFree C) (i j b : Fin n) :
    curvature D (ambient C K W) i.succ j.succ 0 b.succ =
    nablaLow (tangent D) C i K j b - nablaLow (tangent D) C j K i b := by
  simp only [curvature, ambient, connection, block, tangent, nablaLow,
    Fin.sum_univ_succ, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.transpose_apply, dMat_apply, of_apply, Fin.cases_zero,
    Fin.cases_succ, Pi.zero_apply, neg_neg, zero_mul, zero_add]
  simp only [ht i _ j]
  ring

/-- Divergence of the shape operator minus the gradient of its trace. -/
def momentum (j : Fin n) :=
  (∑ i, (tangent D i (W i j) + (C i * W) i j - (W * C i) i j)) -
    tangent D j W.trace

theorem mixed (ht : TorsionFree C) (j : Fin n) :
    ricci D (ambient C K W) 0 j.succ = momentum D C W j := by
  simp [ambient, ricci, curvature, connection, block, momentum, tangent,
    Fin.sum_univ_succ, Matrix.mul_apply, trace, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, map_sum, ht j _ _]
  rw [Finset.sum_comm (f := fun i x => C x i j * W x i)]
  simp only [mul_comm (C _ _ j)]
  abel

variable {h q : Mat n A}

theorem spatial_ricci (hK : Kᵀ = K) (hw : (K*W)ᵀ = K*W) (b d : Fin n) :
    ricci D (ambient C K W) b.succ d.succ = ricci (tangent D) C b d +
      D 0 (K b d) - 2*(K*W) b d + W.trace * K b d := by
  unfold ambient
  rw [parallel D C (-K) W (by rw [transpose_neg,hK]) (by rw [Matrix.neg_mul,transpose_neg,hw])]
  simp
  ring

def hamiltonian (q : Mat n A) :=
  Curvature.scalar (tangent D) C q + W.trace^2 - (W*W).trace

theorem trace_split (hi : q*h = 1) (hq : qᵀ = q) (hs : Kᵀ = K)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) :
    Curvature.scalar D (ambient C K W) (lorentz q) =
      hamiltonian D C W q - 2 * ricci D (ambient C K W) 0 0 := by
  have hW : q * K = W := by rw [hk,← Matrix.mul_assoc,hi,Matrix.one_mul]
  have hw : (K*W)ᵀ = K*W := by
    rw [← hW,Matrix.transpose_mul,Matrix.transpose_mul,hq,hs,Matrix.mul_assoc]
  have hd' := derivative D K W hk hd
  let B := h * dMat (D 0) W
  have he (b d : Fin n) : ricci D (ambient C K W) b.succ d.succ =
      ricci (tangent D) C b d + B b d + W.trace*K b d := by
    rw [spatial_ricci D C K W hs hw,← dMat_apply,hd',Matrix.add_apply,Matrix.add_apply]
    unfold B
    ring
  have hB : (∑ i, ∑ j, q i j * B i j) = D 0 W.trace := by
    rw [contraction hq]
    unfold B
    rw [← Matrix.mul_assoc,hi,Matrix.one_mul]
    simp [Matrix.trace]
  have hC : ∀ i j, q i j * (W.trace * K i j) = W.trace * (q i j * K i j) := by
    intros;ring
  simp only [hamiltonian, Curvature.scalar,lorentz,block,Fin.sum_univ_succ,of_apply,
    Fin.cases_zero,Fin.cases_succ,Pi.zero_apply,zero_mul,neg_one_mul,
    Finset.sum_const_zero,zero_add,add_zero,he,mul_add,hC,Finset.sum_add_distrib,
    ← Finset.mul_sum,hB]
  rw [contraction hq K,hW, ambient, normal]
  ring

theorem normal_projection (hi : q*h = 1) (hq : qᵀ = q) (hs : Kᵀ = K)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) :
    2 * einstein D (ambient C K W) (lorentz h) (lorentz q) 0 0 =
      hamiltonian D C W q := by
  let r := Curvature.scalar D (ambient C K W) (lorentz q)
  have hh : (1/2 : ℝ) • r + (1/2 : ℝ) • r = r := by
    rw [← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
  rw [einstein, Matrix.sub_apply, Matrix.smul_apply, show lorentz h 0 0 = -1 from rfl,
    smul_eq_mul, mul_neg_one, sub_neg_eq_add, mul_add, two_mul ((1/2 : ℝ) • r), hh]
  unfold r
  rw [trace_split D C K W hi hq hs hk hd]
  ring

theorem mixed_projection (ht : TorsionFree C) (j : Fin n) :
    einstein D (ambient C K W) (lorentz h) (lorentz q) 0 j.succ = momentum D C W j := by
  rw [einstein, Matrix.sub_apply, Matrix.smul_apply, show lorentz h 0 j.succ = 0 from rfl,
    smul_zero, sub_zero, mixed D C K W ht]

/-- The constraints are precisely the vanishing normal row of the Einstein
residual. Only the trace and divergence of W, and intrinsic curvature,
remain. Matter and the cosmological term have separate signs. -/
theorem constraints (hi : q*h = 1) (hq : qᵀ = q) (hs : Kᵀ = K)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) (ht : TorsionFree C)
    (Λ : A) (κ : ℝ) (T : Mat (n+1) A) :
    (∀ a, (einstein D (ambient C K W) (lorentz h) (lorentz q) +
      Λ • lorentz h - κ • T) 0 a = 0) ↔
    hamiltonian D C W q = 2 * (Λ + κ • T 0 0) ∧
      ∀ j : Fin n, momentum D C W j = κ • T 0 j.succ := by
  rw [Fin.forall_fin_succ]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    show lorentz h 0 0 = -1 from rfl, show ∀ i : Fin n, lorentz h 0 i.succ = 0 from fun _ => rfl,
    mul_zero, add_zero, sub_eq_zero, mixed_projection D C K W ht, smul_eq_mul, mul_neg_one]
  rw [← normal_projection D C K W hi hq hs hk hd]
  refine and_congr ?_ Iff.rfl
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm (κ • _)]
  constructor
  · exact congrArg (2 * ·)
  · intro he
    have h2 (x : A) : (1/2 : ℝ) • (2*x) = x := by
      rw [two_mul, smul_add, ← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
    exact (h2 _).symm.trans ((congrArg ((1/2 : ℝ) • ·) he).trans (h2 _))
theorem compatible_lorentz (hc : Compatible (tangent D) C h) (hs : Kᵀ = K) (hh : hᵀ = h)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) :
    Compatible D (ambient C K W) (lorentz h) := by
  have hw : Wᵀ * h = K := by rw [← hh,← Matrix.transpose_mul,← hk,hs]
  have h1 (i j : Fin n) : ∑ k, W k i * h k j = K i j := by
    simpa only [Matrix.mul_apply,transpose_apply] using congrFun (congrFun hw i) j
  have h2 (i j : Fin n) : ∑ k, h i k * W k j = K i j := by
    simpa only [Matrix.mul_apply] using congrFun (congrFun hk.symm i) j
  have h3 (i j) : K i j = K j i := congrFun (congrFun hs j) i
  intro a
  ext i j
  cases a using Fin.cases <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Function.swap, ambient,connection,block,lorentz,Fin.sum_univ_succ,Matrix.mul_apply,h1,h2]
  · simpa using congrFun (congrFun hd _ ) _
  · simp [Function.swap, h3]
  · simpa [tangent,Matrix.mul_apply] using congrFun (congrFun (hc _) _) _

theorem connection_is_metric (hc : Compatible (tangent D) C h) (ht : TorsionFree C)
    (hs : Kᵀ = K) (hh : hᵀ = h) (hi : h*q = 1)
    (hk : K = h*W) (hd : dMat (D 0) h = K + K) :
    ambient C K W = leviCivita D (lorentz h) (lorentz q) := by
  have hi' : lorentz h * lorentz q = 1 := by
    have hz (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [lorentz,block,Fin.sum_univ_succ,Matrix.mul_apply,Matrix.one_apply,hz,Fin.succ_ne_zero]
    rename_i i j
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun hi i) j
  have hs' : (lorentz h)ᵀ = lorentz h := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [lorentz,block]
    exact congrFun (congrFun hh _ ) _
  have ht' : TorsionFree (ambient C K W) := torsion C (-K) W ht (by rw [transpose_neg,hs])
  exact funext (leviCivita_unique _ _ _ _ hs' hi' ht'
    (compatible_lorentz D C K W hc hs hh hk hd))
end
end Theory.EinsteinConstraints
