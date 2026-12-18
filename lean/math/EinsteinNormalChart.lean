import math.EinsteinChart

/-!
# Orthonormal coordinates with vanishing first derivatives

Prescribe the Hessian of a smooth coordinate change so that its
inhomogeneous contribution to the connection cancels the old symbols.
The connection transformation law is proved in CoordinateChange.
-/
namespace Theory.EinsteinGeometry.Chart
noncomputable section
open Matrix Curvature Realization FirstOrderAction
open Lovelock (V Idx)

variable (P : Patch 4 F) (X : Chart)

def pull : Patch 4 F :=
  EinsteinGeometry.smooth (X.overlap.low P.g) (X.overlap.high P.inv) (X.overlap.symmetric P.symm)
    (X.overlap.inverse P.right)

def linear (X : Chart) : RealMat := atZero.mapMatrix X.overlap.J

theorem evaluation (T : Mat 4 F) :
    atZero.mapMatrix (X.overlap.low T) =
      X.linearᵀ * (point (X.f 0)).mapMatrix T * X.linear := by
  rw [CoordinateChange.Overlap.low,map_mul,map_mul]
  rfl

theorem metric_value :
    atZero.mapMatrix (X.pull P).g = X.linearᵀ * (point (X.f 0)).mapMatrix P.g * X.linear :=
  X.evaluation P.g

theorem einstein_value (hd : P.δ = D) :
    atZero.mapMatrix (X.pull P).G = X.linearᵀ * (point (X.f 0)).mapMatrix P.G * X.linear := by
  rw [← X.evaluation P.G]
  congr 1
  unfold Patch.G Patch.connection
  rw [hd]
  exact X.overlap.metric_einstein P.symm P.right

/-- Components of the derivative needed to cancel the old connection. -/
def hessian (p : V) (B : RealMat) : Hess :=
  fun a => Matrix.of fun i j =>
    -(∑ b, (∑ c, B c i * point p (P.connection c a b)) * B b j)

theorem hessian_symmetric (p : V) (B : RealMat) (a : Idx) :
    (hessian P p B a).IsSymm := by
  ext i j
  simp only [hessian,transpose_apply,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [P.torsion]
  ring

theorem cross (i a j : Idx) :
    atZero ((X.overlap.along P.connection i * X.overlap.J) a j) =
      -hessian P (X.f 0) X.linear a i j := by
  simp only [Matrix.mul_apply,CoordinateChange.Overlap.along,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,hessian,of_apply,neg_neg]
  rfl

theorem vanish (hd : P.δ = D)
    (e : ∀ a i j, atZero (D i (X.overlap.J a j)) = hessian P (X.f 0) X.linear a i j)
    (i : Idx) : atZero.mapMatrix ((X.pull P).connection i) = 0 := by
  have c : (X.pull P).connection = X.overlap.change P.connection := by
    unfold Patch.connection
    rw [hd]
    exact X.overlap.connection P.symm P.right
  have z : atZero.mapMatrix (dMat (D i) X.overlap.J +
      X.overlap.along P.connection i * X.overlap.J) = 0 := by
    ext a j
    rw [AlgHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply,map_add,dMat_apply,e,
      cross,add_neg_cancel,Matrix.zero_apply]
  rw [c,CoordinateChange.Overlap.change,map_mul,z,Matrix.mul_zero]

theorem stationary (hz : ∀ i, atZero.mapMatrix ((X.pull P).connection i) = 0)
    (i a b : Idx) : atZero (D i ((X.pull P).g a b)) = 0 := by
  have h := congrArg atZero.mapMatrix ((X.pull P).compatible i)
  have t : atZero.mapMatrix (((X.pull P).connection i)ᵀ) = 0 :=
    (congrArg Matrix.transpose (hz i)).trans transpose_zero
  rw [map_add,map_mul,map_mul,hz,t,Matrix.zero_mul,Matrix.mul_zero,add_zero] at h
  exact congrArg (fun M => M a b) h

def Adapted (p : V) (B : RealMat) :=
  X.f 0 = p ∧ X.linear = B ∧ NormalAt (X.pull P) atZero

/-- The image of the origin and the orthonormal basis at that point
are both prescribed. There is no global frame or preferred chart. -/
theorem normal_chart (hd : P.δ = D) (p : V) (B : RealMat)
    (fr : Null.Frame ((point p).mapMatrix P.g) B) :
    ∃ Y : Chart, Y.Adapted P p B := by
  obtain ⟨U,_,hu⟩ := fr.inverse
  obtain ⟨Y,hy,hb,he⟩ := exists_chart p B U hu _ (hessian_symmetric P p B)
  change Y.linear = B at hb
  have hv := Y.vanish P hd (by rw [hy,hb]; exact he)
  refine ⟨Y,hy,hb,?_,Y.stationary P hv⟩
  intro i j
  have hm := Y.metric_value P
  rw [hy,hb,fr] at hm
  have e := congrArg (fun M => M i j) hm
  simpa only [Null.metric,diagonal_apply,Lovelock.eta,Lovelock.sign] using! e

end
end Theory.EinsteinGeometry.Chart
