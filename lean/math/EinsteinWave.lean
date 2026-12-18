import math.EinsteinLowDimension

/-!
# An exact family of wave metrics in four dimensions

In coordinates (u,v,x,y) take 2 du dv + dx² + dy² + 2H du²
with ∂ᵥH = 0. The factor 2 keeps the connection coefficients integral.
There is no expansion in the amplitude. All matrix products are taken
in the full coordinate algebra.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature FirstOrderAction

structure Wave (A : Type*) [CommRing A] [Algebra ℝ A] where
  δ : Fin 4 → Derivation ℝ A A
  commute : Commuting δ
  H : A
  parallel : δ 1 H = 0

namespace Wave
variable {A : Type*} [CommRing A]

def metric (H : A) : Mat 4 A :=
  !![H+H,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1]

def inverse (H : A) : Mat 4 A :=
  !![0,1,0,0; 1,-(H+H),0,0; 0,0,1,0; 0,0,0,1]

theorem symmetric (H : A) : (metric H)ᵀ = metric H := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem cancel (H : A) : metric H * inverse H = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric,inverse,Matrix.mul_apply,Fin.sum_univ_four]

def block (x y z : A) : Mat 4 A :=
  !![0,0,0,0; x,0,y,z; -y,0,0,0; -z,0,0,0]

theorem product (x y z a b c : A) :
    block x y z * block a b c = block (-(y*b+z*c)) 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,Matrix.mul_apply,Fin.sum_univ_four]
  ring

theorem difference (x y z a b c : A) :
    block x y z - block a b c = block (x-a) (y-b) (z-c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block] <;> abel

theorem compatible_block (H x y z : A) :
    (block x y z)ᵀ * metric H + metric H * block x y z =
      !![x+x,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,metric,Matrix.mul_apply,Fin.sum_univ_four]

variable [Algebra ℝ A]

theorem derivative (D : Derivation ℝ A A) (x y z : A) :
    dMat D (block x y z) = block (D x) (D y) (D z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

variable (W : Wave A)

def patch : Patch 4 A :=
  ⟨W.δ,W.commute,metric W.H,inverse W.H,symmetric _,cancel _⟩

def symbols (i : Fin 4) := block (W.δ i W.H) (if i = 0 then W.δ 2 W.H else 0)
  (if i = 0 then W.δ 3 W.H else 0)

theorem torsion : TorsionFree W.symbols := by
  intro c a b
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [symbols,block,W.parallel]

theorem compatible : Compatible W.δ W.symbols (metric W.H) := by
  intro c
  rw [symbols,compatible_block]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric]

theorem connection : W.patch.connection = W.symbols :=
  ((W.patch.only_connection _).mp ⟨W.torsion,W.compatible⟩).symm

theorem commute_symbols (i j : Fin 4) : W.symbols i * W.symbols j = W.symbols j * W.symbols i := by
  rw [symbols,symbols,product,product,mul_comm,mul_comm (if i = 0 then W.δ 3 W.H else 0)]

def transverse (j c d : Fin 4) :=
  (if d = 0 then W.δ c (W.δ j W.H) else 0) - (if c = 0 then W.δ d (W.δ j W.H) else 0)

theorem curvature_block (c d : Fin 4) :
    curvature W.patch.δ W.patch.connection c d =
      block 0 (W.transverse 2 c d) (W.transverse 3 c d) := by
  rw [W.connection,curvature,W.commute_symbols,add_sub_cancel_right]
  change dMat (W.δ c) _ - dMat (W.δ d) _ = _
  rw [symbols,symbols,derivative,derivative,difference,W.commute c d,sub_self]
  simp only [transverse,apply_ite (W.δ c),apply_ite (W.δ d),map_zero]

end Wave
end
end Theory.EinsteinGeometry
