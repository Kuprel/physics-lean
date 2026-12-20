import math.Schwarzschild

/-!
# Static spherical metrics with one unknown function

Use the time and radial block diag(−f,1/f) and a round angular block.
Here k and l denote half of the first and second radial derivatives
of f. The curvature calculation imposes no vacuum equation.
-/

namespace Theory.EventGeometry.Spherical
noncomputable section
open Matrix Curvature

variable {A : Type*} [CommRing A]

def metric (r f fi s : A) : Matrix (Fin 4) (Fin 4) A :=
  !![-f,0,0,0; 0,fi,0,0; 0,0,r^2,0; 0,0,0,r^2*s^2]

def inverse (u f fi cs : A) : Matrix (Fin 4) (Fin 4) A :=
  !![-fi,0,0,0; 0,f,0,0; 0,0,u^2,0; 0,0,0,u^2*cs^2]

def connection (r u f fi s co cs k : A) : Fin 4 → Matrix (Fin 4) (Fin 4) A :=
  ![!![0,k*fi,0,0; k*f,0,0,0; 0,0,0,0; 0,0,0,0],
    !![k*fi,0,0,0; 0,-(k*fi),0,0; 0,0,u,0; 0,0,0,u],
    !![0,0,0,0; 0,0,-(r*f),0; 0,u,0,0; 0,0,0,co*cs],
    !![0,0,0,0; 0,0,0,-(r*f*s^2); 0,0,0,-(s*co); 0,u,co*cs,0]]

def sectional (u f k l : A) : Matrix (Fin 4) (Fin 4) A :=
  !![0,-l,-(k*u),-(k*u); -l,0,-(k*u),-(k*u);
    -(k*u),-(k*u),0,(1-f)*u^2; -(k*u),-(k*u),(1-f)*u^2,0]

variable {r u f fi s co cs k l : A}

theorem symmetric (i j : Fin 4) : sectional u f k l i j = sectional u f k l j i := by
  fin_cases i <;> fin_cases j <;> simp [sectional]

theorem inverse_rule (hu : r*u = 1) (hf : f*fi = 1) (hs : s*cs = 1) :
    metric r f fi s * inverse u f fi cs = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric,inverse,Matrix.mul_apply,Fin.sum_univ_four] <;> grind

theorem torsion : TorsionFree (connection r u f fi s co cs k) := by
  intro i j m
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [connection]

variable [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A}

structure Chart (δ : Fin 4 → Derivation ℝ A A) (r u f fi s co cs k l : A) : Prop
    extends Schwarzschild.Chart 0 r u s co cs δ where
  unit : f*fi = 1
  first : ∀ i, δ i f = if i = 1 then 2*k else 0
  second : ∀ i, δ i k = if i = 1 then l else 0

namespace Chart
variable (h : Chart δ r u f fi s co cs k l)
include h

theorem inv_deriv (i : Fin 4) :
    δ i fi = if i = 1 then -(2*k*fi^2) else 0 := by
  rw [Schwarzschild.deriv_inv _ h.unit,h.first]
  split_ifs <;> ring

theorem compatible :
    Compatible δ (connection r u f fi s co cs k) (metric r f fi s) := by
  have a := h.radius_unit
  have b := h.sine_unit
  have e := h.unit
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [connection,metric,Matrix.mul_apply,Fin.sum_univ_four,Derivation.leibniz,
      Derivation.leibniz_pow,h.radius,h.sine,h.first,h.inv_deriv] <;> grind

theorem levi :
    leviCivita δ (metric r f fi s) (inverse u f fi cs) = connection r u f fi s co cs k := by
  have a : (metric r f fi s)ᵀ = metric r f fi s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [metric]
  funext i
  exact (leviCivita_unique δ _ _ _ a
    (inverse_rule h.radius_unit h.unit h.sine_unit) torsion h.compatible i).symm

end Chart
end
end Theory.EventGeometry.Spherical
