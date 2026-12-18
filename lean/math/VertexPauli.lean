import math.VertexContraction

/-!
# Extracting the Pauli coefficient

Here x and y multiply the outgoing and incoming electron denominators.
Their interchange preserves the integration triangle and denominator.
-/
namespace Theory.FormFactor.Loop
noncomputable section
open QEDScattering Matrix

variable {m : ℝ} {p k : Four} {u v : Spinor}

theorem mixed (h : External m p k u v) (a : Four) :
    sandwich u v (G p * G a * G k) =
      2*m*(g p a + g k a)*S u v - (2*g p k + (m:ℂ)^2)*J a u v := by
  have l : sandwich u v (G k) = m * S u v := by simpa [S] using h.outgoing 1
  rw [shift p a,sub_mul,smul_mul_assoc,one_mul,mul_assoc,shift p k,mul_sub,
    mul_smul_comm,mul_one,← mul_assoc,show G a * G k = _ from eq_sub_of_add_eq' (clifford k a),
    sandwich_sub,sandwich_sub,h.incoming,sandwich_sub,h.outgoing,scalar,scalar,scalar,l,S,J]
  ring

theorem same_in (h : External m p k u v) (a : Four) :
    sandwich u v (G p * G a * G p) =
      2*m*g p a*S u v - (m:ℂ)^2*J a u v := by
  rw [h.incoming,shift p a,sandwich_sub,scalar,h.incoming,S,J]
  ring

theorem same_out (h : External m p k u v) (a : Four) :
    sandwich u v (G k * G a * G k) =
      2*m*g k a*S u v - (m:ℂ)^2*J a u v := by
  rw [mul_assoc,h.outgoing,show G a * G k = _ from eq_sub_of_add_eq' (clifford k a),
    sandwich_sub,scalar,h.outgoing,S,J]
  ring

theorem outer (h : External m p k u v) (a : Four) :
    sandwich u v (G k * G a * G p) = (m:ℂ)^2*J a u v := by
  rw [h.incoming,h.outgoing,J]
  ring

def leg (k p : Four) (x y : ℝ) := (1-x) • k - y • p

theorem leg_G (k p : Four) (x y : ℝ) :
    G (leg k p x y) = (1-(x:ℂ)) • G k - (y:ℂ) • G p := by
  rw [leg,G_sub,G,G,G,G,Soft.slash_smul,Soft.slash_smul,QED.real_smul_matrix,
    QED.real_smul_matrix,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem leg_g (k p a : Four) (x y : ℝ) :
    g (leg k p x y) a = (1-x)*g k a - y*g p a := by
  simp only [leg,g,QED.dot_expand,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem swap (a b : Four) : g a b = g b a := by
  simp only [g,QED.dot_expand]
  congr 2
  ring

def centered (m : ℝ) (p k a : Four) (x y : ℝ) :=
  numerator m (leg k p x y) a (leg p k y x)

def diracCoeff (m : ℝ) (p k : Four) (x y : ℝ) : ℂ :=
  2*(1-x)*(1-y)*(2*g p k + m^2) - 2*m^2*(1+x*(1-x)+y*(1-y)+x*y)

def scalarCoeff (x y : ℝ) : ℂ := x + y - (1+(x:ℂ)+y)*x

theorem reduction (h : External m p k u v) (a : Four) (x y : ℝ) :
    sandwich u v (centered m p k a x y) =
      diracCoeff m p k x y * J a u v +
      4*m*(scalarCoeff x y*g k a + scalarCoeff y x*g p a)*S u v := by
  rw [centered,contraction,swap a (leg _ _ _ _),leg_g,leg_g,leg_G,leg_G]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sandwich_sub,sandwich_add,
    scalar,mixed h,same_in h,same_out h,outer h]
  unfold diracCoeff scalarCoeff J S
  ring

/-- The Pauli numerator, before the loop factor and Wick rotation. -/
def spinCoeff (m t : ℝ) : ℝ := -4*m^2*t*(1-t)

theorem pauli_coefficient (hm : 0 < m) (h : External m p k u v) (a : Four) (x y : ℝ)
    (d : ℂ) :
    (sandwich u v (centered m p k a x y) + sandwich u v (centered m p k a y x))/2 +
      d * J a u v =
    sandwich u v (vertex m (k-p) a
      (diracCoeff m p k x y + d - spinCoeff m (x+y)) (spinCoeff m (x+y))) := by
  rw [reduction h,reduction h,vertex,sandwich_add,scalar,scalar,gordon hm h]
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold spinCoeff J scalarCoeff diracCoeff
  push_cast
  field_simp
  ring

end
end Theory.FormFactor.Loop
