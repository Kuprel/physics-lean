import math.JointShellLaplacian
import math.JointShellRadial

/-!
# The same operator on a radial mass mixture

All four directions use the same scalar derivative formula. Their
squared projections sum to the squared radius, so a single application
of the Laplacian increases the mass power by two.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

open RadialShell

def distance (t : ℝ) (x : Vec) := √((1+t)^2 + ‖x‖^2)
def mixture (μ : Measure ℝ) (k : ℕ) (t : ℝ) (x : Vec) := moment μ k 0 (distance t x)

theorem distance_pos (q : 0 < t) (x : Vec) : 0 < distance t x := by
  unfold distance
  positivity

theorem distance_sq (t : ℝ) (x : Vec) : distance t x ^ 2 = (1+t)^2 + ‖x‖^2 :=
  sq_sqrt (by positivity)

theorem temporal (t s : ℝ) (x : Vec) :
    distance (t+s) x = radius (distance t x) (1+t) s := by
  rw [radius,distance_sq,distance]
  congr 1
  ring

theorem spatial (t s : ℝ) (x : Vec) (i : Fin 3) :
    distance t (x + s • axis i) = radius (distance t x) (x i) s := by
  have e : ‖axis i‖ = 1 := by simp [axis]
  rw [radius,distance_sq,distance,norm_add_sq_real,real_inner_smul_right,coord,
    norm_smul,e,Real.norm_eq_abs,mul_one,sq_abs]
  congr 1
  ring

theorem invariant (d : MassUV.Law F μ) (k : ℕ) (q : 0 < t) (x : Vec) :
    laplacian (mixture μ k) t x = mixture μ (k+2) t x := by
  have p := distance_pos q x
  have v := radial_sum d k p
  unfold laplacian mixture
  simp only [temporal,spatial,radial_second d k p,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.sum_div,coord_sq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [distance_sq] at v
  push_cast
  linarith only [v]

end
end Theory.JointShell
