import math.BMNDiagramProjective

/-!
# Deriving the two graph polynomials from the quadratic action
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

/-- In the direction of the external unit vector. For transverse
components the same quadratic form occurs with zero source. -/
theorem propagators (i j m b a k l : ℝ) :
    i*k^2+j*(k-1)^2+m*l^2+b*(l-1)^2+a*(k-l)^2 =
      (i+j+a)*k^2-2*a*k*l+(m+b+a)*l^2-2*j*k-2*b*l+(j+b) := by ring

theorem quadratic (i j m b a : ℝ) :
    tree i j m b a = (i+j+a)*(m+b+a)-a^2 ∧
    forest i j m b a = (j+b)*tree i j m b a -
      ((m+b+a)*j^2+2*a*j*b+(i+j+a)*b^2) := by
  unfold tree forest
  constructor <;> ring

theorem homogeneous (i j m b a t : ℝ) :
    tree (t*i) (t*j) (t*m) (t*b) (t*a) = t^2*tree i j m b a ∧
    forest (t*i) (t*j) (t*m) (t*b) (t*a) = t^3*forest i j m b a := by
  unfold tree forest
  constructor <;> ring

theorem graph_symmetry (i j m b a : ℝ) :
    (tree i j m b a,forest i j m b a) = (tree j i b m a,forest j i b m a) ∧
    (tree i j m b a,forest i j m b a) = (tree m b i j a,forest m b i j a) ∧
    (tree i j m b a,forest i j m b a) = (tree b m j i a,forest b m j i a) := by
  unfold tree forest
  simp only [Prod.mk.injEq]
  constructor
  · constructor <;> ring
  · constructor <;> constructor <;> ring

end
end Theory.PlaneWave.Diagram
