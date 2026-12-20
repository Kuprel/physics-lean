import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two projective charts for the finite five-propagator integral
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Real Set

/-- The two Symanzik polynomials with unit external momentum squared.
The last variable labels the central line. -/
def tree (i j m b a : ℝ) := (i+j)*(m+b)+a*(i+j+m+b)
def forest (i j m b a : ℝ) := i*j*(m+b)+m*b*(i+j)+a*(i+m)*(j+b)

/-- On each chart the largest of five Schwinger parameters is one.
All four remaining coordinates belong to (0,1]. -/
abbrev Point := (ℝ × ℝ) × (ℝ × ℝ)
def inside (x : Point) := x.1.1 ∈ Ioc (0:ℝ) 1 ∧ x.1.2 ∈ Ioc (0:ℝ) 1 ∧
  x.2.1 ∈ Ioc (0:ℝ) 1 ∧ x.2.2 ∈ Ioc (0:ℝ) 1
def product (x : Point) := x.1.1*x.1.2*(x.2.1*x.2.2)

structure Sector (x : Point) (U F : ℝ) : Prop where
  pos : 0 < U
  upper : U ≤ 8
  forest_pos : 0 < F
  lower : product x^3 ≤ (U*F)^4

theorem common_lower {a b c d y : ℝ} (u : 0 < a) (v : 0 < b)
    (w : 0 < c) (t : 0 < d) (p : a*b*c ≤ y) (q : a*b*d ≤ y)
    (r : a*c*d ≤ y) (s : b*c*d ≤ y) :
    product ((a,b),(c,d))^3 ≤ y^4 := by
  have k : 0 ≤ y := le_trans (by positivity) p
  calc
    _ = (a*b*c)*(a*b*d)*(a*c*d)*(b*c*d) := by unfold product; dsimp; ring
    _ ≤ y*y*y*y := by gcongr
    _ = _ := by ring

theorem tree_upper {a b c d f : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) 1) (hc : c ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    (hf : f ∈ Ioc (0:ℝ) 1) : tree a b c d f ≤ 8 := by
  obtain ⟨a₀,a₁⟩ := ha
  obtain ⟨b₀,b₁⟩ := hb
  obtain ⟨c₀,c₁⟩ := hc
  obtain ⟨d₀,d₁⟩ := hd
  obtain ⟨f₀,f₁⟩ := hf
  exact le_trans (show tree a b c d f ≤ tree 1 1 1 1 1 by unfold tree; gcongr)
    (by norm_num [tree])

theorem product_mem {x : Point} (h : inside x) : product x ∈ Ioc (0:ℝ) 1 := by
  rcases h with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨i,j⟩⟩
  refine ⟨by unfold product; positivity,?_⟩
  calc
    product x ≤ 1*1*(1*1) := by unfold product; gcongr
    _ = 1 := by norm_num

end
end Theory.PlaneWave.Diagram
