import math.BMNDiagramUniform
import math.BMNDiagramCharts
import math.BMNDiagramCube
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Adding the five choices of largest Schwinger parameter
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Real Set MeasureTheory

def outer (r e : ℝ) (x : Point) :=
  kernel r e (tree 1 x.1.1 x.1.2 x.2.1 x.2.2) (forest 1 x.1.1 x.1.2 x.2.1 x.2.2)

def central (r e : ℝ) (x : Point) :=
  kernel r e (tree x.1.1 x.1.2 x.2.1 x.2.2 1) (forest x.1.1 x.1.2 x.2.1 x.2.2 1)

/-- Four choices of an outer line, related by graph symmetry, plus
the chart in which the central line is the largest. -/
def density (r e : ℝ) (x : Point) :=
  ((1+x.1.1^(r*e)+x.1.2^(r*e)+x.2.1^(r*e))*x.2.2^e)*outer r e x +
    x.2.2^(r*e)*central r e x

theorem density_measurable (r e : ℝ) : Measurable (density r e) := by
  unfold density outer central kernel tree forest
  fun_prop

variable {x : Point} {r e : ℝ}

theorem density_bound (h : inside x) (hr : r ∈ Icc (0:ℝ) 1)
    (he : e ∈ Icc (0:ℝ) (1/24)) : ‖density r e x‖ ≤ major x := by
  have a := outer_sector h
  have b := central_sector h
  let y := product x^(-(7:ℝ)/8)
  have hy : 0 ≤ y := rpow_nonneg (product_mem h).1.le _
  have u : 0 ≤ outer r e x := a.nonneg r e
  have v : 0 ≤ central r e x := b.nonneg r e
  have w : outer r e x ≤ 8*y := a.bound h hr he
  have z : central r e x ≤ 8*y := b.bound h hr he
  have p := he.1
  have l := mul_nonneg hr.1 he.1
  rcases h with ⟨⟨ia,ja⟩,⟨ib,jb⟩,⟨ic,jc⟩,⟨id,jd⟩⟩
  rw [Real.norm_eq_abs,density,abs_of_nonneg (by positivity)]
  have t : 1+x.1.1^(r*e)+x.1.2^(r*e)+x.2.1^(r*e) ≤ 4 := by
    linarith [rpow_le_one ia.le ja l,rpow_le_one ib.le jb l,rpow_le_one ic.le jc l]
  calc
    _ ≤ (4*1)*(8*y)+1*(8*y) :=
      add_le_add (mul_le_mul (mul_le_mul t (rpow_le_one id.le jd p) (by positivity)
        (by norm_num)) w u (by norm_num))
        (mul_le_mul (rpow_le_one id.le jd l) z v zero_le_one)
    _ = _ := by unfold major y; ring

end
end Theory.PlaneWave.Diagram
