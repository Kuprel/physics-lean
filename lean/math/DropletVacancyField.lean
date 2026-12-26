import math.DropletVacancyGeometry
import math.DropletVacancyIsometry

/-!
# The centered observable descends to the physical states

Only charge one is lost in the finite vacancy space. Harmonic
orders at least two kill that state before projection. Consequently
the induced field is well defined on arbitrary linear combinations.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset

variable {N k q : ℕ}

def lift (N : ℕ) : Cell.Space →ₗ[ℂ] Hole N where
  toFun x := ∑ k ∈ range (N+1), (x k / (Real.sqrt (weight N k):ℂ)) • column N k
  map_add' x y := by simp [add_div,add_smul,sum_add_distrib]
  map_smul' c x := by simp [FunLike.coe_smul,Finset.smul_sum,smul_smul,mul_div_assoc]

def field (N q : ℕ) : Module.End ℂ Cell.Space :=
  (project N).comp ((observable N q).comp (lift N))

theorem lift_column (h : k ≤ N) (d : k ≠ 1) :
    lift N (project N (column N k)) = column N k := by
  rw [projected h]
  change ∑ j ∈ range (N+1), (mode N k j / (Real.sqrt (weight N j):ℂ)) • column N j = _
  rw [sum_eq_single_of_mem k (mem_range_succ_iff.mpr h)]
  · have a := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_positive h d)).ne'
    simp [mode,a]
  intro j _ ne
  simp [mode,lp.single_apply,Pi.single_eq_of_ne ne]

theorem projected_one (n : 0 < N) : project N (column N 1) = 0 := by
  rw [projected n,mode,weight_one n]
  simp

theorem above (h : k ≤ N) (d : k < q) : observable N q (column N k) = 0 := by
  rw [observable,LinearMap.smul_apply,column,moment_state,outside (by omega : N < N-k+q)]
  simp

theorem descends_column (u : 2 ≤ q) (h : k ≤ N) :
    field N q (project N (column N k)) = project N (observable N q (column N k)) := by
  by_cases b : k = 1
  · subst k
    rw [projected_one h,map_zero,above h (by omega),map_zero]
  rw [field,LinearMap.comp_apply,LinearMap.comp_apply,lift_column h b]

theorem descends (u : 2 ≤ q) (x : Hole N) :
    field N q (project N x) = project N (observable N q x) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  apply sum_congr rfl
  intro m h
  have t := descends_column u (Nat.sub_le N m)
  rw [column,Nat.sub_sub_self (mem_range_succ_iff.mp h)] at t
  rw [t]

theorem stable (u : 2 ≤ q) {x y : Hole N} (e : project N x = project N y) :
    project N (observable N q x) = project N (observable N q y) := by
  rw [← descends u,← descends u,e]

theorem field_column (u : 2 ≤ q) (h : k ≤ N) (d : q ≤ k) :
    field N q (project N (column N k)) =
      (harmonic N q / unit N q) • project N (column N (k-q)) := by
  rw [descends u,observable_column h d,map_smul]

end
end Theory.Droplet.Vacancy
