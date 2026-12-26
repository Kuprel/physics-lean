import Mathlib
import math.Irreducible

/-!
# A continuous family of boosts on Euclidean four-space

The last slot is time. The map is symmetric for the ordinary
Euclidean inner product and preserves the Minkowski square.
-/
namespace Theory.BoostAxis
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

open scoped InnerProductSpace
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev End := V →L[ℝ] V

def entry (i j : Fin 4) : End :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

def B (s : ℝ) : End :=
  1 + (cosh s - 1) • (entry 0 0 + entry 3 3) + sinh s • (entry 0 3 + entry 3 0)

theorem continuous_B : Continuous B := by unfold B; fun_prop

theorem entry_apply (i j k : Fin 4) (x : V) :
    entry i j x k = if i = k then x j else 0 := by
  change (x j • EuclideanSpace.single i (1:ℝ) : V) k = _
  by_cases h : i = k <;> simp [h]

theorem first (s : ℝ) (x : V) : B s x 0 = cosh s * x 0 + sinh s * x 3 := by
  simp [B,entry_apply]
  ring

theorem second (s : ℝ) (x : V) : B s x 1 = x 1 := by simp [B,entry_apply]

theorem third (s : ℝ) (x : V) : B s x 2 = x 2 := by simp [B,entry_apply]

theorem last (s : ℝ) (x : V) : B s x 3 = cosh s * x 3 + sinh s * x 0 := by
  simp [B,entry_apply]
  ring

theorem B_zero : B 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  fin_cases i <;> simp [first,second,third,last]

theorem B_add (r s : ℝ) : B (r+s) = B r * B s := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  change B (r+s) x i = B r (B s x) i
  fin_cases i <;> simp [first,second,third,last,Real.cosh_add,Real.sinh_add] <;> ring

def unit (s : ℝ) : Endˣ :=
  ⟨B s,B (-s),by rw [← B_add,add_neg_cancel,B_zero],by rw [← B_add,neg_add_cancel,B_zero]⟩

theorem continuous_unit : Continuous unit :=
  Units.continuous_iff.mpr ⟨continuous_B,continuous_B.comp continuous_neg⟩

theorem inner_shift (s : ℝ) (x y : V) : ⟪B s x,y⟫_ℝ = ⟪x,B s y⟫_ℝ := by
  simp only [PiLp.inner_apply,Fin.sum_univ_four,Real.inner_apply,first,second,third,last]
  ring

end
end Theory.BoostAxis
