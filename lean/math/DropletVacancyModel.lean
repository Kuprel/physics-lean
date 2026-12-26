import math.DropletVacancyBasis
import math.DropletVacancyPositive
import math.DropletCellModel

/-!
# A simultaneous realization of all projected vacancy states

Use orthogonal coordinates labelled by charge. Restoring the
common oscillator gives the plane mass on each charge. Only the
charge-one vector inside the allowed range vanishes.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace

variable {N m i j k : ℕ}

def mode (N k : ℕ) : Cell.Space :=
  lp.single 2 k (Real.sqrt (weight N k):ℂ)

def project (N : ℕ) := assign N (mode N)

theorem projected (h : k ≤ N) : project N (column N k) = mode N k :=
  assign_column h _

theorem mode_sq (h : k ≤ N) : ‖mode N k‖^2 = weight N k := by
  rw [mode,lp.norm_single (by norm_num),Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (weight_nonneg h)]

theorem projection_sq (h : k ≤ N) : powers (project N) k = weight N k := by
  rw [powers,projected h,mode_sq h]

theorem survives (h : k ≤ N) : project N (column N k) ≠ 0 ↔ k ≠ 1 := by
  rw [← norm_ne_zero_iff,← sq_pos_iff,projected h,mode_sq h]
  constructor
  · intro w d
    subst k
    exact w.ne' (weight_one h)
  exact fun d => weight_positive h d

theorem preserves (n : 0 < N) : Preserves (project N) :=
  (preserves_iff n _).mpr fun _ h => projection_sq h

theorem mode_orthogonal (d : i ≠ j) (N : ℕ) :
    ⟪mode N i,mode N j⟫_ℂ = 0 := by
  simp [mode,lp.inner_single_left,lp.single_apply,Pi.single_eq_of_ne d]

theorem projected_orthogonal (d : i ≠ j) (N : ℕ) :
    ⟪project N (state N i),project N (state N j)⟫_ℂ = 0 := by
  rcases le_or_gt i N with h|h
  · rcases le_or_gt j N with t|t
    · rw [project,assign_state h,assign_state t,mode_orthogonal (by omega)]
    rw [outside t,map_zero,inner_zero_right]
  rw [outside h,map_zero,inner_zero_left]

theorem layer_orthogonal (d : i ≠ j) (N r : ℕ) :
    ⟪layer (project N) (state N i) r,layer (project N) (state N j) r⟫_ℂ = 0 := by
  rw [layer,layer,shift_state,shift_state,inner_smul_left,inner_smul_right,
    projected_orthogonal (by omega)]
  ring

theorem restore_single (n : 0 < N) (h : m ≤ N) :
    Cell.mass (restore (project N) (state N m)) = m.factorial := by
  have d := Nat.sub_le N m
  have t := (preserves n) (N-m) d
  rwa [raw_mass d,raw,ite_eq_left d,column,Nat.sub_sub_self h] at t

end
end Theory.Droplet.Vacancy
