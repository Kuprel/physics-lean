import math.DropletCellPositive
import math.DropletCellTranslation
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Vacuum prescription for the harmonic two-point powers

Assume that restoring the common Gaussian coordinate gives the
occupied commutator trace. This fixes all the centered norms. An
orthogonal sequence realizes the prescription simultaneously.
This is a claim about two-point data only.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {N : ℕ} {w : ℕ → ℝ} {v : ℕ → H}

structure Model (N : ℕ) (w : ℕ → ℝ) (v : ℕ → H) : Prop where
  disk : Disk N w
  trace : ∀ q, mass (translated (width N) v q) = total w q

theorem model_iff (h : 0 < N) :
    Model N w v ↔ w = filled N ∧ powers v = centered N := by
  constructor
  · intro m
    refine ⟨m.disk.unique,recover.mp ?_⟩
    rw [← translate h,← m.disk.unique]
    exact funext m.trace
  rintro ⟨rfl,t⟩
  refine ⟨filling N,?_⟩
  have e : (fun q => mass (translated (width N) v q)) = total (filled N) := by
    rw [translate h]
    exact recover.mpr t
  exact congrFun e

abbrev Space := lp (fun _ : ℕ => ℂ) 2

def mode (N q : ℕ) : Space := lp.single 2 q (Real.sqrt (centered N q) : ℂ)

theorem mode_orthogonal {p q : ℕ} (d : p ≠ q) (N : ℕ) :
    ⟪mode N p,mode N q⟫_ℂ = 0 := by
  simp [mode,lp.inner_single_left,lp.single_apply,Pi.single_eq_of_ne d]

theorem realization (h : 2 ≤ N) : Model N (filled N) (mode N) := by
  refine (model_iff (by omega)).mpr ⟨rfl,?_⟩
  funext q
  rw [powers,mode,lp.norm_single (by norm_num),Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (nonnegative h q)]

theorem centered_zero (N : ℕ) : centered N 0 = (N:ℝ)^2 := by
  simp [centered,shift,(filling N).count]

theorem centered_one (h : 0 < N) : centered N 1 = 0 := by
  rw [split,Finset.sum_range_one,part,endPart]
  simp
  right
  field_simp
  ring

theorem no_dipole (h : 0 < N) (m : Model N w v) : v 1 = 0 := by
  have e := congrFun ((model_iff h).mp m).2 1
  rw [powers,centered_one h,sq_eq_zero_iff,norm_eq_zero] at e
  exact e

end
end Theory.Droplet.Cell
