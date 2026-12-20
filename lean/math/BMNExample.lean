import math.BMNMatch
import Mathlib.Tactic.FinCases

/-!
# An exact four-letter spectrum at every coupling of the truncated operator
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix Real
def smallLevel (t : ℝ) := 12*t-48*t^2

theorem four_rows {u : Line 2} (hu : EvenLine u) (t : ℝ) :
    chain 2 t *ᵥ u = fun i => (4*t-16*t^2)*(u 0-u 1)*(if i.val = 1 then -2 else 1) := by
  have e : u 2 = u 0 := hu 0 (by decide)
  funext i
  simp only [chain,first,second,smul_mulVec,add_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,jump_apply]
  fin_cases i <;> norm_num [backward,forward,read] <;>
    simp [show (⟨2,by decide⟩ : Gap 2) = 2 from rfl,e] <;>
    ring

theorem four_levels (t b : ℝ) : TraceEnergy 2 t b ↔ b = 0 ∨ b = smallLevel t := by
  rw [trace_iff (by decide)]
  constructor
  · rintro ⟨u,hz,hu,e⟩
    rw [four_rows hu] at e
    have r (i : Gap 2) := congrFun e i
    have a := r 0
    have c := r 1
    simp at a c
    by_cases h : b = 0
    · exact Or.inl h
    right
    have d : u 0 - u 1 ≠ 0 := by
      intro z
      rw [z,mul_zero] at a
      rw [z,mul_zero] at c
      have p := (mul_eq_zero.mp a.symm).resolve_left h
      have q : u 1 = 0 := (mul_eq_zero.mp (by simpa using c.symm : b*u 1 = 0)).resolve_left h
      have s : u 2 = u 0 := hu 0 (by decide)
      apply hz
      funext i
      fin_cases i <;> exact (by first | exact p | exact q | exact s.trans p)
    apply mul_right_cancel₀ d
    unfold smallLevel
    linear_combination c - a
  · rintro (rfl|rfl)
    · have hu : EvenLine (fun _ : Gap 2 => 1) := by
        intro p hp
        rw [read_at _ hp,read_at _ (Nat.sub_le _ _)]
      refine ⟨_,fun z => one_ne_zero (congrFun z 0),hu,?_⟩
      rw [four_rows hu]
      funext i
      simp
    · let u : Line 2 := fun i => if i.val = 1 then -2 else 1
      have hu : EvenLine u := by
        intro p hp
        rw [read_at _ hp,read_at _ (Nat.sub_le _ _)]
        simp only [u,show 2-p = 1 ↔ p = 1 by omega]
      refine ⟨u,fun z => one_ne_zero (congrFun z 0),hu,?_⟩
      rw [four_rows hu]
      funext i
      simp [u,smallLevel]
      ring

theorem match_small (t : ℝ) : prediction 2 1 t = smallLevel t := by
  have e : angle 2 1 = π/3 := by norm_num [angle]
  rw [prediction,e,eigen,shift,show sin (π/3)^4 = (sin (π/3)^2)^2 by ring,
    sq_sin_pi_div_three,cos_pi_div_three,smallLevel]
  push_cast
  ring

end
end Theory.PlaneWave
