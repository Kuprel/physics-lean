import math.D3Hook
import math.D3Minors
import math.D3Retention
import math.TraceExclusion

/-!
# Overlap of the one-column operator and the single particle

Both projections matter. One removes the trace coordinate from the
column. The other removes products of lower traces from the power
sum. Compute their signed pairing and the normalized squared overlap.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock Submodule
open scoped InnerProductSpace

variable {N k : ℕ}

def traceInput (d : 1 < k) (h : k ≤ N) : constrained N :=
  (solve N).symm ⟨Slater.normalized N k,normalized_mem d h⟩

theorem trace_expand (d : 1 < k) (h : k ≤ N) :
    expand N (traceInput d h).val = Slater.normalized N k := by
  change (solve N (traceInput d h)).val = _
  rw [traceInput,LinearEquiv.apply_symm_apply]

variable [NeZero N]

theorem trace_image (d : 1 < k) (h : k ≤ N) :
    transform N (vector N (traceInput d h)) = Slater.single N k := by
  apply (MatrixOscillator.unitary N).injective
  rw [unitary_image,unitary_apply,single_image d h]
  apply congrArg (particleVector N)
  apply Subtype.ext
  rw [correspondence_apply,diagonal,trace_expand]

theorem pairing (d : 1 < k) (h : k ≤ N) :
    ⟪boundary N k h,Slater.single N k⟫_ℂ = (-1:ℂ)^(k-1) * ((k:ℂ) / Slater.mass N k) := by
  rw [← image_column,← trace_image d h,LinearIsometryEquiv.inner_map_map,
    Sea.remove,inner_orthogonalProjectionOnto_eq_of_mem_right]
  apply mul_right_cancel₀ (show ⟪embed (sea N),embed (sea N)⟫_ℂ ≠ 0 from
    mt inner_self_eq_zero.mp (sea_vector_ne N))
  refine (gram (columnTable N k h) (traceInput d h).val).trans ?_
  rw [trace_expand,Slater.normalized,map_smul,inner_smul_right,column_pair h (by omega)]
  ring

def overlap (N k : ℕ) [NeZero N] (h : k ≤ N) : ℝ :=
  ‖⟪boundary N k h,Slater.single N k⟫_ℂ‖^2 /
    (‖boundary N k h‖^2 * ‖Slater.single N k‖^2)

theorem exact_overlap (d : 1 < k) (h : k ≤ N) :
    overlap N k h = 1 / (retained N k * (N.descFactorial k:ℝ) * Slater.mass N k) := by
  have q := mass_pos (n := N) (p := k) (by omega) (by omega)
  have p : 0 < retained N k := lt_trans (by norm_num) (third d h)
  have b : 0 < (N.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr h
  have u : 0 < (k:ℝ) := by positivity
  rw [overlap,pairing d,boundary_norm,single_norm _ d,twoPoint_eq h d,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,one_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos q]
  field_simp

end
end Theory.Giant.Sea
