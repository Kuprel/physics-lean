import math.NeutrinoTwo

/-!
# Exact conversion under a real two-level Hamiltonian

Write the traceless part in polar coordinates. The same transition
amplitude as in vacuum then gives the full time dependence. The
maximum over nonnegative propagation lengths is attained, including
the case of a multiple eigenvalue.
-/
namespace Theory.Neutrino
open Matrix YukawaSpectrum
open Real (sin cos)
noncomputable section

def block (a d b : ℝ) : Mat 2 :=
  !![((a-d:ℝ):ℂ),b;b,((a+d:ℝ):ℂ)]

theorem linear_combination_form (θ : ℝ) (f : Fin 2 → ℝ) :
    hamiltonian (rotation θ) f =
      block ((f 0 + f 1)/2) ((f 1 - f 0)/2 * cos (2*θ)) ((f 1 - f 0)/2 * sin (2*θ)) := by
  have e : (cos θ:ℂ)^2 + (sin θ:ℂ)^2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [Real.cos_two_mul,Real.sin_two_mul,hamiltonian,rotation]
  generalize cos θ = x at *
  generalize sin θ = y at *
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two,mul_diagonal,mul_diagonal,
    conjTranspose_apply,conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [block] <;>
    first | ring1 | linear_combination (f 0:ℂ) * e | linear_combination (f 1:ℂ) * e

def gap (d b : ℝ) := ‖(⟨d,b⟩ : ℂ)‖
def angle (d b : ℝ) := Complex.arg (⟨d,b⟩ : ℂ) / 2
def depth (d b : ℝ) := b^2 / (d^2+b^2)

theorem polar (d b : ℝ) :
    gap d b * cos (2*angle d b) = d ∧ gap d b * sin (2*angle d b) = b := by
  rw [angle,mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact ⟨Complex.norm_mul_cos_arg _,Complex.norm_mul_sin_arg _⟩

theorem gap_sq (d b : ℝ) : gap d b ^ 2 = d^2 + b^2 := by
  rw [gap,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sq]

theorem spectrum (a d b : ℝ) :
    block a d b = hamiltonian (rotation (angle d b)) ![a-gap d b,a+gap d b] := by
  rw [linear_combination_form]
  simp only [cons_val_zero,cons_val_one,
    show (a-gap d b+(a+gap d b))/2 = a by ring,
    show (a+gap d b-(a-gap d b))/2 = gap d b by ring,(polar d b).1,(polar d b).2]

theorem matter_probability (a d b L : ℝ) :
    prob (block a d b) L 0 1 = depth d b * sin (gap d b * L)^2 := by
  rw [spectrum,prob,transition,norm_mul,Complex.norm_real,Real.norm_eq_abs,phase_difference,
    mul_pow,sq_abs,mul_pow 2,sq_abs]
  simp only [cons_val_zero,cons_val_one,show ((a+gap d b)*L - (a-gap d b)*L)/2 = gap d b * L by ring]
  by_cases h : gap d b = 0
  · simp [h]
  have e : depth d b = sin (2*angle d b)^2 := by
    rw [depth,← gap_sq,div_eq_iff (pow_ne_zero 2 h),mul_comm,← mul_pow,(polar d b).2]
  rw [e,Real.sin_two_mul]
  ring

theorem maximum (a d b : ℝ) :
    IsGreatest ((fun L => prob (block a d b) L 0 1) '' Set.Ici 0) (depth d b) := by
  constructor
  · by_cases h : gap d b = 0
    · have hb : b = 0 := by nlinarith [gap_sq d b,sq_nonneg d]
      exact ⟨0,by simp,by simp [matter_probability,depth,hb]⟩
    have hp : 0 < gap d b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    refine ⟨Real.pi / 2 / gap d b,by exact (by positivity : 0 ≤ Real.pi/2/gap d b),?_⟩
    dsimp only
    rw [matter_probability,mul_div_cancel₀ _ h,Real.sin_pi_div_two,one_pow,mul_one]
  · rintro _ ⟨L,_,rfl⟩
    dsimp only
    rw [matter_probability]
    exact mul_le_of_le_one_right (by unfold depth; positivity)
      (by nlinarith [Real.sin_sq_add_cos_sq (gap d b * L),sq_nonneg (cos (gap d b * L))])

theorem depth_eq (d b : ℝ) : depth d b = 1 ↔ d = 0 ∧ b ≠ 0 := by
  by_cases h : b = 0
  · simp [depth,h]
  have hp : 0 < d^2+b^2 := by positivity
  rw [depth,div_eq_iff hp.ne',one_mul]
  constructor
  · intro e
    exact ⟨by nlinarith,h⟩
  · rintro ⟨rfl,_⟩
    ring

end
end Theory.Neutrino
