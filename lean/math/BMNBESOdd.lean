import math.BMNBESFourier

/-!
# Odd charge separations reduce to real sine moments on a half-period
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real

def oddIndex (k : ℕ) := 2*k+1
def harmonicS (k : ℕ) (x : ℝ) := sin (oddIndex k*x)
def harmonicC (k : ℕ) (x : ℝ) := cos (oddIndex k*x)
def gap (p : ℝ × ℝ) := 4*sin p.1*sin p.2

def moment (j l : ℕ) (f : ℝ → ℝ) :=
  square π fun p => harmonicS (j+l) p.1*harmonicS l p.2*f (gap p)

def coeff (h : ℝ) (j l : ℕ) := moment j l (fun z => argument (h*z))

theorem sine_shift (k : ℕ) (x : ℝ) : harmonicS k (x+π) = -harmonicS k x := by
  rw [harmonicS,harmonicS,mul_add,sin_add_nat_mul_pi,oddIndex,pow_succ,pow_mul]
  norm_num

theorem cosine_flip (k : ℕ) (x : ℝ) : harmonicC k (2*π-x) = harmonicC k x := by
  rw [harmonicC,harmonicC,mul_sub,sub_eq_neg_add,cos_add_nat_mul_two_pi,cos_neg]

theorem gap_cont : Continuous gap := by unfold gap; fun_prop

theorem coeff_cont (j l : ℕ) : Continuous (fun h => coeff h j l) := by
  apply square_cont π (H := fun h p => harmonicS (j+l) p.1*harmonicS l p.2*argument (h*gap p))
  simp only [harmonicS,gap]
  exact Continuous.fun_mul (by fun_prop) (argument_cont.comp (by fun_prop))

def mixed (h : ℝ) (j l : ℕ) (p : ℝ × ℝ) :=
  harmonicC (j+l) p.1 * harmonicC l p.2 * argument (h*gap p)

def paired (h : ℝ) (j l : ℕ) (p : ℝ × ℝ) :=
  harmonicS (j+l) p.1 * harmonicS l p.2 * argument (h*gap p)

theorem paired_cont (h : ℝ) (j l : ℕ) : Continuous (paired h j l) := by
  unfold paired harmonicS gap
  exact Continuous.fun_mul (by fun_prop) (argument_cont.comp (by fun_prop))

theorem mixed_cont (h : ℝ) (j l : ℕ) : Continuous (mixed h j l) := by
  unfold mixed harmonicC gap
  exact Continuous.fun_mul (by fun_prop) (argument_cont.comp (by fun_prop))

theorem mixed_zero (h : ℝ) (j l : ℕ) : square (2*π) (mixed h j l) = 0 := by
  have e (x : ℝ) : mean (2*π) (fun y => mixed h j l (x,y)) = 0 := by
    apply mean_odd
    intro y
    simp only [mixed,cosine_flip,gap,sin_two_pi_sub,mul_neg,argument_neg]
  simp only [square,e]
  simp [mean]

theorem paired_eq (h : ℝ) (j l : ℕ) : square (2*π) (paired h j l) = coeff h j l := by
  apply square_double (paired_cont _ _ _)
  · intro x y
    simp only [paired,gap,sine_shift,sin_add_pi,mul_neg,neg_mul,argument_neg,neg_neg]
  intro x y
  simp only [paired,gap,sine_shift,sin_add_pi,mul_neg,neg_mul,argument_neg,neg_neg]

theorem rotated (h : ℝ) (j l : ℕ) (t : ℝ × ℝ) :
    density h j (j+oddIndex l) (t.1+t.2,t.1-t.2) =
      -1*(mixed h j l t + paired h j l t) := by
  have o : oscillation j (j+oddIndex l) (t.1+t.2,t.1-t.2) =
      oddIndex (j+l)*t.1-oddIndex l*t.2 := by
    simp only [oscillation,oddIndex]
    push_cast
    ring
  have c : chord h (t.1+t.2,t.1-t.2) = -(h*gap t) := by
    simp only [chord,gap,cos_add,cos_sub]
    ring
  rw [density,o,c,cos_sub,argument_neg,mixed,paired,harmonicS,harmonicS,harmonicC,harmonicC]
  ring

theorem fourier_eq (h : ℝ) (j l : ℕ) : fourier h j (j+oddIndex l) = -coeff h j l := by
  rw [density_rotate]
  simp only [rotated,square_mul,square_add _ (mixed_cont _ _ _) (paired_cont _ _ _),
    mixed_zero,paired_eq,zero_add]
  rw [neg_one_mul]

end
end Theory.PlaneWave.BES
