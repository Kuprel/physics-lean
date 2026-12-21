import math.JointShellTerm

/-!
# Transferring a four-term differential identity to the spectral measures

All four measures are positive. Repeated Laplacians and bounded
energy windows pass the equality to every Borel set.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {t L : ℝ} {V : Set (ℝ × ℝ)}

variable {A B C D : Term X}

theorem Term.test (A : Term X) (n : ℕ) (t : ℝ) :
    mixed A.distribution n t = A.reading n (1+t) 0 := by
  rw [mixed,Term.distribution,
    integral_map (A.D.mass_meas.prodMk A.D.energy).aemeasurable (by unfold coefficient; fun_prop),
    integral_withDensity_eq_integral_toReal_smul A.density_meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),Term.reading,response,lap,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (A.density_pos _)]
  simp only [smul_eq_mul,Term.density,
    coefficient,phase,inner_zero_right,cos_zero,mul_one,neg_add,add_mul,exp_add,neg_one_mul]
  ring

def Balance (A B C D : Term X) :=
  ∀ t > 0, ∀ x, A.reading 0 t x + B.reading 0 t x = C.reading 0 t x + D.reading 0 t x

theorem Balance.all (e : Balance A B C D) (n : ℕ) :
    ∀ t > 0, ∀ x, A.reading n t x + B.reading n t x = C.reading n t x + D.reading n t x := by
  induction n with
  | zero => exact e
  | succ n ih =>
    intro t p x
    have q := JointShell.congr (f:=fun t x => A.reading n t x + B.reading n t x)
      (g:=fun t x => C.reading n t x + D.reading n t x) p ih x
    rwa [(A.regular n).sum_lap (B.regular n) p x,(C.regular n).sum_lap (D.regular n) p x,
      A.next _ p,B.next _ p,C.next _ p,D.next _ p] at q

theorem sum_supported (A B : Term X) : Supported (A.distribution+B.distribution) := by
  let := A.supported.finite
  let := B.supported.finite
  exact ⟨inferInstance,ae_add_measure_iff.mpr ⟨A.supported.cone,B.supported.cone⟩⟩

theorem sum_mixed (A B : Term X) (n : ℕ) (p : 0 < t) :
    mixed (A.distribution+B.distribution) n t = A.reading n (1+t) 0 + B.reading n (1+t) 0 := by
  rw [← A.test,← B.test,mixed,integral_add_measure (A.supported.finite_moment n p)
    (B.supported.finite_moment n p)]
  rfl

theorem Balance.laws (e : Balance A B C D) :
    A.distribution+B.distribution = C.distribution+D.distribution := by
  apply unique (sum_supported _ _) (sum_supported _ _)
  intro n j
  have q : 0 < (j+1:ℝ) := by positivity
  rw [sum_mixed _ _ _ q,sum_mixed _ _ _ q]
  exact e.all n _ (by positivity) 0

theorem Balance.bound (e : Balance A B C D) (V : Set (ℝ × ℝ)) :
    B.distribution.real V ≤ C.distribution.real V + D.distribution.real V := by
  let := A.supported.finite
  let := B.supported.finite
  let := C.supported.finite
  let := D.supported.finite
  rw [← measureReal_add_apply,← e.laws,measureReal_add_apply]
  exact le_add_of_nonneg_left measureReal_nonneg

end
end Theory.JointShell
