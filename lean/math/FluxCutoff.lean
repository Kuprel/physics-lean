import math.FluxPotential
import math.OrbitalWindow

/-!
# Monomial masses on the physical position disk

Excluding displacements beyond the nesting radius removes a
Gaussian tail. Raising the radial moment by j bounds the missing
fraction without evaluating an incomplete gamma function.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Husimi

def mass (N m : ℕ) := ∫ z in domain N, weightAt m z
def share (N m : ℕ) := mass N m / massAt m

variable {N : ℕ}

theorem mass_pos (hn : 0 < N) (m : ℕ) : 0 < mass N m := by
  have c : Continuous (weightAt m) := by unfold weightAt PlaneGaussian.gaussian; fun_prop
  rw [mass,setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (weightAt_nonneg m)) (weightAt_integrable m).integrableOn]
  have h := cutoff_pos hn
  apply (c.isOpen_support.inter isOpen_ball).measure_pos volume
  let z : ℂ := ↑(cutoff N / 2)
  have e : ‖z‖ = cutoff N / 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine ⟨z,?_,?_⟩
  · rw [Function.mem_support,weightAt,e,PlaneGaussian.gaussian]
    positivity
  rw [mem_ball,dist_zero_right,e]
  linarith

theorem mass_bound (N m : ℕ) : mass N m ≤ massAt m := by
  rw [← weightAt_total]
  exact setIntegral_le_integral (weightAt_integrable m) (ae_of_all _ (weightAt_nonneg _))

theorem share_pos (hn : 0 < N) (m : ℕ) : 0 < share N m :=
  div_pos (mass_pos hn m) (massAt_pos m)

theorem share_le (N m : ℕ) : share N m ≤ 1 :=
  (div_le_one (massAt_pos _)).mpr (mass_bound _ _)

theorem mass_ladder (m j : ℕ) :
    massAt (m+j) = ((m+1).ascFactorial j:ℝ) * massAt m := by
  rw [massAt,massAt,← Nat.factorial_mul_ascFactorial,Nat.cast_mul]
  ring

theorem tail_moment (N m j : ℕ) :
    (cutoff N ^ 2)^j * (massAt m - mass N m) ≤ massAt (m+j) := by
  have d : massAt m - mass N m = ∫ z in (domain N)ᶜ, weightAt m z := by
    rw [mass,← weightAt_total,← integral_add_compl
      (show MeasurableSet (domain N) from measurableSet_ball) (weightAt_integrable m),
      add_sub_cancel_left]
  rw [d,← integral_const_mul,← weightAt_total]
  refine le_trans ?_ (setIntegral_le_integral (s := (domain N)ᶜ) (weightAt_integrable _)
    (ae_of_all _ (weightAt_nonneg _)))
  apply setIntegral_mono_on ((weightAt_integrable _).const_mul _).integrableOn
    (weightAt_integrable _).integrableOn measurableSet_ball.compl
  intro z hz
  rw [Set.mem_compl_iff,mem_ball,dist_zero_right,not_lt] at hz
  have g : 0 ≤ cutoff N := by
    rcases Nat.eq_zero_or_pos N with e|e
    · subst N
      simp [cutoff,units,Edge.planck]
    exact (cutoff_pos e).le
  have p := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ g hz 2) j
  apply le_trans (mul_le_mul_of_nonneg_right p (weightAt_nonneg m z))
  rw [weightAt,weightAt,mul_add,pow_add,← pow_mul]
  exact le_of_eq (by ring)

theorem tail_bound (hn : 0 < N) (m j : ℕ) :
    1 - share N m ≤ (((m+j:ℕ):ℝ) / cutoff N ^ 2)^j := by
  have h := cutoff_pos hn
  have w := massAt_pos m
  have a := tail_moment N m j
  rw [mass_ladder] at a
  have b := mul_le_mul_of_nonneg_right
    (show ((m+1).ascFactorial j:ℝ) ≤ ((m+j:ℕ):ℝ)^j by exact_mod_cast Nat.ascFactorial_le_pow_add m j)
    w.le
  rw [share,div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ w
  convert a.trans b using 1
  field_simp

end
end Theory.Droplet.Flux.Position
