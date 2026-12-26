import math.ThermalStress
import math.Virasoro

/-!
# Measuring the cylinder Hamiltonian from the local stress

The angular mean eliminates the off-diagonal frequencies. For a
normalized packet it gives the expectation of the same chiral
Hamiltonian used to generate the quantum evolution.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Real Finset CylinderModes
open scoped ComplexConjugate

variable {d : ℕ}

theorem current_real (v : Vector d) (x : ℝ) : conj (current v x) = current v x := by
  simp only [current,map_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [beat,pairWeight,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,reverse_phase,
    neg_sub,add_comm (frequency j.val),mul_comm (v j)]

theorem stress_complex (z : ℝ) (v : Vector d) (x : ℝ) :
    (stress z v x:ℂ) = z + current v x := by
  rw [stress_eq,Complex.ofReal_add,Complex.conj_eq_iff_re.mp (current_real v x)]

theorem frequency_mode (i j : Fin d) (x : ℝ) :
    phase (frequency j.val - frequency i.val) x = mode ((i.val:ℤ)-j.val) x := by
  rw [phase,frequency,frequency,mode]
  push_cast
  congr 1
  ring

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i, Continuous (f i)) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg,intervalIntegral.integral_finsetSum
    (s := s) (f := f) (fun i _ => (h i).intervalIntegrable _ _),sum_div]

def energyMean (z : ℝ) (v : Vector d) := ∑ i, (z + frequency i.val) * ‖v i‖^2

theorem avg_current (v : Vector d) :
    avg (current v) = ↑(∑ i, frequency i.val * ‖v i‖^2) := by
  have h (i j : Fin d) : Continuous (fun x => (pairWeight i j : ℂ) * beat v i j x) := by
    unfold beat phase
    fun_prop
  unfold current
  rw [avg_sum _ _ (fun i => continuous_finsetSum _ (fun j _ => h i j)),Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum _ _ (h i),sum_eq_single_of_mem i (mem_univ _)]
  · simp only [beat,frequency_mode,scale_avg,avg_mode]
    simp only [sub_self,kr,ite_true,mul_one,
      Complex.conj_mul',pairWeight,Complex.ofReal_mul,Complex.ofReal_pow]
    push_cast
    ring
  intro j _ ne
  have t : (i.val:ℤ) - j.val ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast mt Fin.ext (Ne.symm ne))
  simp only [beat,frequency_mode,scale_avg,avg_mode,kr,ite_eq_right t,mul_zero]

theorem avg_stress (z : ℝ) {v : Vector d} (hv : normSq v = 1) :
    avg (fun x => (stress z v x : ℂ)) = (energyMean z v:ℂ) := by
  have a : Continuous (current v) := by unfold current beat phase; fun_prop
  have b : avg (fun _ => (z:ℂ)) = z := by
    simpa only [avg_mode,kr,ite_true,mode,Int.cast_zero,zero_mul,Complex.exp_zero,mul_one]
      using (scale_avg (z:ℂ) (mode 0)).trans (congrArg ((z:ℂ)*·) (avg_mode 0))
  simp only [stress_complex]
  rw [split_avg continuous_const a,b,avg_current,← Complex.ofReal_add]
  unfold energyMean
  unfold normSq at hv
  simp only [add_mul,sum_add_distrib,← Finset.mul_sum,hv,mul_one]

end
end Theory.ThermalCircle.Wave
