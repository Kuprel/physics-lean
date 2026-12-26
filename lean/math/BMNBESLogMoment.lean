import math.BMNBESModes
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The logarithmic sine moment by integration with endpoint cancellation
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Finset Set intervalIntegral
variable {k : ℕ}

/-- Continuous extension of sin(2kx)/sin(x) through the endpoints. -/
def quotient (k : ℕ) (x : ℝ) := ∑ i ∈ range k, 2*harmonicC i x

def corner (k : ℕ) (x : ℝ) := quotient k x * cos x

theorem quotient_cont (k : ℕ) : Continuous (quotient k) := by
  unfold quotient harmonicC
  fun_prop

theorem corner_cont (k : ℕ) : Continuous (corner k) := (quotient_cont k).mul continuous_cos

theorem quotient_id (k : ℕ) (x : ℝ) :
    sin (2*(k:ℝ)*x) = quotient k x * sin x := by
  induction k with
  | zero => simp [quotient]
  | succ k ih =>
    have e : sin (2*(↑(k+1):ℝ)*x)-sin (2*(k:ℝ)*x) = 2*harmonicC k x * sin x := by
      rw [sin_sub_sin,harmonicC,oddIndex]
      push_cast
      rw [show (2*((k:ℝ)+1)*x-2*k*x)/2=x by ring,
        show (2*((k:ℝ)+1)*x+2*k*x)/2=(2*k+1)*x by ring]
      ring
    rw [quotient,sum_range_succ,add_mul]
    rw [quotient] at ih
    linear_combination e + ih

theorem corner_mean (hk : 0 < k) : mean π (corner k) = 1 := by
  have step (n : ℕ) : mean π (corner (n+1)) = mean π (corner n)+2*mean π (cosPair n) := by
    have e : corner (n+1) = fun x => corner n x + 2*cosPair n x := by
      funext x
      simp only [corner,quotient,sum_range_succ,cosPair]
      ring
    rw [e,mean_add π (corner_cont n) (by unfold cosPair harmonicC; fun_prop),mean_mul]
  induction k, hk using Nat.le_induction with
  | base =>
    rw [step 0,cosPair_mean]
    norm_num [corner,quotient,mean]
  | succ k hk ih => rw [step k,ih,cosPair_mean,ite_eq_right (by omega)]; ring

def boundaryTerm (k : ℕ) (x : ℝ) := sin (2*(k:ℝ)*x)/(4*k)
def primitiveS (k : ℕ) (x : ℝ) := boundaryTerm k x - boundaryTerm (k+1) x
def pairedLog (k : ℕ) (x : ℝ) := sinPair k x * log (sin x)
def endpointTerm (k : ℕ) (x : ℝ) := 1/(4*k)*corner k x - 1/(4*((k:ℝ)+1))*corner (k+1) x

theorem boundary_deriv (hk : 0 < k) (x : ℝ) :
    HasDerivAt (boundaryTerm k) (evenCos k x/2) x := by
  convert! (((hasDerivAt_id' x).const_mul (2*k:ℝ)).sin).div_const (4*k:ℝ) using 1
  rw [evenCos]
  field_simp
  ring

theorem sine_primitive (hk : 0 < k) (x : ℝ) :
    HasDerivAt (primitiveS k) (sinPair k x) x := by
  convert! (boundary_deriv hk x).sub (boundary_deriv (Nat.succ_pos k) x) using 1
  rw [(paired_angles k x).1,(paired_angles k x).2]
  ring

theorem pairedLog_cont (k : ℕ) : Continuous (pairedLog k) := by
  unfold pairedLog sinPair
  simp only [mul_assoc]
  exact (show Continuous (harmonicS k) by unfold harmonicS; fun_prop).mul
    (continuous_mul_log.comp continuous_sin)

theorem endpoint_cont (k : ℕ) : Continuous (endpointTerm k) :=
  (continuous_const.mul (corner_cont k)).sub (continuous_const.mul (corner_cont _))

theorem anchor_cont (k : ℕ) :
    Continuous (fun x => primitiveS k x * log (sin x)) := by
  have a (n : ℕ) : Continuous (fun x => boundaryTerm n x * log (sin x)) := by
    have e (x : ℝ) : boundaryTerm n x * log (sin x) =
        quotient n x * (sin x * log (sin x)) / (4*n) := by rw [boundaryTerm,quotient_id]; ring
    simp only [e]
    exact ((quotient_cont n).mul (continuous_mul_log.comp continuous_sin)).div_const _
  simp only [primitiveS,sub_mul]
  exact (a k).sub (a (k+1))


theorem logarithmic_deriv (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (fun t => primitiveS k t * log (sin t))
      (pairedLog k x + endpointTerm k x) x := by
  have p := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  convert! (sine_primitive hk x).mul ((hasDerivAt_sin x).log p.ne') using 1
  simp only [pairedLog,endpointTerm,primitiveS,boundaryTerm,quotient_id,corner]
  push_cast
  field_simp

theorem endpoint_mean (hk : 0 < k) :
    mean π (endpointTerm k) = 1/(4*k*(k+1)) := by
  unfold endpointTerm
  rw [mean_sub π (f := fun x => 1/(4*k:ℝ)*corner k x)
      (g := fun x => 1/(4*((k:ℝ)+1))*corner (k+1) x)
      (continuous_const.mul (corner_cont _)) (continuous_const.mul (corner_cont _)),
    mean_mul,mean_mul,corner_mean hk,corner_mean (Nat.succ_pos k)]
  field_simp
  ring

theorem log_mean (hk : 0 < k) : mean π (pairedLog k) = -1/(4*k*(k+1)) := by
  have e := integral_eq_sub_of_hasDerivAt_of_le pi_pos.le (anchor_cont k).continuousOn
    (f' := fun x => pairedLog k x + endpointTerm k x)
    (fun _ hx => logarithmic_deriv hk hx)
    (((pairedLog_cont k).add (endpoint_cont k)).intervalIntegrable _ _)
  have a : mean π (fun x => pairedLog k x + endpointTerm k x) = 0 := by
    rw [mean,e]
    simp
  rw [mean_add π (pairedLog_cont k) (endpoint_cont k),endpoint_mean hk] at a
  rw [neg_div]
  exact eq_neg_of_add_eq_zero_left a

end
end Theory.PlaneWave.BES
