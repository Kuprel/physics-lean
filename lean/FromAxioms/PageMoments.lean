import FromAxioms.MomentEntropy
import FromAxioms.HaarEntropy

/-!
# From a finite trace-moment formula to the Page mean

The order is k+1. In term j the first j factors of the normalization
are paired with two falling factorials. This arrangement uses only
division by k+a with a positive integer. All terms with j ≥ 2 contain
two factors k and have zero contribution to the entropy.

This file evaluates the formula. The probabilistic premise of the
reduction is a separate assertion about the integer trace moments.
-/
namespace FromAxioms.PageMoments
open Finset MomentEntropy
noncomputable section

def prefactor (m n j : ℕ) : ℝ :=
  (((m:ℝ) - 1 - j) / (j+2)) * (((n:ℝ) + 1 + j) / (j+1))

def core (m n : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j+1, k => prefactor m n j *
      (core m n j k * ((k + (-(j:ℝ))) / (k + ((n:ℝ)+1+j))) *
      ((k + (1-(j:ℝ))) / (k + ((n:ℝ)-j))))

def term (m n j k : ℕ) : ℝ := core m n j k *
  ∏ a ∈ Ico (n+1+j) (m*n+1), (a : ℝ) / (k+a : ℝ)

def moment (m n k : ℕ) := ∑ j ∈ range m, term m n j k

def page (m n : ℕ) :=
  (∑ a ∈ Ico (n+1) (m*n+1), 1 / (a : ℝ)) - ((m:ℝ)-1)/(2*n)

theorem start (m n : ℕ) : Recovers (term m n 0)
    (∑ a ∈ Ico (n+1) (m*n+1), 1 / (a : ℝ)) := by
  have h := (constant 1).product (Ico (n+1) (m*n+1)) (fun a => (a:ℝ))
    (fun a ha => by exact_mod_cast (show 1 ≤ a by have := (mem_Ico.mp ha).1; omega))
  unfold term
  simpa only [core,Nat.add_zero,zero_add,one_mul] using h

theorem zero (m n j : ℕ) : core m n (j+1) 0 = 0 := by
  induction j with
  | zero => simp [core]
  | succ j ih => rw [core,ih]; ring

private theorem step {m n j : ℕ} {s : ℝ} (hj : j < n)
    (r : Recovers (core m n j) s) :
    Recovers (core m n (j+1))
      (prefactor m n j * (((1-j:ℝ)/(n-j:ℝ)) *
        (((-(j:ℝ))/(n+1+j:ℝ))*s +
          (-(j:ℝ)-(n+1+j:ℝ)) * core m n j 0 / (n+1+j:ℝ)^2) +
        (1-j-(n-j:ℝ)) * (core m n j 0 * (-(j:ℝ)/(n+1+j:ℝ))) / (n-j:ℝ)^2)) := by
  have a : 1 ≤ (n:ℝ)+1+j := by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) j]
  have b : 1 ≤ (n:ℝ)-j := le_sub_iff_add_le.mpr (by
    exact_mod_cast (show 1+j ≤ n by omega))
  have z := (((r.ratio a (-(j:ℝ))).ratio b (1-j)).scale (prefactor m n j))
  simpa only [Nat.cast_zero,zero_add] using! z

theorem first (m n : ℕ) (h : 0 < n) :
    Recovers (core m n 1) (-(((m:ℝ)-1)/(2*n))) := by
  have r : Recovers (core m n 0) 0 := constant 1
  have b := step h r
  convert b using 1
  simp [core,prefactor]
  field_simp
  ring

theorem higher (m n j : ℕ) (h : j+2 ≤ n) : Recovers (core m n (j+2)) 0 := by
  induction j with
  | zero =>
    have r := step (show 1 < n by omega) (first m n (by omega))
    simpa [zero] using r
  | succ j ih =>
    have r := step (show j+2 < n by omega) (ih (by omega))
    simpa only [zero,zero_mul,mul_zero,zero_div,add_zero] using r

theorem remaining {m n j : ℕ} {s : ℝ} (r : Recovers (core m n (j+1)) s) :
    Recovers (term m n (j+1)) s := by
  have h := r.product (Ico (n+1+(j+1)) (m*n+1)) (fun a => (a:ℝ))
    (fun a ha => by exact_mod_cast (show 1 ≤ a by have := (mem_Ico.mp ha).1; omega))
  unfold term
  simpa only [zero,zero_mul,add_zero] using h

theorem formula {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    Recovers (moment m n) (page m n) := by
  let c := ((m:ℝ)-1)/(2*n)
  let H := ∑ a ∈ Ico (n+1) (m*n+1), 1 / (a : ℝ)
  let w := fun j : ℕ => (if j = 0 then H else 0) + (if j = 1 then -c else 0)
  have r (j : ℕ) (hj : j ∈ range m) : Recovers (term m n j) (w j) := by
    rw [mem_range] at hj
    match j with
    | 0 => simpa [w,H] using start m n
    | 1 => simpa [w,c] using remaining (j := 0) (first m n (by omega))
    | j+2 => simpa [w] using remaining (j := j+1) (higher m n j (by omega))
  have u := Recovers.sum (range m) r
  have e : ∑ j ∈ range m, w j = H - c := by
    simp only [w,sum_add_distrib,sum_ite_eq',mem_range,if_pos hm]
    by_cases t : 1 < m
    · simp [t,sub_eq_add_neg]
    have h : m = 1 := by omega
    simp [c,h]
  rw [e] at u
  exact u

open HaarEntropy ReducedColumn Matrix MeasureTheory Shannon
open scoped ComplexOrder

variable {M I : Type} [Fintype M] [Fintype I] [DecidableEq M]

def state (z : Space M I) := gram (fun i j => z i j)

omit [DecidableEq M] in
theorem state_pos (z : Space M I) : (state z).PosSemidef := positive _

omit [DecidableEq M] in
theorem normalized (z : Space M I) (h : ‖z‖ = 1) : (state z).trace = 1 := by
  rw [state,tr]
  have eq : total (fun i j => z i j) = 1 := by
    have e := congrArg (· ^ 2) h
    simp only [PiLp.norm_sq_eq_of_L2,one_pow] at e
    exact e
  rw [eq,Complex.ofReal_one]

def spectrum (z : Space M I) := (state_pos z).isHermitian.eigenvalues

theorem subsystem_eq (z : Space M I) : subsystem M I z = vonNeumann 1 (state z) := by
  dsimp only [subsystem]
  apply congrArg (vonNeumann 1)
  ext a b
  simp [state,ReducedColumn.gram,Composite.ptraceB_apply,Matrix.sum_apply,Universal.ketbra_apply]

theorem power_eq (z : Space M I) (i : ℕ) :
    powers (spectrum z) i = ((state z ^ (i+1)).trace).re := by
  let h := (state_pos z).isHermitian
  conv_rhs => rw [h.spectral_theorem,← map_pow,diagonal_pow,Unitary.conjStarAlgAut_apply,
    trace_mul_cycle]
  rw [Unitary.coe_star_mul_self,one_mul,trace_diagonal,Complex.re_sum]
  unfold powers
  refine sum_congr rfl fun j _ => ?_
  change spectrum z j ^ (i+1) = ((↑(spectrum z j) : ℂ) ^ (i+1)).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem unit_spectrum (z : Space M I) (h : ‖z‖ = 1) :
    (∀ j, spectrum z j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ j, spectrum z j = 1 := by
  have pos : ∀ j, 0 ≤ spectrum z j := (state_pos z).eigenvalues_nonneg
  have t := power_eq z 0
  simp only [powers,zero_add,pow_one,normalized z h,Complex.one_re] at t
  exact ⟨fun j => ⟨pos j,EntropySplitting.entry_le_mass pos t j⟩,t⟩

variable [Nonempty M] [Nonempty I]

theorem power_integrable (i : ℕ) :
    Integrable (fun z => powers (spectrum z) i) (haar M I) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · simp_rw [power_eq]
    have c : Continuous (fun z : Space M I => state z) := by
      apply continuous_matrix
      intro a b
      simp only [state,ReducedColumn.gram,Matrix.sum_apply,Universal.ketbra_apply]
      fun_prop
    apply Continuous.aestronglyMeasurable
    simp only [trace,diag_apply,Complex.re_sum]
    fun_prop
  filter_upwards [on_sphere M I] with z h
  obtain ⟨hp,t⟩ := unit_spectrum z h
  have a : 0 ≤ powers (spectrum z) i := sum_nonneg fun j _ => pow_nonneg (hp j).1 _
  rw [Real.norm_eq_abs,abs_of_nonneg a]
  exact le_trans (sum_le_sum fun j _ => pow_le_of_le_one (hp j).1 (hp j).2 (by omega)) t.le

/-- The sole probabilistic calculation left in this reduction is the
integer power-trace identity for the normalized array. -/
theorem of_power_traces (h : Fintype.card M ≤ Fintype.card I)
    (power : ∀ i : ℕ, (∫ z, ((state z ^ (i+1)).trace).re ∂haar M I) =
      moment (Fintype.card M) (Fintype.card I) i) :
    (∫ z, subsystem M I z ∂haar M I) = page (Fintype.card M) (Fintype.card I) := by
  have e (z : Space M I) : subsystem M I z = ∑ j, Real.negMulLog (spectrum z j) := by
    rw [subsystem_eq,vonNeumann_eq_shannon _ (state_pos z),EntropySplitting.entropy_sum]
    rfl
  have he : Integrable (subsystem M I) (haar M I) := by
    refine (integrable_const (Real.log (Fintype.card M))).mono'
      (subsystem_measurable M I).aestronglyMeasurable ?_
    filter_upwards [on_sphere M I] with z hz
    have r := EntropyContinuity.entropy_range (state_pos z) (normalized z hz)
    rw [subsystem_eq,Real.norm_eq_abs,abs_of_nonneg r.1]
    exact r.2
  rw [show subsystem M I = _ from funext e] at he ⊢
  apply MomentEntropy.mean spectrum _ power_integrable he
  · simp_rw [power_eq,power]
    exact formula Fintype.card_pos h
  filter_upwards [on_sphere M I] with z hz
  exact (unit_spectrum z hz).1

end
end FromAxioms.PageMoments
