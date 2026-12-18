import math.PureErasure

/-!
# A finite thermal swap circuit with its actual memory and bath marginals
-/
namespace Theory.Quasistatic
open Matrix Thermal Shannon Composite Real Filter Topology Finset
open scoped Kronecker ComplexOrder
noncomputable section

abbrev QubitState := Matrix Bit Bit ℂ

def interact (ρ : QubitState) (q : ℝ) :=
  swap * (ρ ⊗ₖ density (levels q) 1 1) * swapᴴ

theorem exchange_any (ρ : QubitState) (hρ : ρ.trace = 1)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    ptraceB (interact ρ q) = memory q ∧ ptraceA (interact ρ q) = ρ := by
  rw [interact,exchange,ptraceB_kronecker,ptraceA_kronecker,
    (density_state (levels q) 1 1).2,hρ,one_smul,one_smul,thermal_state hq]
  exact ⟨rfl,rfl⟩

def run (ρ : QubitState) (ε : ℝ) (n : ℕ) : ℕ → QubitState
  | 0 => ρ
  | i+1 => ptraceB (interact (run ρ ε n i) (grid ε n (i+1)))

def spent (ρ : QubitState) (ε : ℝ) (n i : ℕ) : ℝ :=
  let q := grid ε n (i+1)
  let out := ptraceA (interact (run ρ ε n i) q)
  meanEnergy (levels q) (fun j => (out j j).re) - meanEnergy (levels q) (gibbs (levels q) 1 1)

def cost (ρ : QubitState) (ε : ℝ) (n : ℕ) := ∑ i ∈ range n, spent ρ ε n i

variable {ρ : QubitState} {ε : ℝ} {n i : ℕ}

theorem trace_memory (p : ℝ) : (memory p).trace = 1 := by
  simp [memory,weights]

theorem run_trace (hρ : ρ.trace = 1) (he : ε ∈ Set.Ioc (0:ℝ) (1/2))
    (hn : 0 < n) (hi : i ≤ n) : (run ρ ε n i).trace = 1 := by
  induction i with
  | zero => exact hρ
  | succ i ih =>
    rw [run,(exchange_any _ (ih (by omega)) (grid_mem he hn hi)).1,trace_memory]

theorem after_swap (hρ : ρ.trace = 1) (he : ε ∈ Set.Ioc (0:ℝ) (1/2))
    (hn : 0 < n) (hi : i < n) :
    run ρ ε n (i+1) = memory (grid ε n (i+1)) ∧
    ptraceA (interact (run ρ ε n i) (grid ε n (i+1))) = run ρ ε n i :=
  exchange_any _ (run_trace hρ he hn hi.le) (grid_mem he hn hi)

theorem reset (hρ : ρ.trace = 1) (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 0 < n) :
    run ρ ε n n = memory ε ∧ (run ρ ε n n 1 1).re = ε := by
  have h : run ρ ε n n = memory ε := by
    cases n with
    | zero => omega
    | succ i => rw [(after_swap hρ he hn (Nat.lt_succ_self i)).1,last ε hn]
  rw [h]
  simp [memory,weights]

def excited (ρ : QubitState) := (ρ 1 1).re

theorem probabilities (hρ : ρ.trace = 1) : (fun i : Bit => (ρ i i).re) = weights (excited ρ) := by
  rw [Matrix.trace_fin_two] at hρ
  have e := congrArg Complex.re hρ
  simp only [Complex.add_re,Complex.one_re] at e
  funext i
  fin_cases i
  · exact eq_sub_of_add_eq e
  · rfl

theorem spent_eq (hρ : ρ.trace = 1) (he : ε ∈ Set.Ioc (0:ℝ) (1/2))
    (hn : 0 < n) (hi : i < n) :
    spent ρ ε n i = (excited (run ρ ε n i) - grid ε n (i+1)) * gap (grid ε n (i+1)) := by
  unfold spent
  dsimp only
  rw [(after_swap hρ he hn hi).2,probabilities (run_trace hρ he hn hi.le),
    boltzmann (grid_mem he hn hi),energy_change]

theorem excited_memory (p : ℝ) : excited (memory p) = p := by simp [excited,memory,weights]

/-- Only the first exchanger sees the original input. -/
theorem cost_eq (hρ : ρ.trace = 1) (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 0 < n) :
    cost ρ ε n = heat ε n + (excited ρ - 1/2) * gap (grid ε n 1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [cost,heat,sum_range_succ',sum_range_succ',spent_eq hρ he hn hn,first,run]
    have tail : (∑ i ∈ range n, spent ρ ε (n+1) (i+1)) =
        ∑ i ∈ range n, (grid ε (n+1) (i+1) - grid ε (n+1) (i+1+1)) *
          gap (grid ε (n+1) (i+1+1)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [spent_eq hρ he hn (Nat.succ_lt_succ (mem_range.mp hi)),
        (after_swap hρ he hn (by have := mem_range.mp hi; omega : i < n+1)).1,excited_memory]
    rw [tail]
    ring

theorem mixed_cost (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 0 < n) :
    cost (memory (1/2)) ε n = heat ε n := by
  rw [cost_eq (trace_memory _) he hn,excited_memory,sub_self,zero_mul,add_zero]

theorem excess (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 0 < n) :
    0 ≤ cost (memory (1/2)) ε n - (log 2 - binEntropy ε) ∧
    cost (memory (1/2)) ε n - (log 2 - binEntropy ε) ≤ (1/2-ε) * gap ε / n := by
  rw [mixed_cost he hn]
  exact finite_excess he hn


end
end Theory.Quasistatic
