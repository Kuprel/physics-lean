import math.ErasureLimits

/-!
# Changing the common energy scale of a thermal erasure chain
-/
namespace Theory.Quasistatic
open Matrix Thermal Shannon Composite Real Filter Topology Finset
open scoped Kronecker ComplexOrder
noncomputable section

def scaled (a b q : ℝ) (j : Bit) := a*b*levels q j

variable {a b : ℝ}

theorem same_weights (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    gibbs (scaled a b q) a b = gibbs (levels q) 1 1 := by
  have e (j) : -scaled a b q j / (a*b) = -levels q j / (1*1) := by
    unfold scaled
    field_simp
  funext j
  simp only [gibbs,partition,e]

theorem same_state (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    density (scaled a b q) a b = density (levels q) 1 1 := by
  rw [density,density,same_weights ha hb]

theorem scaled_mean (a b q : ℝ) (p : Bit → ℝ) :
    meanEnergy (scaled a b q) p = a*b * meanEnergy (levels q) p := by
  simp only [meanEnergy,scaled,Finset.mul_sum,mul_left_comm]

def scaledCost (a b : ℝ) (ρ : QubitState) (ε : ℝ) (n : ℕ) :=
  ∑ i ∈ range n,
    let q := grid ε n (i+1)
    let out := ptraceA (interact (run ρ ε n i) q)
    meanEnergy (scaled a b q) (fun j => (out j j).re) -
      meanEnergy (scaled a b q) (gibbs (scaled a b q) a b)

theorem scaled_cost (ha : 0 < a) (hb : 0 < b) (ρ : QubitState) (ε : ℝ) (n : ℕ) :
    scaledCost a b ρ ε n = a*b * cost ρ ε n := by
  simp only [scaledCost,scaled_mean,same_weights ha hb,cost,spent,Finset.mul_sum,mul_sub]

theorem rescaled_limit (ha : 0 < a) (hb : 0 < b) {ρ : QubitState}
    (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) :
    Tendsto (fun ε : ℝ => limUnder atTop (scaledCost a b ρ ε)) (𝓝[>] 0)
      (𝓝 (a*b*log 2)) := by
  refine ((erasure_cost hp hρ).const_mul (a*b)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with ε he u
  have h := quasistatic_cost hp hρ (show ε ∈ Set.Ioc (0:ℝ) (1/2) from ⟨he,u.le⟩)
  rw [h.limUnder_eq]
  exact ((h.const_mul (a*b)).congr (fun n => (scaled_cost ha hb ρ ε n).symm)).limUnder_eq.symm

theorem zero_error {ρ : QubitState} (hρ : ρ.trace = 1) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun ε : ℝ => run ρ ε n n) (𝓝[>] 0) (𝓝 (memory 0)) := by
  have h : Continuous memory := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [memory,weights] <;> fun_prop
  refine ((h.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with ε he u
  exact (reset hρ (show ε ∈ Set.Ioc (0:ℝ) (1/2) from ⟨he,u.le⟩) hn).1.symm


end
end Theory.Quasistatic
