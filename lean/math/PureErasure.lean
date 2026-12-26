import math.Landauer

/-!
# Quasistatic erasure with finite thermal qubits

Unit temperature and Boltzmann constant. At stage i the memory is swapped
with a fresh qubit at the next probability on a uniform grid from 1/2 to ε.
The heat estimate is valid before taking either limit.
-/
noncomputable section
namespace Theory.Quasistatic
open Matrix Thermal Shannon Composite Real Filter Topology Finset
open scoped Kronecker ComplexOrder

abbrev Bit := Fin 2
def weights (x : ℝ) : Bit → ℝ := ![1-x,x]
def levels (x : ℝ) (i : Bit) := -log (weights x i)
def gap (x : ℝ) := log (1-x) - log x
def memory (x : ℝ) := diagonal fun i => (weights x i : ℂ)

def swap : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  Matrix.of fun i j => if j = i.swap then 1 else 0

theorem swap_unitary : swapᴴ * swap = 1 := by
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,swap,Matrix.of_apply,
    ← Prod.swap_eq_iff_eq_swap,apply_ite star,star_zero,star_one,ite_mul,zero_mul,
    Finset.sum_ite_eq,mem_univ,ite_true,one_mul,Matrix.one_apply]
  simp [eq_comm]

theorem exchange (R S : Matrix Bit Bit ℂ) :
    swap * (R ⊗ₖ S) * swapᴴ = S ⊗ₖ R := by
  ext i j
  simp [Matrix.mul_apply,swap,ite_mul,mul_ite,mul_comm]

theorem mass (x : ℝ) : ∑ i, weights x i = 1 := by simp [weights,Fin.sum_univ_two]

theorem positive {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (i : Bit) : 0 < weights x i := by
  fin_cases i
  · exact sub_pos.mpr hx.2
  · exact hx.1

theorem boltzmann {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    gibbs (levels x) 1 1 = weights x := by
  funext i
  have h := gibbs_from_bath (levels x) (weights x) 1 1 0 (positive hx)
    (by intro j; simp [levels]) i
  rwa [mass,div_one,eq_comm] at h

theorem thermal_state {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    density (levels x) 1 1 = memory x := by rw [density,boltzmann hx]; rfl

theorem entropy (x : ℝ) : shannon 1 (weights x) = binEntropy x := by
  simp [shannon,weights,Fin.sum_univ_two,binEntropy]

theorem energy_change (p q y : ℝ) :
    meanEnergy (levels y) (weights p) - meanEnergy (levels y) (weights q) =
      (p-q)*gap y := by
  simp [meanEnergy,levels,gap,weights,Fin.sum_univ_two]
  ring

theorem step {p q : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    let σ := swap * (memory p ⊗ₖ density (levels q) 1 1) * swapᴴ
    (memory p).PosSemidef ∧ (memory p).trace = 1 ∧
    ptraceB σ = memory q ∧ ptraceA σ = memory p ∧
    meanEnergy (levels q) (fun i => (ptraceA σ i i).re) -
      meanEnergy (levels q) (gibbs (levels q) 1 1) = (p-q)*gap q := by
  intro σ
  have a := density_state (levels p) 1 1
  have b := density_state (levels q) 1 1
  rw [thermal_state hp] at a
  rw [thermal_state hq] at b
  have eq : σ = memory q ⊗ₖ memory p := by unfold σ; rw [thermal_state hq,exchange]
  have hm : ptraceB σ = memory q := by rw [eq,ptraceB_kronecker,a.2,one_smul]
  have hb : ptraceA σ = memory p := by rw [eq,ptraceA_kronecker,b.2,one_smul]
  refine ⟨a.1,a.2,hm,hb,?_⟩
  rw [hb,boltzmann hq]
  simpa only [memory,diagonal_apply_eq,Complex.ofReal_re] using energy_change p q q

theorem one_step_bound {p q : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    binEntropy p - binEntropy q ≤ (p-q)*gap q := by
  have h := (gibbs_energy_bound (levels q) (weights p) one_pos one_pos
    (fun i => (positive hp i).le) (mass p)).1
  rwa [boltzmann hq,one_mul,entropy,entropy,energy_change] at h

def mesh (ε : ℝ) (n : ℕ) := (1/2-ε)/n
def grid (ε : ℝ) (n i : ℕ) := 1/2 - i * mesh ε n
def heat (ε : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (grid ε n i - grid ε n (i+1)) * gap (grid ε n (i+1))

theorem first (ε : ℝ) (n : ℕ) : grid ε n 0 = 1/2 := by simp [grid]

theorem last (ε : ℝ) {n : ℕ} (hn : 0 < n) : grid ε n n = ε := by
  unfold grid mesh
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

theorem grid_mem {ε : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) {n : ℕ} (hn : 0 < n)
    {i : ℕ} (hi : i ≤ n) : grid ε n i ∈ Set.Ioo (0:ℝ) 1 := by
  have hd : 0 ≤ mesh ε n := div_nonneg (sub_nonneg.mpr he.2) (by positivity)
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  have ge := mul_le_mul_of_nonneg_right hi' hd
  have e := last ε hn
  unfold grid at e ⊢
  exact ⟨by linarith only [e,ge,he.1],by linarith only [mul_nonneg (Nat.cast_nonneg i) hd]⟩

theorem finite_excess {ε : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) {n : ℕ} (hn : 0 < n) :
    0 ≤ heat ε n - (log 2 - binEntropy ε) ∧
    heat ε n - (log 2 - binEntropy ε) ≤ (1/2 - ε) * gap ε / n := by
  let x := grid ε n
  let d := mesh ε n
  have dx (i : ℕ) : x i - x (i+1) = d := by unfold x grid d; push_cast; ring
  have bound (i : ℕ) (hi : i ∈ range n) :
      0 ≤ (x i - x (i+1))*gap (x (i+1)) - (binEntropy (x i) - binEntropy (x (i+1))) ∧
      (x i - x (i+1))*gap (x (i+1)) - (binEntropy (x i) - binEntropy (x (i+1))) ≤
        d * (gap (x (i+1)) - gap (x i)) := by
    have a := grid_mem he hn (Nat.le_of_lt (mem_range.mp hi))
    have b := grid_mem he hn (Nat.succ_le_of_lt (mem_range.mp hi))
    refine ⟨sub_nonneg.mpr (one_step_bound a b),?_⟩
    rw [← dx i]
    have z : binEntropy (x (i+1)) - binEntropy (x i) ≤
        (x (i+1) - x i) * gap (x i) := one_step_bound b a
    linarith only [z]
  have low := sum_nonneg (fun i hi => (bound i hi).1)
  have high := sum_le_sum (fun i hi => (bound i hi).2)
  have tel : ∑ i ∈ range n, (binEntropy (x i) - binEntropy (x (i+1))) =
      log 2 - binEntropy ε := by
    rw [sum_range_sub' (fun i => binEntropy (x i)),show x 0 = 1/2 from first _ _,
      show x n = ε from last _ hn,one_div,binEntropy_two_inv]
  have dif : ∑ i ∈ range n, d * (gap (x (i+1)) - gap (x i)) =
      (1/2 - ε) * gap ε / n := by
    rw [← Finset.mul_sum,sum_range_sub (fun i => gap (x i)),show x 0 = 1/2 from first _ _,
      show x n = ε from last _ hn,show gap (1/2) = 0 by norm_num [gap]]
    unfold d mesh
    ring
  rw [sum_sub_distrib,tel] at low
  rw [dif,sum_sub_distrib,tel] at high
  exact ⟨low,high⟩

/-- First take a fine mesh at each strictly positive target error. -/
theorem quasistatic {ε : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) :
    Tendsto (heat ε) atTop (𝓝 (log 2 - binEntropy ε)) := by
  have t : Tendsto (fun n : ℕ => (1/2 - ε) * gap ε / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := (tendsto_const_nhds (x := log 2 - binEntropy ε)).add t
  rw [add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => sub_nonneg.mp (finite_excess he hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact sub_le_iff_le_add'.mp (finite_excess he hn).2

/-- The outer limit uses the actual limiting heats of the finite protocols. -/
theorem erasure :
    Tendsto (fun ε : ℝ => limUnder atTop (heat ε)) (𝓝[>] 0) (𝓝 (log 2)) := by
  have h := (tendsto_const_nhds (x := log 2)).sub
    ((binEntropy_continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  rw [binEntropy_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with ε hε hu
  exact (quasistatic (ε := ε) ⟨hε,le_of_lt hu⟩).limUnder_eq.symm

end Theory.Quasistatic
