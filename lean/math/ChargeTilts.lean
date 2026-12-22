import math.ChargeEquilibrium

/-!
# Exponential tilts of all five charges

Use finite partial sums so even an infinite basis requires no chosen
enumeration. The central potential is arbitrary. A finite partition
bound forces each bounded charge window to contain only finitely many
basis vectors.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real
open scoped Classical

abbrev Potential := Fin 5 → ℝ

def offset (N : ℕ) (q : QuantumNumbers) (i : Fin 5) :=
  (q i:ℝ)/(2*(N:ℝ)^2) - AdSCharges.density i

def bias (a : Potential) (N : ℕ) (q : QuantumNumbers) :=
  ∑ i, a i * offset N q i

def size (a : Potential) := ∑ i, |a i|

theorem size_nonneg (a : Potential) : 0 ≤ size a := Finset.sum_nonneg fun _ _ => abs_nonneg _

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {q : QuantumNumbers} {a : Potential} {δ h C : ℝ}

theorem bias_bound (a : Potential) (w : window N δ q) : |bias a N q| ≤ size a * δ := by
  rw [bias,size,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (w i) (abs_nonneg _)

def partition (Q : ∀ N, B N → QuantumNumbers) (a : Potential) {N : ℕ}
    (s : Finset (B N)) := ∑ v ∈ s, growth (bias a N (Q N v)) N

def shiftSum (Q : ∀ N, B N → QuantumNumbers) (a : Potential) (i : Fin 5) (h : ℝ) {N : ℕ}
    (s : Finset (B N)) :=
  ∑ v ∈ s, growth (bias a N (Q N v) + h * offset N (Q N v) i) N

theorem central (s : Finset (B N)) (i : Fin 5) :
    shiftSum Q a i 0 s = partition Q a s := by simp [shiftSum,partition]

theorem budget {s : Finset (B N)} (w : ∀ v ∈ s, window N δ (Q N v))
    (b : partition Q a s ≤ C) : (s.card : ℝ)*growth (-(size a * δ)) N ≤ C := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.sum_le_sum fun v hv => growth_le
    (abs_le.mp (bias_bound a (w v hv))).1 N).trans b

def finitePartition (Q : ∀ N, B N → QuantumNumbers) (a : Potential) :=
  ∀ N, 2 ≤ N → ∃ C : ℝ, ∀ s : Finset (B N), partition Q a s ≤ C

theorem finite_of_partition (p : finitePartition Q a) : localFinite Q := by
  intro N n δ _
  obtain ⟨C,b⟩ := p N n
  obtain ⟨m,k⟩ := exists_nat_gt (C/growth (-(size a * δ)) N)
  by_contra h
  have x : {v | window N δ (Q N v)}.Infinite := fun e => h e.to_subtype
  obtain ⟨s,w,y⟩ := x.exists_subset_card_eq m
  have j := budget (Q := Q) (δ := δ) (fun _ hv => w hv) (b s)
  rw [y] at j
  exact (not_lt_of_ge j) ((div_lt_iff₀ (growth_pos _ _)).mp k)

theorem count_bound (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ)
    (p : ∀ s : Finset (B N), partition Q a s ≤ C) :
    (count Q N δ:ℝ)*growth (-(size a * δ)) N ≤ C := by
  rw [← card_members f n b]
  exact budget (fun v hv => (mem_members f n b v).mp hv) (p _)

def index (Q : ∀ N, B N → QuantumNumbers) (a : Potential) {N : ℕ}
    (ρ : B N → ℂ) (s : Finset (B N)) :=
  ∑ v ∈ s, (growth (bias a N (Q N v)) N:ℂ) * ρ v

theorem index_bound {ρ : B N → ℂ} (p : ∀ v, ‖ρ v‖ ≤ 1) (s : Finset (B N)) :
    ‖index Q a ρ s‖ ≤ partition Q a s := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun v _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (growth_pos _ _)]
  exact mul_le_of_le_one_right (growth_pos _ _).le (p v)

end
end Theory.ChargeGrowth
