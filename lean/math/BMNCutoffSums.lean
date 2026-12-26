import math.BMNCutoffForm
import math.BMNCutoffScalar

/-!
# Reconstructing every mode from one component and two moments
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Matrix Modes Finset
variable {g z e : ℝ} {M n : ℕ}

def Regular (g : ℝ) (n : ℕ) (e : ℝ) :=
  ∀ m : ℕ, m ≠ n → bulkEnergy g m - e ≠ 0

def term (g : ℝ) (n : ℕ) (e : ℝ) (f k : ℕ → ℝ) (m : ℕ) :=
  if m = n then 0 else f m*k m/(bulkEnergy g m-e)

def total (M : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) (f k : ℕ → ℝ) :=
  ∑ m ∈ range (M+1), term g n e f k m

theorem total_symm (M : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) (f k : ℕ → ℝ) :
    total M g n e f k = total M g n e k f := by
  unfold total term
  simp only [mul_comm (f _) (k _)]

def system (M : ℕ) (g : ℝ) (n : ℕ) (e z : ℝ) : System where
  a := 1+z*total M g n e (light g) (light g)
  b := z*total M g n e (light g) (heavy g)
  c := 1-z*total M g n e (heavy g) (heavy g)

def reconstruct (M : ℕ) (g : ℝ) (n : ℕ) (e z y P Q : ℝ) : Line M :=
  fun i => if i.val = n then y else
    z*(heavy g i.val * Q - light g i.val * P)/(bulkEnergy g i.val-e)

theorem moment_reconstruct (hn : n ≤ M) (g e z y P Q : ℝ) (f : ℕ → ℝ) :
    moment f (reconstruct M g n e z y P Q) = f n*y +
      z*(total M g n e f (heavy g)*Q - total M g n e f (light g)*P) := by
  have l : f n*y = ∑ i ∈ range (M+1), if i = n then f i*y else 0 := by
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]
  unfold total moment
  rw [l,sum_mul,sum_mul,← sum_sub_distrib,mul_sum,← sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val = n
  · simp [reconstruct,term,h]
  simp only [reconstruct,term,ite_eq_right h]
  ring

theorem reconstruct_eigen (hg : 0 ≤ g) (reg : Regular g n e) {v : Line M}
    (hv : hamiltonian M g z *ᵥ v = e • v) (i : Gap M) (hi : i.val = n) :
    v = reconstruct M g n e z (v i) (moment (light g) v) (moment (heavy g) v) := by
  funext j
  unfold reconstruct
  by_cases h : j.val = n
  · rw [ite_eq_left h,show j = i from Fin.ext (h.trans hi.symm)]
  rw [ite_eq_right h,eq_div_iff (reg _ h),mul_comm]
  exact (eigen_iff hg z e v).mp hv j

theorem compatible (hn : n ≤ M) (g e z y P Q : ℝ) :
    let v := reconstruct M g n e z y P Q
    let K := system M g n e z
    (moment (light g) v = P ∧ moment (heavy g) v = Q) ↔
      (K.a*P - K.b*Q = light g n*y ∧ K.b*P + K.c*Q = heavy g n*y) := by
  dsimp only
  rw [moment_reconstruct hn,moment_reconstruct hn,total_symm M g n e (heavy g) (light g)]
  simp only [system]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · linear_combination -a
    · linear_combination -b
  rintro ⟨a,b⟩
  constructor
  · linear_combination -a
  · linear_combination -b

end
end Theory.PlaneWave.Cutoff
