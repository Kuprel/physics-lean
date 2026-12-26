import math.JacobiResponses
import math.AsymptoticDictionary
import math.SchurBound

/-!
# Agreement in the limit without an exact finite dictionary

These cyclic models have a stationary ground state, the same positive
excitation energies and a single observable of norm at most one half.
The perturbation at the other end of the chain stays fixed in size.
Every fixed word eventually agrees exactly. Even words chosen separately
for each dimension have exponentially small error, uniformly over all
times. The obstruction to a dictionary persists at every finite size.
-/

namespace Theory.JacobiMoments
noncomputable section
open CyclicDictionary PhaseCharge Filter Topology Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {n : ℕ} {a b E : ℕ → ℝ}

theorem vac_norm (n : ℕ) : ‖vac n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single 0]
  · simp [vac]
  · intro i _ hi
    simp [vac,hi]
  · simp

theorem evolve_norm (E : ℕ → ℝ) (t : ℝ) (x : Space n) : ‖evolve E t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evolve_apply,norm_mul]
  simp [phase,Complex.norm_exp,Complex.real_smul]

theorem excited_bound (E : ℕ → ℝ) (h : ‖path n a b‖ ≤ 1/2) (v : List Label) :
    ‖excited n E a b v‖ ≤ (1/2 : ℝ) ^ order v := by
  induction v with
  | nil => exact (vac_norm n).le.trans (by simp [order])
  | cons i v ih =>
    rcases i with t|_
    · change ‖evolve E t (excited n E a b v)‖ ≤ _
      rw [evolve_norm]
      exact ih
    rw [order,pow_succ']
    exact ((path n a b).l2_opNorm_mulVec (excited n E a b v).ofLp).trans
      (mul_le_mul h ih (norm_nonneg _) (by norm_num))

theorem datum_bound (E : ℕ → ℝ) (h : ‖path n a b‖ ≤ 1/2) (v : List Label) :
    ‖datum n E a b v‖ ≤ (1/2 : ℝ) ^ order v := by
  apply (norm_inner_le_norm (𝕜 := ℂ) (vac n) (excited n E a b v)).trans
  rw [vac_norm,one_mul]
  exact excited_bound _ h _

def coupling (_ : ℕ) : ℝ := 1/4

theorem coupled (n : ℕ) : Positive coupling n := fun _ _ => by norm_num [coupling]

theorem rows {r : ℝ} (h : |r| ≤ 1/4) (i : Fin (n+1)) :
    ∑ j, ‖path n (wall n r) coupling i j‖ ≤ 1/2 := by
  let l : Fin (n+1) := ⟨i.val-1,by omega⟩
  let u : Fin (n+1) := ⟨min (i.val+1) n,by omega⟩
  let p (x j : Fin (n+1)) := if j = x then (1/4 : ℝ) else 0
  have nonneg (x j : Fin (n+1)) : 0 ≤ p x j := by unfold p; split <;> norm_num
  calc
    _ ≤ ∑ j, (p l j + p u j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [path]
      split_ifs with diag left right
      · by_cases last : i.val = n
        · have e : j = u := Fin.ext (show j.val = min (i.val+1) n by omega)
          refine le_add_of_nonneg_of_le (nonneg _ _) ?_
          simpa [p,e,wall,last] using h
        simp only [wall,ite_eq_right last,Complex.ofReal_zero,norm_zero]
        exact add_nonneg (nonneg _ _) (nonneg _ _)
      · have e : j = l := Fin.ext (show j.val = i.val-1 by omega)
        refine le_add_of_le_of_nonneg ?_ (nonneg _ _)
        norm_num [p,e,coupling]
      · have e : j = u := Fin.ext (show j.val = min (i.val+1) n by omega)
        refine le_add_of_nonneg_of_le (nonneg _ _) ?_
        norm_num [p,e,coupling]
      · rw [norm_zero]
        exact add_nonneg (nonneg _ _) (nonneg _ _)
    _ = _ := by norm_num [Finset.sum_add_distrib,p]

theorem contraction {r : ℝ} (h : |r| ≤ 1/4) (n : ℕ) :
    ‖path n (wall n r) coupling‖ ≤ 1/2 := by
  refine SchurBound.bound (by norm_num) (rows h) fun j => ?_
  let M := path n (wall n r) coupling
  have he : Mᴴ = M := hermitian n (wall n r) coupling
  refine le_trans (le_of_eq ?_) (rows h j)
  apply Finset.sum_congr rfl
  intro i _
  change ‖M i j‖ = ‖M j i‖
  conv_rhs => rw [← he,Matrix.conjTranspose_apply,norm_star]

def data (n : ℕ) (r : ℝ) := datum n levels (wall n r) coupling

theorem agree (n : ℕ) (r s : ℝ) (w : List Label) (h : order w ≤ 2*n) :
    data n r w = data n s w := (sharp (coupled n) r s).1 w h

theorem fixed (r s : ℝ) (w : List Label) :
    ∀ᶠ n : ℕ in atTop, data n r w = data n s w := by
  filter_upwards [eventually_ge_atTop (order w)] with n h
  exact agree _ _ _ _ (by omega)

theorem uniform {r s : ℝ} (hr : |r| ≤ 1/4) (hs : |s| ≤ 1/4) (n : ℕ) (w : List Label) :
    ‖data n r w - data n s w‖ ≤ (1/4 : ℝ) ^ n := by
  by_cases h : order w ≤ 2*n
  · rw [agree n r s w h,sub_self,norm_zero]
    positivity
  have p := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (by omega : 2*n+1 ≤ order w)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((datum_bound levels (contraction hr n) w).trans p)
    ((datum_bound levels (contraction hs n) w).trans p)).trans (le_of_eq ?_))
  rw [pow_succ,pow_mul]
  norm_num
  ring

theorem all_orders {r s : ℝ} (hr : |r| ≤ 1/4) (hs : |s| ≤ 1/4) (w : ℕ → List Label) :
    AllOrders (fun n => data n r (w n)) (fun n => data n s (w n)) := by
  intro k
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have t := tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => norm_nonneg _)
  intro n
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^k)]
  exact mul_le_mul_of_nonneg_left (uniform hr hs n (w n)) (by positivity)

end
end Theory.JacobiMoments
