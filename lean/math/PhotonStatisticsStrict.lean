import math.PhotonStatisticsCriterion

/-!
# Full count distributions with strict adjacent moment inequalities

The weights 1+C r^|j-m| grow at most exponentially. Dividing by j!
and normalizing gives a photon-number distribution with no holes.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {m j k q : ℕ} {r C Z : ℝ} {P : ℕ → ℝ}

def folded (m : ℕ) (r C : ℝ) (j : ℕ) := 1+C*r^(m-j+(j-m))

theorem folded_pos (m : ℕ) (u : 1 < r) (v : 0 < C) (j : ℕ) :
    0 < folded m r C j := by
  have := zero_lt_one.trans u
  unfold folded
  positivity

theorem normalize (m : ℕ) (u : 1 < r) (v : 0 < C) :
    ∃ (P : ℕ → ℝ) (Z : ℝ), HasSum P 1 ∧ (∀ n, 0 < P n) ∧ 0 < Z ∧
      ∀ n, data P n = folded m r C n / Z := by
  let f := fun j : ℕ => folded m r C j / (j.factorial:ℝ)
  have fpos (j) : 0 < f j := div_pos (folded_pos m u v j) (by positivity)
  have e : HasSum (fun n : ℕ => r^n / n.factorial) (exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have t : Summable f := by
    apply Summable.of_nonneg_of_le (fun j => (fpos j).le) _
      (e.summable.mul_left (1+C*r^m))
    intro j
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := pow_le_pow_right₀ u.le (show m-j+(j-m) ≤ m+j by omega)
    rw [pow_add r m j] at h
    unfold folded
    linarith only [one_le_pow₀ (n:=j) u.le, mul_le_mul_of_nonneg_left h v.le]
  let Z := ∑' j, f j
  have p : 0 < Z := t.tsum_pos (fun j => (fpos j).le) 0 (fpos 0)
  refine ⟨fun n => f n/Z,Z,?_,fun n => div_pos (fpos n) p,p,fun n => ?_⟩
  · have h := t.hasSum.div_const Z
    rw [show ∑' j, f j = Z from rfl,div_self p.ne'] at h
    exact h
  simp only [data,f]
  field_simp

theorem convex_at (m : ℕ) (u : 1 < r) (v : 0 < C) (j : ℕ) :
    folded m r C (j+1)^2 < folded m r C j * folded m r C (j+2) := by
  have h := zero_lt_one.trans u
  have f (k : ℕ) : (1+C*r^(k+1))^2 < (1+C*r^k)*(1+C*r^(k+2)) := by
    rw [pow_succ r k,pow_add r k 2]
    linarith only [mul_pos (mul_pos v (pow_pos h k)) (sq_pos_of_pos (sub_pos.mpr u))]
  unfold folded
  by_cases p : j+2 ≤ m
  · rw [show m-(j+1)+(j+1-m) = m-(j+2)+1 by omega,
      show m-j+(j-m) = m-(j+2)+2 by omega,show m-(j+2)+(j+2-m) = m-(j+2) by omega,
      mul_comm (1+C*r^(m-(j+2)+2))]
    exact f _
  by_cases q : m ≤ j
  · rw [show m-(j+1)+(j+1-m) = j-m+1 by omega,
      show m-j+(j-m) = j-m by omega,show m-(j+2)+(j+2-m) = j-m+2 by omega]
    exact f _
  rw [show m-(j+1)+(j+1-m) = 0 by omega,
    show m-j+(j-m) = 1 by omega,show m-(j+2)+(j+2-m) = 1 by omega,
    pow_zero,pow_one,← sq]
  exact pow_lt_pow_left₀ (by linarith only [mul_lt_mul_of_pos_left u v]) (by positivity)
    (by decide)

def strict (P : ℕ → ℝ) := ∀ j, data P (j+1)^2 < data P j * data P (j+2)

theorem strict_of (u : 1 < r) (v : 0 < C) (p : 0 < Z)
    (e : ∀ j, data P j = folded m r C j / Z) : strict P := by
  intro j
  rw [e,e,e,div_pow,div_mul_div_comm,← sq]
  exact div_lt_div_of_pos_right (convex_at m u v j) (sq_pos_of_pos p)

theorem increasing (p : ∀ i, 0 < P i) (h : strict P) (u : 0 < q) :
    StrictMono (fun j => data P (j+q)/data P j) := by
  have m (i) : 0 < data P i := mul_pos (by positivity) (p i)
  have n : StrictMono (fun i => data P (i+1)/data P i) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [div_lt_div_iff₀ (m _) (m _),← sq,mul_comm (data P (i+1+1))]
    exact h i
  apply strictMono_nat_of_lt_succ
  intro i
  have r := n (show i < i+q by omega)
  rw [div_lt_div_iff₀ (m _) (m _),mul_comm (data P (i+1))] at r
  rw [div_lt_div_iff₀ (m _) (m _),show i+1+q = i+q+1 by omega]
  exact r

end
end Theory.PhotonStatistics
