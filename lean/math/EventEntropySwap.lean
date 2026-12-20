import math.EventEntropyBalance

/-!
# Actual unitary systems realizing arbitrary positive integer counts

A single transposition is enough to give a nonzero transition.
This demonstrates how little the probability ratio alone says
about the detailed interactions or the absolute degeneracy.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

open Matrix
namespace Scatter

def perm {n m : ℕ} (f : Equiv.Perm (Sectors n m)) : Scatter n m := by
  refine ⟨⟨f.permMatrix ℂ,mem_unitaryGroup_iff.mpr ?_⟩⟩
  rw [star_eq_conjTranspose,conjTranspose_permMatrix,← permMatrix_mul,inv_mul_cancel,
    permMatrix_one]

def swap {n m : ℕ} (a : 0 < n) (b : 0 < m) : Scatter n m :=
  perm (Equiv.swap (.inl ⟨0,a⟩) (.inr ⟨0,b⟩))

theorem emits {n m : ℕ} (a : 0 < n) (b : 0 < m) :
    (swap a b).emit = 1/(m:ℝ) := by
  have e (i : Fin m) (j : Fin n) : (swap a b).chance (.inl j) (.inr i) =
      if j = ⟨0,a⟩ then (if i = ⟨0,b⟩ then 1 else 0) else 0 := by
    by_cases v : j = ⟨0,a⟩
    · subst j
      by_cases w : i = ⟨0,b⟩
      · subst i
        simp [chance,swap,perm,Equiv.Perm.permMatrix]
      simp [chance,swap,perm,Equiv.Perm.permMatrix,w,Ne.symm w]
    have q := Equiv.swap_apply_of_ne_of_ne
      (show (Sum.inl j : Sectors n m) ≠ .inl ⟨0,a⟩ by simpa)
      (show (Sum.inl j : Sectors n m) ≠ .inr ⟨0,b⟩ by simp)
    simp [chance,swap,perm,Equiv.Perm.permMatrix,q,v]
  simp [emit,e]

theorem absorbs {n m : ℕ} (a : 0 < n) (b : 0 < m) :
    (swap a b).absorb = 1/(n:ℝ) := by
  have h := (swap a b).balance a b
  rw [emits,mul_one_div_cancel (by positivity)] at h
  rw [eq_div_iff (by positivity),mul_comm,h]

end Scatter

def model (d : ℕ → ℕ) (p : ∀ n, 0 < d n) : States where
  count := d
  pos := p
  U n := Scatter.swap (p n) (p (n+1))
  signal n := by
    rw [Scatter.emits]
    exact one_div_pos.mpr (by exact_mod_cast p (n+1))

theorem spectators (S : States) {k : ℕ} (a : 0 < k) :
    ∃ T : States, T.odds = S.odds ∧ ∀ n, T.entropy n = log k + S.entropy n := by
  let T := model (fun n => k*S.count n) (fun n => Nat.mul_pos a (S.pos _))
  have u (n) : (T.count n:ℝ) = k*(S.count n:ℝ) := by simp [T,model]
  refine ⟨T,?_,fun n => ?_⟩
  · funext n
    rw [T.count_ratio,S.count_ratio,u,u,mul_div_mul_left _ _ (by positivity)]
  have b := S.pos n
  rw [States.entropy,States.entropy,u,log_mul (by positivity) (by positivity)]

end
end Theory.EventGeometry.Entropy
