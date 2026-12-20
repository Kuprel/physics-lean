import math.ThermalEmbedding
import math.ThermalCount

/-!
# Comparing exact levels with finite windows

At prescribed excitation levels A and B, the number of possible
auxiliary records for the injection is at most 32^n (A+1) (B+1).
The input window can be any set with the necessary energy margin.
-/
namespace Theory.ThermalCircle.Exact
noncomputable section
set_option autoImplicit false
open Real Set

variable {n A B : ℕ} {E F : ℝ}

def records (n A B : ℕ) :=
  (univ : Set (Fin n → Tag)) ×ˢ Iic A ×ˢ Iic B

theorem records_finite (n A B : ℕ) : (records n A B).Finite :=
  finite_univ.prod ((finite_Iic A).prod (finite_Iic B))

theorem records_size (n A B : ℕ) :
    (records n A B).ncard = 32^n*((A+1)*(B+1)) := by
  rw [records,ncard_prod,ncard_prod,ncard_univ,Nat.card_eq_fintype_card]
  simp [Tag]

theorem finite (hn : 0 < n) (A B : ℕ) : (fixed n A B).Finite := by
  let a := exp (-1*((A:ℝ)-n/48) - 1*((B:ℝ)-n/48))
  apply WindowCount.finite ((copies hn rfl).finite 1 1 one_pos one_pos) _ a (exp_pos _)
  intro u h
  change a ≤ exp (-1*plus n u - 1*minus n u)
  rw [h.1,h.2]

theorem lower_card (hn : 0 < n) (U : Set (System n))
    (h : ∀ u ∈ U, plus n u + 3*n ≤ A ∧ minus n u + 3*n ≤ B) :
    U.ncard ≤ (fixed n A B).ncard * (32^n*((A+1)*(B+1))) := by
  let j : Fin n := ⟨0,hn⟩
  rw [← records_size,← ncard_prod]
  refine ncard_le_ncard_of_injOn (encode j A B) ?_ (injective j A B).injOn
    ((finite hn A B).prod (records_finite n A B))
  intro u hu
  have a : total (lane Prod.fst u) ≤ A := by
    exact_mod_cast (budget Prod.fst u).trans (h u hu).1
  have b : total (lane Prod.snd u) ≤ B := by
    exact_mod_cast (budget Prod.snd u).trans (h u hu).2
  exact ⟨at_target j u a b,mem_univ _,a,b⟩

theorem lower_window (hn : 0 < n)
    (a : E + 4*spread hn E F*E + 3*n ≤ A)
    (b : F + 4*spread hn E F*F + 3*n ≤ B) :
    (window hn E F).ncard ≤ (fixed n A B).ncard * (32^n*((A+1)*(B+1))) := by
  apply lower_card hn
  intro u hu
  obtain ⟨x,y⟩ := hu
  constructor
  · linarith [(abs_le.mp x).2]
  · linarith [(abs_le.mp y).2]

theorem upper_window (hn : 0 < n)
    (hE : 0 ≤ (A:ℝ)-n/48) (hF : 0 ≤ (B:ℝ)-n/48) :
    fixed n A B ⊆ window hn ((A:ℝ)-n/48) ((B:ℝ)-n/48) := by
  rintro u ⟨a,b⟩
  rw [window,mem_ofPred_eq,a,b,sub_self,sub_self,abs_zero]
  unfold spread CardyCount.width
  constructor <;> positivity

def overhead (n A B : ℕ) :=
  log (32^n : ℝ) + log ((A:ℝ)+1) + log ((B:ℝ)+1)

theorem entropy_bound (hn : 0 < n)
    (a : E + 4*spread hn E F*E + 3*n ≤ A)
    (b : F + 4*spread hn E F*F + 3*n ≤ B)
    (h : 0 < (window hn E F).ncard) :
    0 < (fixed n A B).ncard ∧
      log ((window hn E F).ncard : ℝ) - overhead n A B ≤ log ((fixed n A B).ncard : ℝ) := by
  have z := lower_window hn a b
  have p : 0 < (fixed n A B).ncard := Nat.pos_of_ne_zero fun e => by
    rw [e,zero_mul] at z
    exact h.not_ge z
  have q := Real.log_le_log (show (0:ℝ) < (window hn E F).ncard by exact_mod_cast h)
    (Nat.cast_le (α := ℝ) |>.mpr z)
  push_cast at q
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at q
  refine ⟨p,?_⟩
  unfold overhead
  linarith

end
end Theory.ThermalCircle.Exact
