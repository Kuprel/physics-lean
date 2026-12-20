import math.D3Regulator
import math.FermiDeterminant
import Mathlib.Order.Interval.Finset.Fin

/-!
# Gaps in a filled Fermi sea

An occupation at charge N−i lifts all particles from row i up by
one step. The resulting levels are strictly increasing. Taking
successive gaps recovers every brane count. This uses the finite
fermion coordinates of Dhar, Mandal and Suryanarayana, section 2.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset

abbrev Rows (N : ℕ) := {s : Levels N // StrictMono s}
abbrev Diagram (N : ℕ) := Index (positiveCharge (N := N))

variable {N : ℕ}

def column (N : ℕ) : Fin N ↪ Slot N where
  toFun i := ⟨N-i.val,by omega⟩
  inj' i j e := by
    have d : N-i.val = N-j.val := congrArg Fin.val e
    exact Fin.ext (by omega)

theorem column_range (N : ℕ) : Set.range (column N) = {j | positiveCharge j} := by
  ext j
  constructor
  · rintro ⟨i,rfl⟩
    change 0 < N-i.val
    omega
  intro h
  change 0 < j.val at h
  refine ⟨⟨N-j.val,by omega⟩,Fin.ext ?_⟩
  change N-(N-j.val) = j.val
  omega

def gaps (N : ℕ) : Diagram N ≃ Levels N :=
  (Equiv.ofBijective _ (occupations_bijective (column N) (column_range N))).trans
    Finsupp.equivFunOnFinite

theorem gap (a : Diagram N) (i : Fin N) : gaps N a i = a.2.val (column N i) := rfl

def cumulative (f : Levels N) (i : Fin N) := i.val + ∑ j ∈ Iic i, f j

theorem increasing (f : Levels N) : StrictMono (cumulative f) := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h (sum_le_sum_of_subset (Iic_subset_Iic.mpr h.le))

theorem first (f : Levels (N+1)) : cumulative f 0 = f 0 := by
  have e : Iic (0 : Fin (N+1)) = {0} := by ext i; simp
  simp [cumulative,e]

theorem next (f : Levels (N+1)) (i : Fin N) :
    cumulative f i.succ = cumulative f i.castSucc + 1 + f i.succ := by
  have e : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    rw [mem_Iic,mem_insert,mem_Iic,Fin.le_def,Fin.ext_iff,Fin.le_def,Fin.val_succ,Fin.val_castSucc]
    omega
  have d : i.succ ∉ Iic i.castSucc := by rw [mem_Iic]; exact not_le.mpr Fin.castSucc_lt_succ
  rw [cumulative,cumulative,e,sum_insert d,Fin.val_succ,Fin.val_castSucc]
  omega

def difference (s : Levels (N+1)) : Levels (N+1) :=
  Fin.cases (s 0) (fun i => s i.succ - (s i.castSucc + 1))

theorem restore (f : Levels (N+1)) : difference (cumulative f) = f := by
  ext i
  induction i using Fin.cases with
  | zero => simp [difference,first]
  | succ i => simp [difference,next]

theorem recover (s : Rows (N+1)) : cumulative (difference s.val) = s.val := by
  ext i
  induction i using Fin.induction with
  | zero => simp [first,difference]
  | succ i ih =>
    rw [next,ih,difference,Fin.cases_succ,Nat.add_sub_of_le (s.property Fin.castSucc_lt_succ)]

def rows (N : ℕ) : Levels N ≃ Rows N := by
  refine Equiv.ofBijective (fun f => ⟨cumulative f,increasing f⟩) ?_
  cases N with
  | zero =>
    constructor
    · exact fun _ _ _ => funext fun i => Fin.elim0 i
    exact fun s => ⟨s.val,Subtype.ext (funext fun i => Fin.elim0 i)⟩
  | succ N =>
    exact ⟨fun a b e => (restore a).symm.trans
      ((congrArg difference (congrArg Subtype.val e)).trans (restore b)),
      fun s => ⟨difference s.val,Subtype.ext (recover s)⟩⟩

def fill (N : ℕ) := (gaps N).trans (rows N)

theorem entry (a : Diagram N) (i : Fin N) :
    (fill N a).val i = i.val + ∑ j ∈ Iic i, a.2.val (column N j) := rfl

theorem staircase (f : Levels N) :
    (∑ i, cumulative f i) = (∑ i : Fin N, i.val) + ∑ j, f j * (N-j.val) := by
  have e (i : Fin N) : Iic i = univ.filter fun j => j ≤ i := by ext; simp
  simp only [cumulative,e,sum_filter,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have d : (univ.filter fun i => j ≤ i) = Ici j := by ext; simp
  rw [← sum_filter,d,sum_const,Fin.card_Ici,smul_eq_mul,mul_comm]

theorem total_weight (a : Diagram N) :
    (∑ i, (fill N a).val i) = ground N + indexDegree a := by
  have d := degree_eq (column N) (column_range N) a
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)] at d
  have g : ground N = ∑ i : Fin N, i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,ground_value]
  change (∑ i, cumulative (gaps N a) i) = _
  rw [staircase,g,← d]
  simp only [nsmul_eq_mul,Nat.cast_id]
  rfl

end
end Theory.Giant.Sea
