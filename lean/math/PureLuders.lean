import math.PurePointer

/-!
# Repeatability and the Lüders instrument

A branch can have arbitrarily many Kraus operators. The conditions on
probabilities are equations between Heisenberg effects. Commuting tests
include every Hermitian matrix in a degenerate block.
-/
noncomputable section
namespace Theory.SharpInstrument
open Matrix Measurement QuantumChannels Pointer
open scoped ComplexOrder

variable {N I J : Type*} [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]
  {P : I → Matrix N N ℂ} {L : I → J → Matrix N N ℂ}

/-- Sharp outcome statistics. -/
def Sharp (P : I → Matrix N N ℂ) (L : I → J → Matrix N N ℂ) :=
  ∀ i, ∑ j, (L i j)ᴴ * L i j = P i

/-- On measuring the same observable immediately, the effect of obtaining
i twice coincides with that of obtaining i on the first measurement. -/
def Repeatable (P : I → Matrix N N ℂ) (L : I → J → Matrix N N ℂ) :=
  ∀ i, pull (L i) (P i) = P i

def Undisturbed (P : I → Matrix N N ℂ) (L : I → J → Matrix N N ℂ) :=
  ∀ X : Matrix N N ℂ, X.IsHermitian → (∀ i, X * P i = P i * X) →
    ∑ i, pull (L i) X = X

theorem right_support (h : Projective P) (hl : Sharp P L) (i : I) (j : J) :
    L i j * P i = L i j := by
  let Q := 1 - P i
  have z : P i * Q = 0 := by rw [show Q = 1 - P i from rfl,mul_sub,mul_one,h.idem,sub_self]
  have a : ∑ j, (L i j * Q)ᴴ * (L i j * Q) = 0 := by
    have b (j : J) : (L i j * Q)ᴴ * (L i j * Q) = Qᴴ * ((L i j)ᴴ * L i j) * Q := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp only [b,← Matrix.sum_mul,← Matrix.mul_sum]
    rw [hl i,Matrix.mul_assoc,z,Matrix.mul_zero]
  have s : L i j * (1 - P i) = 0 := square_zero (V := fun j => L i j * Q) a j
  rw [mul_sub,mul_one,sub_eq_zero] at s
  exact s.symm

theorem repeatable_iff (h : Projective P) (hl : Sharp P L) :
    Repeatable P L ↔ ∀ i j, P i * L i j = L i j := by
  constructor
  · intro hr i j
    let Q := 1 - P i
    have hh : Qᴴ = Q := by simp only [Q,conjTranspose_sub,conjTranspose_one,(h.hermitian i).eq]
    have he : Q * Q = Q := by
      simp only [Q,sub_mul,mul_sub,one_mul,mul_one,h.idem,sub_self,sub_zero]
    have b (j : J) : (Q * L i j)ᴴ * (Q * L i j) =
        (L i j)ᴴ * L i j - (L i j)ᴴ * P i * L i j := by
      rw [conjTranspose_mul,hh,Matrix.mul_assoc,← Matrix.mul_assoc Q Q,he]
      simp only [Q,sub_mul,one_mul,mul_sub,Matrix.mul_assoc]
    have a : ∑ j, (Q * L i j)ᴴ * (Q * L i j) = 0 := by
      simp only [b,Finset.sum_sub_distrib,hl i]
      exact sub_eq_zero.mpr (hr i).symm
    have s : (1 - P i) * L i j = 0 := square_zero (V := fun j => Q * L i j) a j
    rw [sub_mul,one_mul,sub_eq_zero] at s
    exact s.symm
  · intro hr i
    simpa only [pull,Matrix.mul_assoc,hr i] using hl i

theorem output_support (h : Projective P) (hl : Sharp P L) (hr : Repeatable P L)
    (i : I) (ρ : Matrix N N ℂ) : P i * evolve (L i) ρ = evolve (L i) ρ := by
  simp only [evolve,Matrix.mul_sum,← Matrix.mul_assoc,(repeatable_iff h hl).mp hr i]

theorem block_reading (h : Projective P) (hl : Sharp P L)
    (hn : Undisturbed P L) (i : I) {X : Matrix N N ℂ} (hx : X.IsHermitian)
    (hc : ∀ k, X * P k = P k * X) : pull (L i) X = P i * X * P i := by
  classical
  have s (k : I) (j : J) : L k j * P i = if k = i then L k j else 0 := by
    split
    · subst k; exact right_support h hl i j
    · rename_i hki
      rw [← right_support h hl k j,Matrix.mul_assoc,h.orthogonal k i hki,Matrix.mul_zero]
  have b (k : I) : P i * pull (L k) X * P i = if k = i then pull (L i) X else 0 := by
    have eq (j : J) : P i * ((L k j)ᴴ * X * L k j) * P i =
        (L k j * P i)ᴴ * X * (L k j * P i) := by
      simp only [conjTranspose_mul,(h.hermitian i).eq,Matrix.mul_assoc]
    rw [pull,Matrix.mul_sum,Matrix.sum_mul]
    by_cases hk : k = i
    · simp only [eq,s,ite_eq_left hk]
      subst k
      rfl
    · simp [eq,s,hk]
  conv_rhs => rw [← hn X hx hc]
  rw [Matrix.mul_sum,Matrix.sum_mul]
  simp [b]

theorem repeatable_of_undisturbed (h : Projective P) (hl : Sharp P L)
    (hn : Undisturbed P L) : Repeatable P L := by
  intro i
  have comm (k : I) : P i * P k = P k * P i := by
    by_cases hik : i = k
    · rw [hik]
    · rw [h.orthogonal i k hik,h.orthogonal k i (Ne.symm hik)]
  rw [block_reading h hl hn i (h.hermitian i) comm,h.idem,h.idem]

theorem instrument_effect (h : Projective P) (hl : Sharp P L) (hn : Undisturbed P L)
    (i : I) {X : Matrix N N ℂ} (hx : X.IsHermitian) :
    pull (L i) X = P i * X * P i := by
  have hr := (repeatable_iff h hl).mp (repeatable_of_undisturbed h hl hn) i
  let Y := P i * X * P i
  have hy : Y.IsHermitian := by
    change Yᴴ = Y
    simp only [Y,conjTranspose_mul,hx.eq,(h.hermitian i).eq,Matrix.mul_assoc]
  have hc (k : I) : Y * P k = P k * Y := by
    unfold Y
    rw [Matrix.mul_assoc _ (P i),← Matrix.mul_assoc (P k),← Matrix.mul_assoc (P k)]
    by_cases hik : i = k
    · subst k; rw [h.idem]
    · rw [h.orthogonal i k hik,h.orthogonal k i (Ne.symm hik),mul_zero,zero_mul,zero_mul]
  have b (j : J) : (L i j)ᴴ * Y * L i j = (L i j)ᴴ * X * L i j := by
    have a : (L i j)ᴴ * P i = (L i j)ᴴ := by
      simpa only [conjTranspose_mul,(h.hermitian i).eq] using congrArg Matrix.conjTranspose (hr j)
    simp only [Y,Matrix.mul_assoc,hr,← Matrix.mul_assoc (L i j)ᴴ (P i),a]
  have eq := block_reading h hl hn i hy hc
  simp only [pull,b] at eq
  simpa only [pull,Y,Matrix.mul_assoc,h.idem,← Matrix.mul_assoc (P i) (P i)] using eq

/-- Subnormalized update. Dividing by the common positive Born weight gives
the normalized update, even when a projection has rank greater than one. -/
theorem luders (h : Projective P) (hl : Sharp P L) (hn : Undisturbed P L)
    (i : I) {ρ : Matrix N N ℂ} (hp : ρ.PosSemidef) :
    evolve (L i) ρ = P i * ρ * P i := by
  let D := evolve (L i) ρ - P i * ρ * P i
  have hd : D.IsHermitian := by
    change Dᴴ = D
    rw [show D = _ from rfl,conjTranspose_sub,(evolve_pos _ hp).isHermitian.eq]
    simp only [D,conjTranspose_mul,(h.hermitian i).eq,hp.isHermitian.eq,Matrix.mul_assoc]
  apply sub_eq_zero.mp
  change D = 0
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [hd.eq]
  change ((evolve (L i) ρ - P i * ρ * P i) * D).trace = 0
  rw [sub_mul,trace_sub,pairing,instrument_effect h hl hn i hd,sub_eq_zero,
    Matrix.mul_assoc (P i * ρ),Matrix.mul_assoc (P i) ρ,trace_mul_comm (P i)]
  simp only [Matrix.mul_assoc]

/-- Two nonzero slots on three levels. The first branch exchanges the two
basis vectors of its slot, leaving every immediate repeat certain. -/
def slot : Bool → Matrix (Fin 3) (Fin 3) ℂ
  | true => !![1,0,0;0,1,0;0,0,0]
  | false => !![0,0,0;0,0,0;0,0,1]

def flip : Bool → Unit → Matrix (Fin 3) (Fin 3) ℂ
  | true, _ => !![0,1,0;1,0,0;0,0,0]
  | false, _ => slot false

theorem degenerate_example :
    Projective slot ∧ Sharp slot flip ∧ Repeatable slot flip ∧
    ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      slot true * ρ * slot true = ρ ∧ evolve (flip true) ρ ≠ ρ := by
  have p : Projective slot := by
    constructor
    · intro i; cases i <;> change _ᴴ = _ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [slot]
    · intro i; cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [slot,Matrix.mul_apply,Fin.sum_univ_succ]
    · intro i j h; cases i <;> cases j <;> try contradiction
      all_goals ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [slot,Matrix.mul_apply,Fin.sum_univ_succ]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [Fintype.sum_bool,slot,Matrix.one_apply]
  have s : Sharp slot flip := by
    intro i; cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [flip,slot,Matrix.mul_apply,Fin.sum_univ_succ]
  refine ⟨p,s,(repeatable_iff p s).mpr ?_,single 0 0 1,?_,?_,?_,?_⟩
  · intro i j; cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [flip,slot,Matrix.mul_apply,Fin.sum_univ_succ]
  · rw [← diagonal_single]
    exact PosSemidef.diagonal (by intro a; fin_cases a <;> simp)
  · simp
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [slot,Matrix.mul_apply,Fin.sum_univ_succ,single_apply,vecMul,dotProduct]
  · intro he
    have e := congrArg (fun M => M 0 0) he
    simp [evolve,flip,Matrix.mul_apply,Fin.sum_univ_succ,single_apply,vecMul,dotProduct] at e

end Theory.SharpInstrument
