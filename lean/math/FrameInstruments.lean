import math.FrameReadouts

/-!
# Projective dilation and repeatability

Each finite POVM is a compression of projections. A second run of the
square-root instrument necessarily repeats the first label, for every
input, exactly when the original effects are mutually orthogonal projections.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateEffects StateAutomorphisms Measurement
open scoped MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => Matrix ι ι ℂ
variable {f : κ → ListSpace ι → ℝ} {E : κ → Matrix ι ι ℂ}

def slot (ι : Type) [DecidableEq ι] (i : κ) : Matrix (ι × κ) (ι × κ) ℂ :=
  diagonal fun a => if a.2 = i then 1 else 0

theorem slots (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Projective (slot ι : κ → _) := by
  constructor
  · intro i
    ext x y
    by_cases h : x = y
    · subst y; simp [slot]
    · simp [slot,h,Ne.symm h]
  · intro i
    rw [slot,diagonal_mul_diagonal]
    congr 1
    funext a
    split <;> simp
  · intro i j hij
    rw [slot,slot,diagonal_mul_diagonal]
    have h (a : ι × κ) :
        (if a.2 = i then (1 : ℂ) else 0) * (if a.2 = j then (1 : ℂ) else 0) = 0 := by
      by_cases e : a.2 = i <;> simp [e,hij]
    simp_rw [h]
    exact diagonal_zero
  · ext a b
    by_cases e : a = b
    · subst b; simp [slot,Matrix.sum_apply]
    · simp [slot,Matrix.sum_apply,Matrix.one_apply,e]

theorem slot_compression (K : κ → M) (i : κ) :
    (writer K)ᴴ * slot ι i * writer K = (K i)ᴴ * K i := by
  rw [Matrix.mul_assoc]
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [slot,diagonal_mul,writer,conjTranspose_apply,of_apply]
  simp [ite_mul,mul_ite,Matrix.mul_apply]

/-- The same label projections work for every collection of effects
with these dimensions. Only the embedding varies. -/
theorem POVM.naimark (h : POVM f E) :
    ∃ (V : Matrix (ι × κ) ι ℂ) (P : κ → Matrix (ι × κ) (ι × κ) ℂ),
      Vᴴ * V = 1 ∧ Projective P ∧ ∀ i, Vᴴ * P i * V = E i := by
  refine ⟨writer (roots E),slot ι,writer_isometry _ h.normalized,slots _ _,fun i => ?_⟩
  rw [slot_compression,roots_self,h.square]

/-- The joint probability of i then j for the square-root update.
Keeping the first branch unnormalized also handles zero probabilities. -/
def twice (E : κ → M) (i j : κ) (p : ListSpace ι) : ℝ :=
  odds (E j) (branch (roots E) (decode ι p) i)

omit [DecidableEq κ] [Fintype κ] in
theorem sequential_effect (E : κ → M) (i j : κ) (p : ListSpace ι) :
    twice E i j p = odds (roots E i * E j * roots E i) (decode ι p) := by
  rw [twice,branch_eq,roots_self]
  change (E j * (roots E i * decode ι p * roots E i)).trace.re = _
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  rfl

/-- Repeatability is a property of a specified update, here the positive
square roots. It does not follow from the single-run probabilities alone. -/
theorem POVM.repeatable_iff (h : POVM f E) :
    (∀ p, Law p → ∀ i j, twice E i j p = if i = j then f i p else 0) ↔ Projective E := by
  constructor
  · intro same
    have products (i j : κ) : roots E i * E j * roots E i = if i = j then E i else 0 := by
      have pos : (roots E i * E j * roots E i).PosSemidef := by
        simpa only [roots_self] using (h.pos j).conjTranspose_mul_mul_same (roots E i)
      apply separate pos.isHermitian (by split; exact (h.pos _).isHermitian; exact isHermitian_zero)
      intro X hx
      have p := same _ (table_law hx) i j
      rw [sequential_effect,h.read i _ (table_law hx),decode_table hx.1.isHermitian] at p
      by_cases e : i = j
      · simpa only [ite_eq_left e] using p
      · rw [ite_eq_right e] at p ⊢
        rw [p]
        simp [odds]
    have idem (i : κ) : E i * E i = E i := by
      have p := products i i
      rw [ite_eq_left rfl] at p
      calc
        _ = roots E i * roots E i * (roots E i * roots E i) := by rw [h.square]
        _ = _ := by rw [Matrix.mul_assoc,← Matrix.mul_assoc (roots E i) (roots E i) (roots E i),
            h.square,← Matrix.mul_assoc,p]
    have root (i : κ) : roots E i = E i := CFC.sqrt_unique (idem i) (h.pos i).nonneg
    refine ⟨fun i => (h.pos i).isHermitian,idem,?_,h.complete⟩
    intro i j hij
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,(h.pos i).isHermitian.eq,(h.pos j).isHermitian.eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc (E i),idem,← Matrix.mul_assoc]
    simpa only [root,ite_eq_right hij.symm] using products j i
  · intro proj p hp i j
    have root : roots E i = E i := CFC.sqrt_unique (proj.idem i) (h.pos i).nonneg
    rw [sequential_effect,root]
    by_cases e : i = j
    · subst j
      rw [proj.idem,proj.idem,ite_eq_left rfl,h.read _ _ hp]
    · rw [proj.orthogonal i j e,Matrix.zero_mul,ite_eq_right e]
      simp [odds]

end
end Theory.FrameTheory
