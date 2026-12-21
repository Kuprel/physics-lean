import math.SingletClusters

/-!
# Uncoloured realization and finite-colour relations

The uncoloured vectors are superpositions of orthogonal cluster
layers. Changing the number of colours changes only their coefficients.
At degree k, the relations between states can only weaken as the number
of colours increases, and stabilize at k colours.
-/
namespace Theory.SingletClusters
noncomputable section
set_option autoImplicit false
open BosonPermanent ColourSupport
open SingletPackets (Coloured)
open scoped InnerProductSpace ComplexConjugate Classical

variable {A B H J : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D E r : ℕ}

def assemble (D : ℕ) (x : Legs A → H) : Fock (Fock H) :=
  ∑ r ∈ Finset.range (D+1), (Real.sqrt (D.choose r) : ℂ) • layer x r

theorem assemble_inner (D : ℕ) (x : Legs A → H) (y : Legs B → H) :
    ⟪assemble D x,assemble D y⟫_ℂ = ⟪raw D x,raw D y⟫_ℂ := by
  rw [expansion,assemble,assemble,sum_inner]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem r hr]
  · rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
      ← Complex.ofReal_mul,← sq,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  intro s _ h
  rw [inner_smul_left,inner_smul_right,SingletClusters.orthogonal x y (Ne.symm h),
    mul_zero,mul_zero]

theorem layer_zero (x : Legs A → H) (h : Fintype.card A < r) : layer x r = 0 := by
  have : IsEmpty (Onto A r) := ⟨fun a => by
    have hc := Fintype.card_le_of_surjective _ a.property
    rw [Fintype.card_fin] at hc
    exact h.not_ge hc⟩
  simp [layer]

variable [Fintype J]

def relation (D : ℕ) (c : J → ℂ) (x : J → Legs A → H) : Fock (Coloured D H) :=
  ∑ j, c j • raw D (x j)

def coefficient (c : J → ℂ) (x : J → Legs A → H) (r : ℕ) : Fock (Fock H) :=
  ∑ j, c j • layer (x j) r

theorem norm_expansion (D : ℕ) (c : J → ℂ) (x : J → Legs A → H) :
    ‖relation D c x‖ ^ 2 =
      ∑ r ∈ Finset.range (D+1), (D.choose r:ℝ) * ‖coefficient c x r‖ ^ 2 := by
  have e : ⟪relation D c x,relation D c x⟫_ℂ =
      ∑ r ∈ Finset.range (D+1), (D.choose r:ℂ) *
        ⟪coefficient c x r,coefficient c x r⟫_ℂ := by
    simp only [relation,coefficient,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
      expansion,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range (D+1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Finset.range (D+1))]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_pow] using! e

theorem null_iff (D : ℕ) (c : J → ℂ) (x : J → Legs A → H) :
    relation D c x = 0 ↔ ∀ r ≤ D, coefficient c x r = 0 := by
  rw [← norm_eq_zero,← sq_eq_zero_iff,norm_expansion,
    Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)]
  constructor
  · intro h r hr
    have p : (0:ℝ) < D.choose r := by exact_mod_cast Nat.choose_pos hr
    have z := h r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left p.ne'))
  intro h r hr
  rw [h r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)),norm_zero,zero_pow (by decide),mul_zero]

theorem fewer (h : E ≤ D) (c : J → ℂ) (x : J → Legs A → H)
    (z : relation D c x = 0) : relation E c x = 0 :=
  (null_iff E c x).mpr fun r hr => (null_iff D c x).mp z r (hr.trans h)

theorem stable (h : Fintype.card A ≤ D) (c : J → ℂ) (x : J → Legs A → H) :
    relation D c x = 0 ↔ ∀ E, relation E c x = 0 := by
  refine ⟨fun z E => (null_iff E c x).mpr fun r _ => ?_,fun z => z D⟩
  by_cases hr : r ≤ D
  · exact (null_iff D c x).mp z r hr
  have he : Fintype.card A < r := lt_of_le_of_lt h (lt_of_not_ge hr)
  simp only [coefficient,layer_zero _ he,smul_zero,Finset.sum_const_zero]

end
end Theory.SingletClusters
