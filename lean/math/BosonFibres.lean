import math.BosonPermanent

/-!
# Orthogonal species factorize the permanent

A packet can be indexed by any finite type. Between two such packets
the permanent runs over equivalences, so it vanishes in unequal degrees.
When different species have zero contraction, the whole permanent is
the product of the individual species permanents. Empty fibres are
included, and no choice of ordering of the particles appears in the answer.
-/
namespace Theory.BosonPermanent
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

variable {A B C H : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def packet (x : A → H) : Fock H := sym (x ∘ (Fintype.equivFin A).symm)

def contractions (g : A → B → ℂ) := ∑ e : A ≃ B, ∏ i, g i (e i)

theorem packet_inner (x : A → H) (y : B → H) :
    ⟪packet x,packet y⟫_ℂ = contractions (fun i j => ⟪x i,y j⟫_ℂ) := by
  by_cases h : Fintype.card A = Fintype.card B
  · let p := (Fintype.equivFin A).symm
    let q := (Fintype.equivFin B).symm
    have aux {n m : ℕ} (p : Fin n ≃ A) (q : Fin m ≃ B) (he : n = m) :
        ⟪sym (x ∘ p),sym (y ∘ q)⟫_ℂ = contractions (fun i j => ⟪x i,y j⟫_ℂ) := by
      subst m
      rw [sym_inner]
      unfold permanent contractions
      refine Fintype.sum_equiv (Equiv.equivCongr p q) _ _ (fun e => ?_)
      rw [← Equiv.prod_comp p]
      simp only [Equiv.equivCongr_apply_apply,Equiv.symm_apply_apply,Function.comp_apply]
    exact aux p q h
  have : IsEmpty (A ≃ B) := ⟨fun e => h (Fintype.card_congr e)⟩
  rw [packet,packet,orthogonal _ _ h]
  simp [contractions]

section
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {a : A → C} {b : B → C}

abbrev BySpecies (a : A → C) (b : B → C) :=
  ∀ c, {i // a i = c} ≃ {j // b j = c}

theorem glue_at (e : BySpecies a b) (c : C) (i : {i // a i = c}) :
    Equiv.ofFiberEquiv e i.val = (e c i).val := by
  rcases i with ⟨i,rfl⟩
  rfl

theorem glue_injective : Function.Injective (Equiv.ofFiberEquiv (f := a) (g := b)) := by
  intro p q h
  funext c
  apply Equiv.ext
  intro i
  apply Subtype.ext
  rw [← glue_at,← glue_at,h]

theorem glue_range (e : A ≃ B) (h : ∀ i, a i = b (e i)) :
    e ∈ Set.range (Equiv.ofFiberEquiv (f := a) (g := b)) := by
  let p : BySpecies a b := fun c => e.subtypeEquiv (fun i => by rw [h])
  exact ⟨p,Equiv.ext fun i => rfl⟩

end

variable [Fintype C] [DecidableEq C]

theorem factor (a : A → C) (b : B → C) (g : A → B → ℂ) :
    contractions (fun i j => if a i = b j then g i j else 0) =
      ∏ c, contractions (fun (i : {i // a i = c}) (j : {j // b j = c}) => g i.val j.val) := by
  unfold contractions
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_of_injective Equiv.ofFiberEquiv glue_injective
  · intro e he
    have bad : ¬ ∀ i, a i = b (e i) := fun h => he (glue_range e h)
    obtain ⟨i,hi⟩ := not_forall.mp bad
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  intro p
  rw [← Fintype.prod_fiberwise a]
  refine Finset.prod_congr rfl (fun c _ => Finset.prod_congr rfl fun i _ => ?_)
  dsimp only
  rw [ite_eq_left (Equiv.ofFiberEquiv_map p i.val).symm,glue_at]

theorem species (a : A → C) (b : B → C) (x : A → H) (y : B → H) :
    contractions (fun i j => if a i = b j then ⟪x i,y j⟫_ℂ else 0) =
      ∏ c, ⟪packet (fun i : {i // a i = c} => x i),
        packet (fun j : {j // b j = c} => y j)⟫_ℂ := by
  simp only [packet_inner]
  exact factor a b (fun i j => ⟪x i,y j⟫_ℂ)

end
end Theory.BosonPermanent
