import math.SingletMinor

/-!
# Leading large-colour term

The highest nonzero layer of a degree k word is exactly √(k!) times
the boson state with k uncoloured pairs as particles. The identity
holds for arbitrary bilocal constituent packets, including coincident
and linearly dependent packets.
-/
namespace Theory.SingletLeading
noncomputable section
set_option autoImplicit false
open BosonPermanent SingletClusters SingletMinor ColourSupport Equiv
open scoped InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {k D : ℕ}

def assign (k : ℕ) : Perm (Fin k) ≃ Onto (Fin k) k where
  toFun σ := ⟨σ.symm,σ.symm.surjective⟩
  invFun a := (Equiv.ofBijective a.val ((Fintype.bijective_iff_surjective_and_card a.val).mpr ⟨a.property,rfl⟩)).symm
  left_inv σ := by apply Equiv.symm_bijective.1; ext; rfl
  right_inv _ := Subtype.ext rfl

def two (σ : Perm (Fin k)) (c : Fin k) :
    Fin 2 ≃ {i : Slots k // tag (assign k σ).val i = c} where
  toFun j := ⟨(σ c,j),σ.symm_apply_apply c⟩
  invFun i := i.val.2
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    exact Prod.ext ((σ.symm_apply_eq.mp i.property).symm) rfl

theorem finite_packet (x : Fin k → H) : packet x = sym x := by
  have aux {m : ℕ} (p : Fin m ≃ Fin k) (e : m = k) :
      sym (x ∘ p) = sym x := by
    subst m
    exact BosonPermanent.swap x p
  exact aux (Fintype.equivFin _).symm (Fintype.card_fin _)

def particle (x : Slots k → H) (i : Fin k) := sym (fun j => x (i,j))

def leading (x : Slots k → H) := sym (particle x)

theorem no_collision (x : Slots k → H) (σ : Perm (Fin k)) :
    clusters x (assign k σ).val = ordered (particle x ∘ σ) := by
  unfold clusters
  apply congrArg ordered
  funext c
  rw [group,← reorder (two σ c),finite_packet]
  rfl

theorem top (x : Slots k → H) :
    layer x k = (Real.sqrt (k.factorial:ℝ) : ℂ) • leading x := by
  rw [layer,← Equiv.sum_comp (assign k)]
  simp only [no_collision,leading,sym,weight,smul_smul]
  rw [mul_inv_cancel₀ (by exact_mod_cast
    (show Real.sqrt (k.factorial:ℝ) ≠ 0 by have := Nat.factorial_pos k; positivity)),one_smul]

theorem top_inner (x y : Slots k → H) :
    ⟪layer x k,layer y k⟫_ℂ = (k.factorial:ℂ) * permanent (particle x) (particle y) := by
  rw [top,top,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,← sq,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,
    leading,leading,sym_inner]

end
end Theory.SingletLeading
