import math.WordTensor

/-!
# Bosonic packets and the permanent

Start with arbitrary vectors in a complex Hilbert space, with no
orthogonality assumptions. Sum their ordered tensors over permutations
and divide by the square root of the factorial. Their inner products
are the permanents of the mixed Gram matrices, in every degree.
-/
namespace Theory.BosonPermanent
noncomputable section
set_option autoImplicit false
open WordTensor DiagonalEnergy ExchangeSpace
open scoped InnerProductSpace ComplexConjugate

variable {M : Type} {n m : ℕ}

theorem product_ofFn (v w : Fin n → Space M) :
    ⟪tensor (List.ofFn v),tensor (List.ofFn w)⟫_ℂ = ∏ i, ⟪v i,w i⟫_ℂ := by
  classical
  induction n with
  | zero => simp [tensor,ket]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,tensor,tensor,product,ih,Fin.prod_univ_succ]

theorem different_lengths {l r : List (Space M)} (h : l.length ≠ r.length) :
    ⟪tensor l,tensor r⟫_ℂ = 0 := by
  classical
  induction l generalizing r with
  | nil =>
    rw [tensor,ket,lp.inner_single_left,length_support r [] (by simpa using h)]
    simp
  | cons a l ih =>
    cases r with
    | nil =>
      rw [← inner_conj_symm,tensor,ket,lp.inner_single_left,length_support _ [] (by simp)]
      simp
    | cons b r =>
      rw [tensor,tensor,product,ih (by simpa using h),mul_zero]

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def modes : Set H := (exists_hilbertBasis ℂ H).choose

def basis : HilbertBasis (modes H) ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose

abbrev Fock := Full (modes H)

variable {H}

def ordered (v : Fin n → H) : Fock H :=
  tensor (List.ofFn (fun i => (basis H).repr (v i)))

theorem ordered_inner (v w : Fin n → H) :
    ⟪ordered v,ordered w⟫_ℂ = ∏ i, ⟪v i,w i⟫_ℂ := by
  simp only [ordered,product_ofFn,LinearIsometryEquiv.inner_map_map]

def weight (d : ℕ) : ℂ := (↑(Real.sqrt d) : ℂ)⁻¹

theorem weight_sq (d : ℕ) : conj (weight d) * weight d = (d:ℂ)⁻¹ := by
  rw [weight,map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
    ← sq, Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

def sym (v : Fin n → H) : Fock H :=
  weight n.factorial • ∑ σ : Equiv.Perm (Fin n), ordered (v ∘ σ)

omit [CompleteSpace H] in
def permanent (v w : Fin n → H) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, ⟪v i,w (σ i)⟫_ℂ

theorem row (v w : Fin n → H) (σ : Equiv.Perm (Fin n)) :
    ⟪ordered (v ∘ σ),∑ τ : Equiv.Perm (Fin n), ordered (w ∘ τ)⟫_ℂ = permanent v w := by
  rw [inner_sum,← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [ordered_inner]
  exact Equiv.prod_comp σ (fun i => ⟪v i,w (τ i)⟫_ℂ)

theorem sym_inner (v w : Fin n → H) :
    ⟪sym v,sym w⟫_ℂ = permanent v w := by
  have p : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [sym,sym,inner_smul_left,inner_smul_right,← mul_assoc,weight_sq,sum_inner]
  simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,inv_mul_cancel_left₀ p]

theorem orthogonal (v : Fin n → H) (w : Fin m → H) (h : n ≠ m) :
    ⟪sym v,sym w⟫_ℂ = 0 := by
  rw [sym,sym,inner_smul_left,inner_smul_right,sum_inner]
  have e (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
      ⟪ordered (v ∘ σ),ordered (w ∘ τ)⟫_ℂ = 0 :=
    different_lengths (by simp [h])
  simp only [inner_sum,e,Finset.sum_const_zero,mul_zero]

theorem swap (v : Fin n → H) (σ : Equiv.Perm (Fin n)) : sym (v ∘ σ) = sym v := by
  unfold sym
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) => ordered (v ∘ τ))

theorem repeated (n : ℕ) (v w : H) :
    ⟪sym (fun _ : Fin n => v),sym (fun _ : Fin n => w)⟫_ℂ =
    (n.factorial:ℂ)*⟪v,w⟫_ℂ^n := by
  rw [sym_inner]
  simp [permanent,Fintype.card_perm]

end
end Theory.BosonPermanent
