import math.D3Counts
import math.D3ProductGram

/-!
# Indistinguishable giants and normalized symmetric wave functions

Lists with the same occupations form one permutation orbit. Divide
the common amplitude by the square root of the orbit size in the
ordered product space. This preserves the integrated inner product.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Equiv Pattern
open scoped InnerProductSpace ComplexConjugate Classical

abbrev Profile (N m : ℕ) := Pattern (Slot N) m

variable {N m : ℕ}

def orbit (p : Profile N m) := {a : ListOf N m // profile a = p}

instance (p : Profile N m) : Fintype (orbit p) := inferInstanceAs (Fintype {a // profile a = p})

def multiplicity (p : Profile N m) : ℕ := Fintype.card (orbit p)
def divisor (p : Profile N m) : ℂ := Real.sqrt (multiplicity p)

theorem positive (p : Profile N m) : 0 < multiplicity p :=
  Fintype.card_pos_iff.mpr (nonempty_subtype.mpr (onto p))

theorem divisor_ne (p : Profile N m) : divisor p ≠ 0 := by
  have h := positive p
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem divisor_sq (p : Profile N m) :
    conj (divisor p) * divisor p = (multiplicity p:ℂ) := by
  rw [divisor,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

def spread (b : Profile N m → ℂ) (a : ListOf N m) := b (profile a) / divisor (profile a)

def symmetrize (b : Profile N m → ℂ) := synthesis (spread b)

theorem norm_sum (b c : Profile N m → ℂ) :
    productGram N (symmetrize b) (symmetrize c) = ∑ p, conj (b p) * c p := by
  rw [symmetrize,symmetrize,product_isometry,
    ← Equiv.sum_comp (sigmaFiberEquiv (profile (α := Slot N) (m := m))),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  have d (a : {a : ListOf N m // profile a = p}) :
      conj (spread b a.val) * spread c a.val =
        (conj (b p) * c p) / multiplicity p := by
    rw [spread,spread,a.property,map_div₀,div_mul_div_comm,divisor_sq]
  change ∑ a : {a : ListOf N m // profile a = p}, conj (spread b a.val) * spread c a.val = _
  simp_rw [d,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (multiplicity p:ℂ) * _ = _
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (positive p).ne')

def Symmetric (f : Config m → ℂ) := ∀ (σ : Perm (Fin m)) x, f (x ∘ σ) = f x

theorem permuted (p : Coeff N m) (σ : Perm (Fin m)) (x : Config m) :
    synthesis p (x ∘ σ) = synthesis (fun a => p (a ∘ σ)) x := by
  rw [synthesis,synthesis,← Equiv.sum_comp
    (Equiv.arrowCongr σ.symm (Equiv.refl (Slot N)))]
  apply Finset.sum_congr rfl
  intro a _
  change p (a ∘ σ) * tensor (a ∘ σ) (x ∘ σ) = _
  rw [tensor,tensor,← Equiv.prod_comp σ (fun i => monomial (a i) (x i))]
  rfl

theorem symmetric_iff (p : Coeff N m) :
    Symmetric (synthesis p) ↔ ∀ (σ : Perm (Fin m)) a, p (a ∘ σ) = p a := by
  constructor
  · intro h σ
    have e : synthesis (fun a => p (a ∘ σ)) = synthesis p := by
      funext x
      rw [← permuted,h σ x]
    exact congrFun (faithful e)
  intro h σ x
  rw [permuted]
  simp only [h]

theorem symmetric (b : Profile N m → ℂ) : Symmetric (symmetrize b) := by
  rw [symmetrize,symmetric_iff]
  intro σ a
  rw [spread,spread,permute]

theorem unique_coeffs : Function.Injective (symmetrize (N := N) (m := m)) := by
  intro b c e
  have d := faithful e
  funext p
  obtain ⟨a,rfl⟩ := onto p
  exact (div_left_inj' (divisor_ne _)).mp (congrFun d a)

theorem symmetric_basis (N : ℕ) (f : Config m → ℂ) :
    Regular N f ∧ Symmetric f ↔ ∃! b : Profile N m → ℂ, symmetrize b = f := by
  constructor
  · rintro ⟨h,u⟩
    obtain ⟨p,rfl⟩ := h.expand
    have t := (symmetric_iff p).mp u
    let b : Profile N m → ℂ := fun c => p (onto c).choose * divisor c
    have e : symmetrize b = synthesis p := by
      apply congrArg synthesis
      funext a
      obtain ⟨σ,hσ⟩ := same.mp (onto (profile a)).choose_spec
      rw [spread]
      dsimp only [b]
      rw [mul_div_cancel_right₀ _ (divisor_ne _),hσ,t]
    exact ⟨b,e,fun c d => unique_coeffs (d.trans e.symm)⟩
  rintro ⟨b,rfl,_⟩
  exact ⟨regular_synthesis _,symmetric b⟩

end
end Theory.Giant
