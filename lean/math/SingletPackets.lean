import math.BosonPermanent
import math.SingletFourPoint

/-!
# The quadratic singlet as a state in coloured bosonic Fock space

A single preparation sums the two-boson packets with equal colour.
For a pair of preparations the two summation colours are independent
before bosonic symmetrization. Their Gram matrices follow from the
permanent formula. No Wick identities are imposed on the Hilbert space.
-/
namespace Theory.SingletPackets
noncomputable section
set_option autoImplicit false
open BosonPermanent UnsolvedTargets.SingletProbe
open scoped InnerProductSpace ComplexConjugate

variable {D : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Coloured (D : ℕ) (H : Type) [NormedAddCommGroup H] := PiLp 2 (fun _ : Fin D => H)

def colour (a : Fin D) (x : H) : Coloured D H :=
  WithLp.toLp 2 (fun i => if a = i then x else 0)

theorem colour_inner (a b : Fin D) (x y : H) :
    ⟪colour a x,colour b y⟫_ℂ = if a = b then ⟪x,y⟫_ℂ else 0 := by
  rw [PiLp.inner_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · by_cases h : a = b
    · subst b
      simp [colour]
    simp [colour,Ne.symm h,h]
  intro c _ ne
  simp [colour,Ne.symm ne]

def kernel (x y : Fin 2 → H) : Propagator := fun i j => ⟪x i,y j⟫_ℂ

variable [CompleteSpace H]

theorem two (x y : Fin 2 → H) :
    ⟪sym x,sym y⟫_ℂ = ⟪x 0,y 0⟫_ℂ*⟪x 1,y 1⟫_ℂ + ⟪x 0,y 1⟫_ℂ*⟪x 1,y 0⟫_ℂ := by
  rw [sym_inner,permanent,← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := 1)).symm,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fintype.sum_unique,Fin.prod_univ_two]
  rfl

theorem four (x y : Fin 2 → H) :
    ⟪sym (x ∘ slot),sym (y ∘ slot)⟫_ℂ = 4*(free (kernel x y)+4*cross (kernel x y)) := by
  rw [sym_inner,permanent]
  simp only [Fin.prod_univ_four,Function.comp_apply]
  let f := fun i j k l => kernel x y 0 i * kernel x y 0 j * kernel x y 1 k * kernel x y 1 l
  change (∑ σ : Equiv.Perm (Fin 4), f (slot (σ 0)) (slot (σ 1))
    (slot (σ 2)) (slot (σ 3))) = _
  rw [SingletFour.patterns,free,cross]
  unfold f
  ring

def single (D : ℕ) (x : H) : Fock (Coloured D H) :=
  weight (2*D) • ∑ a : Fin D, sym (fun _ : Fin 2 => colour a x)

theorem single_inner (hD : 0 < D) (x y : H) :
    ⟪single D x,single D y⟫_ℂ = ⟪x,y⟫_ℂ ^ 2 := by
  have nz : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [single,single,inner_smul_left,inner_smul_right,← mul_assoc,weight_sq,sum_inner]
  simp [inner_sum,repeated,colour_inner,ite_pow,Nat.factorial]
  field_simp

def block (a b : Fin D) (x : Fin 2 → H) : Fock (Coloured D H) :=
  sym (fun i : Fin 4 => colour (![a,b] (slot i)) (x (slot i)))

def pair (D : ℕ) (x : Fin 2 → H) : Fock (Coloured D H) :=
  (2*(D:ℂ))⁻¹ • ∑ a : Fin D, ∑ b : Fin D, block a b x

theorem block_inner (a b c e : Fin D) (x y : Fin 2 → H) :
    ⟪block a b x,block c e y⟫_ℂ =
    ∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4,
      if ![a,b] (slot i) = ![c,e] (slot (σ i)) then kernel x y (slot i) (slot (σ i)) else 0 := by
  simp only [block,sym_inner,permanent,colour_inner,kernel]

theorem exchange_sums {I J : Type} [Fintype I] [Fintype J] (f : I → I → I → I → J → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ σ, f a b c e σ) =
    ∑ σ, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e σ := by
  have t (a b c : I) : ∑ e, ∑ σ, f a b c e σ = ∑ σ, ∑ e, f a b c e σ :=
    Finset.sum_comm
  have s (a b : I) : ∑ c, ∑ σ, ∑ e, f a b c e σ = ∑ σ, ∑ c, ∑ e, f a b c e σ :=
    Finset.sum_comm
  have r (a : I) : ∑ b, ∑ σ, ∑ c, ∑ e, f a b c e σ = ∑ σ, ∑ b, ∑ c, ∑ e, f a b c e σ :=
    Finset.sum_comm
  simp_rw [t,s,r]
  exact Finset.sum_comm

theorem pair_inner (D : ℕ) (x y : Fin 2 → H) :
    ⟪pair D x,pair D y⟫_ℂ = wick D (kernel x y) := by
  rw [pair,pair,inner_smul_left,inner_smul_right,← mul_assoc,wick,div_eq_mul_inv,mul_comm _ (_^2)⁻¹]
  simp only [sum_inner]
  simp only [inner_sum,block_inner]
  congr 1
  · rw [map_inv₀,map_mul,map_ofNat,Complex.conj_natCast,← sq,inv_pow]
  exact exchange_sums (fun a b c e : Fin D => fun σ : Equiv.Perm (Fin 4) =>
    ∏ i : Fin 4, if ![a,b] (slot i) = ![c,e] (slot (σ i)) then
      kernel x y (slot i) (slot (σ i)) else 0)

theorem connected (hD : 0 < D) (x y : Fin 2 → H) :
    ⟪pair D x,pair D y⟫_ℂ - free (kernel x y) = 4/(D:ℂ)*cross (kernel x y) := by
  rw [pair_inner,SingletFour.coefficient hD]

theorem single_pair (D : ℕ) (x : H) (y : Fin 2 → H) :
    ⟪single D x,pair D y⟫_ℂ = 0 := by
  simp only [single,pair,block,inner_smul_left,inner_smul_right,sum_inner,inner_sum,
    orthogonal _ _ (show 2 ≠ (4:ℕ) by decide),Finset.sum_const_zero,mul_zero]

end
end Theory.SingletPackets
