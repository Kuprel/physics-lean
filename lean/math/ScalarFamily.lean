import math.ScalarPacking
import math.SingletFamilies

/-!
# All local quadratic preparations with an independent scalar channel

The first summand consists of ordinary bosons in the supplied scalar
modes. The second holds clusters with coincident colours. Only the
equality of the one-scalar kernel to the squared constituent kernel
is required. The second summand disappears strongly at large colour.
-/
namespace Theory.ScalarFamily
noncomputable section
set_option autoImplicit false
open BosonPermanent PacketFamily HamiltonianDictionary ScalarPacking Filter Topology
open SingletPackets (Coloured)
open scoped InnerProductSpace

abbrev Word (I : Type) := Σ k : ℕ, Fin k → I

variable {I : Type}

def vac : Word I := ⟨0,Fin.elim0⟩

def expand (w : Word I) : SingletFamilies.Prep I := ⟨w.1,fun a => w.2 a.1⟩

def shift (α : Act I) : Act (Word I) where
  change t w := ⟨w.1,α.change t ∘ w.2⟩
  zero := by rintro ⟨n,p⟩; simp only [Function.comp_def,α.zero]
  add := by rintro t s ⟨n,p⟩; simp only [Function.comp_def,α.add]

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {x : I → H} {u : I → K} {α : Act I} {D : ℕ}

def field (D : ℕ) (x : I → H) (w : Word I) : Fock (Coloured D H) :=
  SingletFamilies.boundary D x (expand w)

def scalar (D : ℕ) (u : I → K) (x : I → H) (w : Word I) := bulk D u x w.2

def free (u : I → K) (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (w : Word I) : WithLp 2 (Fock K × Fock (Fock L)) :=
  WithLp.toLp 2 (sym (u ∘ w.2),0)

theorem normalization (D : ℕ) : weight (2*D) = weight 2 * weight D := by
  simp only [weight,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul,mul_inv]

theorem matching (d : 0 < D) (a : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2)
    (p q : Word I) : ⟪scalar D u x p,scalar D u x q⟫_ℂ = ⟪field D x p,field D x q⟫_ℂ := by
  rw [scalar,scalar,bulk_inner d a,field,field,← SingletFamilies.matching]
  simp only [SingletFamilies.collective,normalization,mul_pow,SingletLeading.scaled,smul_smul]
  rfl

theorem converges (u : I → K) (x : I → H) (p : Word I) :
    Tendsto (fun D => scalar D u x p) atTop (𝓝 (free u H p)) := by
  have m := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (ColourPolynomial.limit p.1).sqrt).smul (tendsto_const_nhds (x := sym (u ∘ p.2)))
  have b := (SingletLeading.vanishing (twice x p.2)).const_smul (weight 2 ^ p.1)
  simp only [Real.sqrt_one,Complex.ofReal_one,one_smul,smul_zero] at m b
  exact (WithLp.prod_continuous_toLp 2 (Fock K) (Fock (Fock H))).continuousAt.tendsto.comp
    (m.prodMk_nhds b)

theorem limit_inner (a : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2)
    (p q : Word I) : Tendsto (fun D => ⟪field D x p,field D x q⟫_ℂ)
      atTop (𝓝 ⟪sym (u ∘ p.2),sym (u ∘ q.2)⟫_ℂ) := by
  have m := (converges u x p).inner (𝕜 := ℂ) (converges u x q)
  simp only [free,WithLp.prod_inner_apply,inner_zero_right,add_zero] at m
  refine m.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D d using matching d a p q

theorem stationary_field (D : ℕ) (s : Stationary α x) :
    Stationary (shift α) (field D x) := by
  have h := SingletFamilies.stationary_boundary D s
  exact ⟨fun t i j => h.invariant t (expand i) (expand j),fun i j => h.regular (expand i) (expand j)⟩

variable (d : 0 < D) (a : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2) (s : Stationary α x)
include d a s

theorem stationary_scalar : Stationary (shift α) (scalar D u x) := by
  have h := stationary_field D s
  constructor
  · intro t i j
    rw [matching d a,matching d a,h.invariant]
  intro i j
  simp_rw [matching d a]
  exact h.regular i j

theorem vacuum :
    amplitude (stationary_scalar d a s) vac (silent (Word I)) = 1 ∧
    amplitude (stationary_field D s) vac (silent (Word I)) = 1 := by
  have e : ⟪field D x vac,field D x vac⟫_ℂ = 1 := SingletFamilies.vacuum D x
  constructor <;> apply normalized
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),matching d a,e]
    simp
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),e]
  simp

theorem unitary :
    ∃ T : space (scalar D u x) ≃ₗᵢ[ℂ] space (field D x),
      (∀ p, T (state (scalar D u x) p) = state (field D x) p) ∧
      Conjugates (Stone.generator (flow (stationary_scalar d a s)))
        (Stone.generator (flow (stationary_field D s))) T ∧
      ∀ p, ∀ J : Pulse (Word I), amplitude (stationary_scalar d a s) p J =
        amplitude (stationary_field D s) p J := by
  obtain ⟨T,ht⟩ := PacketFamily.unitary (matching d a)
  exact ⟨T,ht,generators _ _ ht,sources _ _ ht⟩

theorem dictionary :
    UnsolvedTargets.duality (state (scalar D u x) vac) (state (field D x) vac)
      (action (flow (stationary_scalar d a s))) (action (flow (stationary_field D s)))
      (fun i => transition (scalar D u x) i) (fun i => transition (field D x) i)
      (amplitude (stationary_scalar d a s) vac) (amplitude (stationary_field D s) vac) :=
  PacketFamily.duality _ _ (matching d a) vac

end
end Theory.ScalarFamily
