import FromAxioms.CoulombKernel
import FromAxioms.WeakHartreeFock

/-!
# Continuum Coulomb direct and exchange forms

Use the ordered pair integral on ℝ³ × ℝ³. The assumptions on the form
domain are L² and L⁴ representatives and a Hermitian one-body energy.
The weak equations quantify over every test orbital in that domain.
-/
namespace FromAxioms.CoulombKernel.Orbitals
open MeasureTheory OrbitalVariation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

section Integral
variable {H : Type*} [AddCommGroup H] [Module ℂ H] (P : Orbitals H)

def matrixElement (a b c d : H) : ℂ :=
  ∫ p, (weight p : ℂ) * (conj (P.product a b p) * P.product c d p) ∂volume.prod volume

theorem flip (a b c d : H) :
    P.matrixElement a b c d = P.matrixElement b a d c := by
  rw [matrixElement,matrixElement,← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [weight,product,Prod.fst_swap,Prod.snd_swap,norm_sub_rev p.1 p.2,map_mul]
  ring

theorem adjoint (a b c d : H) :
    conj (P.matrixElement a b c d) = P.matrixElement c d a b := by
  rw [matrixElement,matrixElement,← integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem add (a b c d e : H) :
    P.matrixElement a b (c+d) e = P.matrixElement a b c e + P.matrixElement a b d e := by
  rw [matrixElement,matrixElement,matrixElement,
    ← integral_add (P.four_point a b c e) (P.four_point a b d e)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [product,map_add,Pi.add_apply]
  ring

theorem scalar (a b c d : H) (z : ℂ) :
    P.matrixElement a b (z • c) d = z * P.matrixElement a b c d := by
  rw [matrixElement,matrixElement,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [product,map_smul,Pi.smul_apply,smul_eq_mul]
  ring

def coulomb (u a b : H) := P.matrixElement a u b u - P.matrixElement a u u b

end Integral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P : Orbitals H)

theorem interaction : Interaction P.coulomb := by
  constructor
  · intro u
    constructor
    · intro x y
      rw [coulomb,coulomb,map_sub,adjoint,adjoint,flip P u y]
    · intro x y z
      rw [coulomb,coulomb,coulomb,add,flip P x u u (y+z),add,flip P u x y,flip P u x z]
      ring
    · intro x y c
      rw [coulomb,coulomb,scalar,flip P x u u (c • y),scalar,flip P u x y]
      ring
  · intro u v
    rw [coulomb,coulomb,flip P v u v u,flip P v u u v]
  · intro u v
    rw [coulomb,flip P u u v u,sub_self]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem direct_exchange (A : H → H → ℂ) (u : ι → H) :
    energy A P.coulomb u = (∑ i, A (u i) (u i)) + (1/2:ℂ) *
      ∑ i, ∑ j, (P.matrixElement (u i) (u j) (u i) (u j) -
                P.matrixElement (u i) (u j) (u j) (u i)) := rfl

/-- A stationary orthonormal frame solves the coupled weak equations.
Here the Hilbert inner product on orbitals is their L² overlap. -/
theorem hartree_fock {A : H → H → ℂ} (ha : Herm A)
    (overlap : ∀ x y, ⟪x,y⟫_ℂ = ∫ r, conj (P.φ x r) * P.φ y r)
    {u : ι → H} (hu : Orthonormal ℂ u) (stat : Stationary (energy A P.coulomb) u) :
    ∃ L : Matrix ι ι ℂ, L.IsHermitian ∧ ∀ (i : ι) (v : H),
      A (u i) v + (∑ j, (P.matrixElement (u i) (u j) v (u j) -
        P.matrixElement (u i) (u j) (u j) v)) =
        ∑ j, (∫ r, conj (P.φ (u j) r) * P.φ v r) * L i j := by
  obtain ⟨L,hL,e⟩ := equations ha P.interaction hu stat
  refine ⟨L,hL,fun i v => ?_⟩
  simpa only [fockForm,coulomb,overlap] using e i v
end
end FromAxioms.CoulombKernel.Orbitals
