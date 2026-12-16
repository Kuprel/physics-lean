import FromAxioms.SiteProfiles

/-!
# The position and momentum covariances of the oscillator ground state
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField CompletedFock Matrix
open scoped MatrixOrder

variable {M : Type*} [Fintype M] [DecidableEq M]
variable (O : Matrix M M ℝ) (ω : M → ℝ)
variable {ℏ : ℝ}

def pairValue (A B : Module.End ℂ (Fock M)) :=
  ⟪embed (1 : Fock M),embed (A (B 1))⟫_ℂ

omit [DecidableEq M] in
theorem pair_field (a b : M → ℂ) : pairValue (phi a) (phi b) = cov a b := by
  have h := lattice_wick (id : (M → ℂ) → M → ℂ) [a,b]
  rw [wick_two] at h
  exact h

theorem position_cov (hh : 0 ≤ ℏ) (hw : ∀ k, 0 < ω k) (x y : M) :
    pairValue (Q O ω ℏ x) (Q O ω ℏ y) =
      ((ℏ / 2 * spectral O (fun k => (ω k)⁻¹) x y : ℝ) : ℂ) := by
  rw [q_field,q_field,pair_field,cov,spectral_entry,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [qProfile,map_mul,map_inv₀,Complex.conj_ofReal]
  norm_cast
  have hk := hw k
  have hp := Real.sqrt_pos.mpr (by positivity : 0 < 2 * ω k)
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hh,Real.sq_sqrt (by positivity : 0 ≤ ω k * 2)]
  ring

theorem momentum_cov (hh : 0 ≤ ℏ) (hw : ∀ k, 0 < ω k) (x y : M) :
    pairValue (P O ω ℏ x) (P O ω ℏ y) = ((ℏ / 2 * spectral O ω x y : ℝ) : ℂ) := by
  rw [p_field,p_field,pair_field,cov,spectral_entry,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pProfile,map_mul,Complex.conj_ofReal,Complex.conj_I]
  have he : ∀ a b : ℂ, a * -Complex.I * (b * Complex.I) = a*b := by
    intro a b
    linear_combination -a*b*Complex.I_sq
  rw [he]
  norm_cast
  have hk := hw k
  calc
    _ = (Real.sqrt ℏ)^2 * (Real.sqrt (ω k/2))^2 * (O x k * O y k) := by ring
    _ = _ := by rw [Real.sq_sqrt hh,Real.sq_sqrt (by positivity)]; ring


open MeasureTheory ProbabilityTheory
open scoped NNReal
variable (ℏ : ℝ)

def combination (r s : M → ℝ) :=
  ∑ x, (r x • Q O ω ℏ x + s x • P O ω ℏ x)

def observableTerm (A : Module.End ℂ (Fock M)) (t : ℝ) (n : ℕ) :=
  ((t * Complex.I)^n / (n.factorial : ℂ)) • embed ((A^n) 1)

omit [DecidableEq M] in
theorem site_gaussian (r s : M → ℝ) :
    let A := combination O ω ℏ r s
    ∃ v : ℝ≥0, ((v : ℝ) : ℂ) = pairValue A A ∧
      (∀ t, Summable (observableTerm A t)) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
        ((∀ t, charFun μ t = ⟪embed (1 : Fock M),∑' n, observableTerm A t n⟫_ℂ) ↔
          μ = gaussianReal 0 v) := by
  dsimp only [combination]
  rw [observable_eq]
  exact ⟨var _,(var_eq _).trans (pair_field _ _).symm,
    fun t => exp_summable _ (t * Complex.I),fun μ _ => gaussian_law _ μ⟩

omit [DecidableEq M] in
theorem site_wick {T : Type*} (r s : T → M → ℝ) (l : List T) :
    let A := fun x => combination O ω ℏ (r x) (s x)
    ⟪embed (1 : Fock M),embed ((l.map A).prod 1)⟫_ℂ =
      wick (fun x y => pairValue (A x) (A y)) l := by
  dsimp only [combination]
  simp_rw [observable_eq,pair_field]
  exact lattice_wick (fun x => linearProfile O ω ℏ (r x) (s x)) l

/-- Any positive real stiffness, with no nondegeneracy of the frequencies. -/
theorem ground_covariances (K : Matrix M M ℝ) (hK : K.PosDef) (hh : 0 < ℏ) :
    ∃ (U : Matrix M M ℝ) (ν : M → ℝ), (∀ i, 0 < ν i) ∧
      hamiltonian K (Q U ν ℏ) (P U ν ℏ) = (ℏ : ℂ) • modeEnergy ν fockLower fockRaise ∧
      ∀ x y, pairValue (Q U ν ℏ x) (Q U ν ℏ y) =
          ((ℏ / 2 * (CFC.sqrt K)⁻¹ x y : ℝ) : ℂ) ∧
        pairValue (P U ν ℏ x) (P U ν ℏ y) = ((ℏ / 2 * CFC.sqrt K x y : ℝ) : ℂ) := by
  obtain ⟨U,ν,hu,hv,hw,hk⟩ := normal_modes_exist K hK
  refine ⟨U,ν,hw,physical_hamiltonian U ν ℏ hh.le K hu hv hw hk,fun x y => ?_⟩
  rw [inverse_root_formula U ν K hu hv hw hk,root_formula U ν K hu hw hk]
  exact ⟨position_cov U ν hh.le hw x y,momentum_cov U ν hh.le hw x y⟩


end
end FromAxioms.FreeField
