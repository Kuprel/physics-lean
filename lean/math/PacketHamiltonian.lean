import math.PotentialForm
import math.PacketCommutators

/-!
# The Schrödinger Hamiltonian as an L² operator

Both summands act on every Schwartz packet. The full Hamiltonian
takes values in L², so the weak commutator below never requires an
extra domain assumption on Hψ.
-/
namespace Theory.PacketHamiltonian
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff
open PacketOperators PacketDomain PacketCommutators PotentialForm
variable {V : Space → ℝ} {B L : ℝ}


theorem in_L2 (h : Regular V B L) (ψ : Packet) : MemLp (interaction V ψ) 2 volume := by
  have hv := h.smooth.continuous
  rw [memLp_two_iff_integrable_sq_norm (by unfold interaction; fun_prop)]
  have hi := (((mass ψ).const_mul (‖V 0‖^2)).add ((moments ψ 2).const_mul (B^2))).const_mul 2
  refine hi.mono' (by unfold interaction; fun_prop) ?_
  filter_upwards with x
  have he : ‖V x‖^2 ≤ 2 * (‖V 0‖^2 + B^2 * ‖x‖^2) := by
    nlinarith [sq_nonneg (‖V 0‖ - B * ‖x‖), h.growth x, norm_nonneg (V x)]
  simp only [interaction, norm_mul, Complex.norm_real, mul_pow, Real.norm_of_nonneg (sq_nonneg _),
    Pi.add_apply, density]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖ψ x‖)]

def hamiltonian (h : Regular V B L) (m : ℝ) (ψ : Packet) : H :=
  state (kinetic m ψ) + (in_L2 h ψ).toLp (interaction V ψ)

theorem represented (h : Regular V B L) (m : ℝ) (ψ : Packet) :
    ⇑(hamiltonian h m ψ) =ᵐ[volume] fun x => kinetic m ψ x + interaction V ψ x := by
  unfold hamiltonian
  filter_upwards [Lp.coeFn_add (state (kinetic m ψ)) ((in_L2 h ψ).toLp _),
    (kinetic m ψ).coeFn_toLp two_ne_zero volume, (in_L2 h ψ).coeFn_toLp] with x ha hb hc
  exact ha.trans (congrArg₂ (· + ·) hb hc)

/-- The common invariant domain is dense and consists of actual
L² representatives of the operators in the evolution equation. -/
theorem invariant_domain (h : Regular V B L) (m : ℝ) :
    Dense {u : H | ∃ ψ, Core ψ ∧ state ψ = u} ∧
    ∀ ψ, Core ψ → (∀ j, Core (X j ψ) ∧ Core (P j ψ)) ∧
      ∃ f, Core f ∧ state f = hamiltonian h m ψ := by
  refine ⟨PacketDomain.dense, ?_⟩
  intro ψ hψ
  obtain ⟨hop, f, hf, he⟩ := PacketDomain.invariant h m hψ
  exact ⟨hop, f, hf, Lp.ext ((f.coeFn_toLp two_ne_zero volume).trans
    ((Filter.EventuallyEq.of_eq (funext he)).trans (represented h m ψ).symm))⟩

theorem matrix_element (h : Regular V B L) (m : ℝ) (f g : Packet) :
    inner ℂ (state f) (hamiltonian h m g) = bracket f (kinetic m g) + form V f g := by
  rw [hamiltonian, inner_add_right]
  congr 1
  rw [L2.inner_def, form]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp two_ne_zero volume, (in_L2 h g).coeFn_toLp] with x hf hg
  change inner ℂ ((f.toLp 2 volume) x) _ = _
  rw [hf, hg, RCLike.inner_apply']

theorem symmetric (h : Regular V B L) (m : ℝ) (f g : Packet) :
    inner ℂ (hamiltonian h m f) (state g) = inner ℂ (state f) (hamiltonian h m g) := by
  rw [← inner_conj_symm, matrix_element, map_add, PotentialForm.symmetric,
    matrix_element, ← kinetic_symm]
  simp only [bracket, inner_conj_symm]

def rate (h : Regular V B L) (m : ℝ) (A : Packet → Packet) (ψ : Packet) :=
  Complex.I * (inner ℂ (hamiltonian h m ψ) (state (A ψ)) -
    inner ℂ (state (A ψ)) (hamiltonian h m ψ))

theorem rate_position (h : Regular V B L) (m : ℝ) (j : Fin 3) (ψ : Packet) :
    rate h m (X j) ψ = bracket ψ (P j ψ) / (m : ℂ) := by
  rw [rate, symmetric, matrix_element, matrix_element, shift_X, X_symm, KX]
  simp only [bracket, map_sub, map_smul, inner_sub_right, inner_smul_right]
  linear_combination -(inner ℂ (state ψ) (state (P j ψ)) / (m : ℂ)) * Complex.I_sq

theorem rate_momentum (h : Regular V B L) (m : ℝ) (j : Fin 3) (ψ : Packet) :
    rate h m (P j) ψ = ↑((mean (density ψ) (force V)) j) := by
  rw [rate, symmetric, matrix_element, matrix_element, P_symm, KP, add_sub_add_left_eq_sub,
    force_identity h, ← mul_assoc, mul_neg, ← sq, Complex.I_sq, neg_neg, one_mul]

end
end Theory.PacketHamiltonian
