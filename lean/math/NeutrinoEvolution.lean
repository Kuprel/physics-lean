import math.Evolution
import math.TwoQubitGroup
import math.MassReflection

/-!
# Coherent flavour evolution

At fixed momentum the mixing matrix sends mass coordinates into
flavour coordinates. Solve the constant Schrödinger equation in
operator norm. The Born rule is evaluated on each detected flavour.
-/
namespace Theory.Neutrino
open Matrix YukawaSpectrum MassRephasing
open Complex (I)
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {U : Mat n}

def phase (x : ℝ) := Complex.exp (I * ((-x : ℝ):ℂ))

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  ring_nf

def hamiltonian (U : Mat n) (f : Fin n → ℝ) :=
  U * diagonal (fun i => (f i:ℂ)) * Uᴴ

def flow (H : Mat n) (L : ℝ) := NormedSpace.exp (L • ((-I) • H))

structure Propagates (H : Mat n) (S : ℝ → Mat n) : Prop where
  initial : S 0 = 1
  equation : ∀ L, HasDerivAt S (((-I) • H) * S L) L

theorem solution (H : Mat n) : Propagates H (flow H) :=
  ⟨by simp [flow],fun L => hasDerivAt_exp_smul_const' _ L⟩

theorem unique {H : Mat n} {S : ℝ → Mat n} (h : Propagates H S) : S = flow H :=
  funext (Evolution.eq_exp_of_hasDerivAt S _ h.initial h.equation)

theorem diagonalize (hu : Uᴴ * U = 1) (f : Fin n → ℝ) (L : ℝ) :
    flow (hamiltonian U f) L =
      U * diagonal (fun i => phase (f i * L)) * Uᴴ := by
  have h : U * star U = 1 := mul_eq_one_comm.mp hu
  have e : L • ((-I) • hamiltonian U f) =
      (((L:ℂ) * (-I)) • (U * diagonal (fun i => (f i:ℂ)) * star U)) := by
    rw [← Complex.coe_smul,smul_smul]
    rfl
  rw [flow,e,TwoQubitGroup.smul_conj_diagonal,TwoQubitGroup.exp_conj_diagonal h]
  have he (i : Fin n) : (L:ℂ) * (-I) * f i = I * ((-(f i * L) : ℝ):ℂ) := by
    push_cast
    ring
  simp only [he,phase,star_eq_conjTranspose]

theorem unitary (hu : Uᴴ * U = 1) (f : Fin n → ℝ) (L : ℝ) :
    (flow (hamiltonian U f) L)ᴴ * flow (hamiltonian U f) L = 1 := by
  rw [diagonalize hu]
  exact product (product hu ((diagUnit _).mpr (fun _ => phase_norm _)))
    (by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu])

def prob (H : Mat n) (L : ℝ) (α β : Fin n) := ‖flow H L β α‖^2

theorem amplitude (hu : Uᴴ * U = 1) (f : Fin n → ℝ) (L : ℝ) (α β : Fin n) :
    flow (hamiltonian U f) L β α = ∑ i, U β i * conj (U α i) * phase (f i * L) := by
  rw [diagonalize hu,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm]

theorem normalized (hu : Uᴴ * U = 1) (f : Fin n → ℝ) (L : ℝ) (α : Fin n) :
    (∑ β, prob (hamiltonian U f) L α β) = 1 :=
  MassBlocks.column_sum (unitary hu f L) α

theorem shift (hu : Uᴴ * U = 1) (f : Fin n → ℝ) (c L : ℝ) (α β : Fin n) :
    prob (hamiltonian U (fun i => c + f i)) L α β =
    prob (hamiltonian U f) L α β := by
  have e : flow (hamiltonian U (fun i => c + f i)) L β α =
      phase (c*L) * flow (hamiltonian U f) L β α := by
    rw [amplitude hu,amplitude hu,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul,phase_add]
    ring
  rw [prob,prob,e,norm_mul,phase_norm,one_mul]

def vacuum (U : Mat n) (m : Fin n → ℝ) (E : ℝ) :=
  hamiltonian U (fun i => m i ^ 2 / (2*E))

theorem oscillation (hu : Uᴴ*U = 1) (m : Fin n → ℝ) (E L : ℝ) (α β : Fin n) :
    prob (vacuum U m E) L α β =
      ‖∑ i, U β i * conj (U α i) * Complex.exp (-I * ((m i ^ 2 * L / (2*E) : ℝ):ℂ))‖^2 ∧
    (∑ b, prob (vacuum U m E) L α b) = 1 := by
  refine ⟨?_,normalized hu _ _ _⟩
  rw [prob,vacuum,amplitude hu]
  have e (i : Fin n) : phase (m i ^ 2 / (2*E) * L) =
      Complex.exp (-I * ((m i ^ 2 * L / (2*E):ℝ):ℂ)) := by
    rw [div_mul_eq_mul_div,phase,Complex.ofReal_neg,mul_neg,neg_mul]
  simp only [e]

end
end Theory.Neutrino
