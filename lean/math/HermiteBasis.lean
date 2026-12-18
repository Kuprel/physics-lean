import math.DiscreteEvolution
import math.HermiteMoments

/-!
# The complete Hermite eigenbasis and its Hamiltonian
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

open SchrodingerMath Stone

variable {a : ℝ} (ha : 0 < a)

def unitTest (n : ℕ) : S := (↑‖vector ha n‖:ℂ)⁻¹ • hermite ha n

theorem unit_j (n : ℕ) : j (unitTest ha n) = (↑‖vector ha n‖:ℂ)⁻¹ • vector ha n :=
  map_smul j _ _

theorem unit_total : CyclicIsometry.Total (fun n => j (unitTest ha n)) := by
  intro f hf
  apply total ha
  intro n
  have e := hf n
  dsimp only at e
  rw [unit_j,inner_smul_left] at e
  exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero _).mpr
    (inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nonzero ha n)))))

theorem ortho : Orthonormal ℂ (fun n => j (unitTest ha n)) := by
  constructor
  · intro n
    dsimp only
    rw [unit_j,norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nonzero ha _))]
  intro i j h
  dsimp only
  rw [unit_j,unit_j,inner_smul_left,inner_smul_right,orthogonal ha h,mul_zero,mul_zero]

def basis : HilbertBasis ℕ ℂ H :=
  .mk (ortho ha) (by
    apply ge_of_eq
    apply CyclicIsometry.full (unit_total ha) (Submodule.isClosed_topologicalClosure _)
    intro i
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩))

theorem basis_apply (n : ℕ) : basis ha n = j (unitTest ha n) := by
  rw [basis,HilbertBasis.coe_mk]

theorem vector_eq (n : ℕ) : vector ha n = (↑‖vector ha n‖:ℂ) • basis ha n := by
  rw [basis_apply,unit_j,smul_inv_smul₀ (ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (nonzero ha _)))]

def diagonal (r : ℕ → ℝ) := DiscreteEvolution.flow (basis ha) r

theorem diagonal_graph (r : ℕ → ℝ) (f g : H) :
    (f,g) ∈ (generator (diagonal ha r)).graph ↔
    ∀ n, ⟪vector ha n,g⟫_ℂ = (r n:ℂ) * ⟪vector ha n,f⟫_ℂ := by
  rw [diagonal,DiscreteEvolution.graph]
  apply forall_congr'
  intro n
  rw [vector_eq ha n,inner_smul_left,inner_smul_left,mul_left_comm (r n:ℂ),
    mul_right_inj' ((map_ne_zero _).mpr (ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (nonzero ha _))))]

theorem phases (r : ℕ → ℝ) (t : ℝ) (f : H) (n : ℕ) :
    ⟪vector ha n,(diagonal ha r).U t f⟫_ℂ =
    Multiplier.phase (r n) t * ⟪vector ha n,f⟫_ℂ := by
  rw [vector_eq ha n,inner_smul_left,inner_smul_left,
    diagonal,DiscreteEvolution.evolution,mul_left_comm]


theorem action (r : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    (diagonal ha r).U t (vector ha n) =
    Multiplier.phase (r n) t • vector ha n := by
  apply sub_eq_zero.mp
  apply total ha
  intro i
  rw [inner_sub_right,phases,inner_smul_right]
  by_cases h : i = n
  · rw [h,sub_self]
  rw [orthogonal ha h,mul_zero,mul_zero,sub_self]

theorem diff_pair (s m w : ℝ) (f g : S) :
    ⟪j (differential s m w f),j g⟫_ℂ = ⟪j f,j (differential s m w g)⟫_ℂ := by
  simp only [differential,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,deriv_pair,neg_neg,coord_pair,map_div₀,map_mul,map_neg,map_pow,
    map_ofNat,conj_ofReal]

variable {s m w : ℝ} (hs : 0 < s) (hm : 0 < m) (hw : 0 < w)

theorem width_pos (hs : 0 < s) (hm : 0 < m) (hw : 0 < w) : 0 < m*w/s :=
  div_pos (mul_pos hm hw) hs

/-- Self-adjoint generator in energy units. -/
def hamiltonian (hs : 0 < s) (hm : 0 < m) (hw : 0 < w) :=
  generator (diagonal (width_pos hs hm hw) (energy s w))

theorem on_tests (f : S) :
    (j f,j (differential s m w f)) ∈ (hamiltonian hs hm hw).graph := by
  apply (diagonal_graph _ _ _ _).mpr
  intro n
  unfold vector
  rw [← diff_pair,eigenfunction hs hm hw,map_smul,inner_smul_left,conj_ofReal]

theorem eigenbasis (n : ℕ) :
    let b := basis (width_pos hs hm hw)
    (b n, (energy s w n : ℂ) • b n) ∈ (hamiltonian hs hm hw).graph := by
  intro b
  apply (DiscreteEvolution.graph _ _ _ _).mpr
  intro i
  change ⟪b i,(energy s w n:ℂ) • b n⟫_ℂ = _ * ⟪b i,b n⟫_ℂ
  rw [inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
  split
  · subst i; rfl
  · rw [mul_zero,mul_zero]

def evolution (ha : 0 < a) (w : ℝ) := diagonal ha (energy 1 w)

theorem evolution_graph (f g : H) :
    (f,g) ∈ (generator (evolution (width_pos hs hm hw) w)).graph ↔
    (f,(s:ℂ) • g) ∈ (hamiltonian hs hm hw).graph := by
  rw [hamiltonian,evolution,diagonal_graph,diagonal_graph]
  apply forall_congr'
  intro i
  rw [inner_smul_right,show energy s w i = s * energy 1 w i by unfold energy; ring,
    ofReal_mul,mul_assoc,mul_right_inj' (ofReal_ne_zero.mpr hs.ne')]



end
end Theory.Oscillator
