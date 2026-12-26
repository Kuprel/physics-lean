import math.D3MatrixScan
import math.D3SelectionRule

/-!
# Signed paths computed on the matrix and on the bulk at finite height

A list is in emission order. Only its endpoints are fixed. Every
intermediate state belongs to the full Hilbert space. The norms
are those of the endpoint states and of one light state per slot.
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
open Real

variable {N k : ℕ} [NeZero N] {y : ℝ}

def matrixMode (N j : ℕ) [NeZero N] (y : ℝ) :=
  (instrument (matrixOccupation N) j y).adjoint

theorem matrix_pair (j : ℕ) (hy : 0 < y) (p q : singlets N) :
    (π:ℂ) * ⟪matrixVector N p,matrixMode N j y (matrixVector N q)⟫_ℂ =
      conj (∫ z, window j y z * matrixSymbol q p z) := by
  have a := instrument_pair (continuous_matrix N)
    (fun z => (matrix_valid N z).contraction) j hy (matrixVector N q) (matrixVector N p)
  simp only [matrix_read] at a
  rw [matrixMode,ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,← a,
    map_mul,Complex.conj_ofReal]

theorem bulk_pair (j : ℕ) (hy : 0 < y) (p q : ParticleSpace N) :
    (π:ℂ) * ⟪p,mode N j false y q⟫_ℂ =
      conj (reading (sample N (Droplet.particleBulk N) q p) j y) := by
  rw [particle_reading j hy,map_mul,Complex.conj_ofReal,inner_conj_symm,
    ← show (mode N j true y).adjoint = mode N j false y from switch N j true y,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem operator (j : ℕ) (hy : 0 < y) (v : MatrixSpace N) :
    unitary N (matrixMode N j y v) = mode N j false y (unitary N v) := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨u,rfl⟩ := (unitary N).surjective x
  rw [(unitary N).inner_map_map,matrixMode,ContinuousLinearMap.adjoint_inner_right,
    ← show (mode N j true y).adjoint = mode N j false y from switch N j true y,
    ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,← inner_conj_symm (mode N j true y (unitary N u))]
  congr 1
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  change _ = (π:ℂ) * ⟪unitary N v,instrument (particleOccupation N) j y (unitary N u)⟫_ℂ
  rw [instrument_pair (continuous_matrix N) (fun z => (matrix_valid N z).contraction) j hy,
    instrument_pair (continuous_particle N) (fun z => (particle_valid N z).contraction) j hy]
  simp only [← occupation_match,(unitary N).inner_map_map]

def fromMatrix (N : ℕ) [NeZero N] (w : List ℕ) (y : ℝ) (v : MatrixSpace N) :=
  w.foldl (fun x j => matrixMode N j y x) v

def fromBulk (N : ℕ) (w : List ℕ) (y : ℝ) (v : ParticleSpace N) :=
  w.foldl (fun x j => mode N j false y x) v

theorem intertwine (w : List ℕ) (hy : 0 < y) (v : MatrixSpace N) :
    unitary N (fromMatrix N w y v) = fromBulk N w y (unitary N v) := by
  induction w generalizing v with
  | nil => rfl
  | cons j w ih =>
    exact (ih (matrixMode N j y v)).trans (congrArg (fromBulk N w y) (operator j hy v))

def matrix (h : k ≤ N) (w : List ℕ) (y : ℝ) :=
  ⟪boundary N (k-w.sum) (by omega),fromMatrix N w y (boundary N k h)⟫_ℂ /
    ((‖boundary N (k-w.sum) (by omega)‖ * ‖boundary N k h‖ *
      (w.map fun j => ‖light N j‖).prod : ℝ) : ℂ)

def scale (h : k ≤ N) (w : List ℕ) : ℝ :=
  ‖giant N (k-w.sum) (by omega)‖ * ‖giant N k h‖ * (w.map fun j => ‖quantum N j‖).prod

def bulk (h : k ≤ N) (w : List ℕ) (y : ℝ) :=
  ⟪giant N (k-w.sum) (by omega),fromBulk N w y (giant N k h)⟫_ℂ / (scale h w:ℂ)

theorem compare (h : k ≤ N) (w : List ℕ) (hy : 0 < y) :
    matrix h w y = bulk h w y := by
  rw [matrix,bulk,scale,← (unitary N).inner_map_map,intertwine w hy]
  simp only [← giant_boundary,← quantum_light,LinearIsometryEquiv.norm_map]

theorem single (h : k ≤ N) (j : ℕ) (hy : 0 < y) :
    bulk h [j] y = scan N k j y := by
  rw [scan,dite_eq_left ⟨NeZero.pos N,h⟩]
  dsimp only
  rw [measured_eq h j hy,bulk,scale]
  simp only [List.sum_cons,List.sum_nil,add_zero,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,fromBulk,List.foldl_cons,List.foldl_nil]
  rw [← show (mode N j true y).adjoint = mode N j false y from switch N j true y,
    ContinuousLinearMap.adjoint_inner_right]

theorem endpoint (h : k ≤ N) (d : k ≠ 1) : 0 < ‖giant N k h‖ := by
  have r : 0 < ‖giant N k h‖^2 := by
    rw [← giant_boundary,LinearIsometryEquiv.norm_map,boundary_norm]
    exact mul_pos (survival_positive h d) (by exact_mod_cast Nat.descFactorial_pos.mpr h)
  exact lt_of_le_of_ne (norm_nonneg _) (by intro t; rw [← t] at r; norm_num at r)

theorem light_positive (u : 2 ≤ k) (d : k ≤ N) : 0 < ‖quantum N k‖ := by
  have f : 0 < ‖quantum N k‖^2 := by
    rw [← quantum_light,LinearIsometryEquiv.norm_map,light_norm]
    exact light_pos u d
  exact lt_of_le_of_ne (norm_nonneg _) (by intro t; rw [← t] at f; norm_num at f)

theorem absent (h : k ≤ N) (w : List ℕ) (e : k-w.sum = 1) (y : ℝ) :
    scale h w = 0 ∧ bulk h w y = 0 := by
  have a : ‖giant N (k-w.sum) (by omega)‖^2 = 0 := by
    rw [← giant_boundary,LinearIsometryEquiv.norm_map,boundary_norm,e,
      one_removed (NeZero.pos _),zero_mul]
  have b : scale h w = 0 := by
    rw [scale,sq_eq_zero_iff.mp a,zero_mul,zero_mul]
  exact ⟨b,by rw [bulk,b,Complex.ofReal_zero,div_zero]⟩

end
end Theory.Giant.Sea.Height
