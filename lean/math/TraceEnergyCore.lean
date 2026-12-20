import math.TraceSpectrum
import math.TraceMoments

/-!
# Polynomial representatives on full energy levels

Every energy vector is represented by a unique homogeneous singlet.
This makes it possible to work with creation and annihilation on
finite-dimensional levels without defining either operator outside
its domain.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open EnergyMultiplicities TraceBasis MvPolynomial Submodule

abbrev Level (n p : ℕ) := ↥(level (matrixFlow n) (p : ℝ))
variable {n p : ℕ}

theorem homogeneous_level {f : singlets n} (h : f.val.IsHomogeneous p) :
    matrixVector n f ∈ level (matrixFlow n) p := by
  intro t
  rw [flow_matrix,← map_smul,← phase_pow]
  exact congrArg (matrixVector n) (Subtype.ext (dilate_homogeneous _ h))

variable [NeZero n]

theorem represents {x : MatrixSpace n} (hx : x ∈ level (matrixFlow n) p) :
    ∃ f : singlets n, f.val.IsHomogeneous p ∧ matrixVector n f = x := by
  rw [shell_span] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,rfl⟩ := h
    refine ⟨encode n (monomial a.val 1),?_,rfl⟩
    have e := homogeneous a.val
    rw [a.property] at e
    exact e
  | zero => exact ⟨0,isHomogeneous_zero _ _ _,map_zero _⟩
  | add x y _ _ a b =>
    obtain ⟨f,hf,rfl⟩ := a
    obtain ⟨g,hg,rfl⟩ := b
    exact ⟨f+g,hf.add hg,map_add _ _ _⟩
  | smul c x _ a =>
    obtain ⟨f,hf,rfl⟩ := a
    refine ⟨c • f,?_,map_smul _ _ _⟩
    change (c • f.val).IsHomogeneous p
    rw [smul_eq_C_mul]
    exact hf.C_mul _

def poly (x : Level n p) : singlets n := (represents x.property).choose

theorem grade (x : Level n p) : (poly x).val.IsHomogeneous p :=
  (represents x.property).choose_spec.1

theorem restore (x : Level n p) : matrixVector n (poly x) = x.val :=
  (represents x.property).choose_spec.2

def read (n p : ℕ) [NeZero n] : Level n p →ₗ[ℂ] singlets n where
  toFun := poly
  map_add' x y := (matrix_injective n) (by rw [restore,map_add,restore,restore]; rfl)
  map_smul' c x := (matrix_injective n) (by rw [restore,map_smul,restore]; rfl)

theorem restore_read (x : Level n p) : matrixVector n (read n p x) = x.val := restore x

theorem read_grade (x : Level n p) : (read n p x).val.IsHomogeneous p := grade x

theorem read_injective : Function.Injective (read n p) := by
  intro x y e
  exact Subtype.ext (by rw [← restore_read x,← restore_read y,e])

def multiply (n : ℕ) [NeZero n] : Module.End ℂ (singlets n) :=
  LinearMap.mulLeft ℂ ⟨matrixPower n 2,power_mem _⟩

theorem multiply_val (f : singlets n) : (multiply n f).val = matrixPower n 2 * f.val := rfl

theorem lap_mem (h : 2 ≤ n) (f : singlets n) : lap Prod.swap f.val ∈ singlets n := by
  rw [← lower_square f.property]
  exact operate_singlet (down h) f.property

def lowerPair (h : 2 ≤ n) : Module.End ℂ (singlets n) where
  toFun f := ⟨lap Prod.swap f.val,lap_mem h f⟩
  map_add' f g := Subtype.ext (map_add (lap Prod.swap) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (lap Prod.swap) c f.val)

theorem lowerPair_val (h : 2 ≤ n) (f : singlets n) :
    (lowerPair h f).val = lap Prod.swap f.val := rfl

theorem multiply_grade {f : singlets n} (hf : f.val.IsHomogeneous p) :
    (multiply n f).val.IsHomogeneous (p+2) := by
  rw [multiply_val,add_comm]
  exact (matrix_homogeneous _ _).mul hf

theorem lowerPair_grade (h : 2 ≤ n) {f : singlets n} (hf : f.val.IsHomogeneous (p+2)) :
    (lowerPair h f).val.IsHomogeneous p := by
  rw [lowerPair_val,lap_apply]
  exact IsHomogeneous.sum _ _ _ fun _ _ => hf.pderiv.pderiv

end
end Theory.MatrixOscillator.PairMode
