import math.StateEffects

/-!
# Selecting outcomes of a complete measurement

An embedding of finite index sets selects the allowed outcomes. A density
matrix never giving an omitted outcome has its entire support inside the
selected block, including its off-diagonal entries.
-/
namespace Theory.LevelFace
open Matrix KadisonWigner StateAutomorphisms StateEffects UnitaryActions
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
local notation "A" => Matrix α α ℂ
local notation "B" => Matrix β β ℂ
variable (e : α ↪ β)

def inclusion : Matrix β α ℂ := Matrix.of fun i j => if i = e j then 1 else 0

omit [Fintype α] in
theorem isometry : (inclusion e)ᴴ * inclusion e = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclusion, Matrix.one_apply, e.injective.eq_iff, eq_comm]

def padN : A →ₗ[ℝ] B where
  toFun X := inclusion e * X * (inclusion e)ᴴ
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def block : B →ₗ[ℝ] A where
  toFun X := (inclusion e)ᴴ * X * inclusion e
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

omit [Fintype β] [DecidableEq α] in
theorem pad_apply (X : A) : padN e X = inclusion e * X * (inclusion e)ᴴ := rfl
omit [Fintype α] [DecidableEq α] in
theorem block_apply (X : B) : block e X = (inclusion e)ᴴ * X * inclusion e := rfl

theorem block_pad (X : A) : block e (padN e X) = X := by
  rw [block_apply, pad_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, isometry,
    one_mul, Matrix.mul_assoc, isometry, mul_one]

theorem pad_injective : Function.Injective (padN e) :=
  Function.LeftInverse.injective (show Function.LeftInverse (block e) (padN e) from block_pad e)

theorem pad_mul (X Y : A) : padN e X * padN e Y = padN e (X * Y) := by
  simp only [pad_apply,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inclusion e)ᴴ (inclusion e), isometry, Matrix.one_mul]

omit [Fintype β] [DecidableEq α] in
theorem pad_adj (X : A) : (padN e X)ᴴ = padN e Xᴴ := by
  rw [pad_apply, pad_apply, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype β] [DecidableEq α] in
theorem pad_transpose (X : A) : (padN e X)ᵀ = padN e Xᵀ := by
  have h : (inclusion e)ᴴ = (inclusion e)ᵀ := by
    ext i j; simp [inclusion]
  rw [pad_apply, pad_apply, h, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

theorem pad_trace (X : A) : (padN e X).trace = X.trace := by
  rw [pad_apply, trace_mul_cycle, isometry, Matrix.one_mul]

theorem pad_mem {X : A} (hx : X ∈ densities α) : padN e X ∈ densities β :=
  ⟨hx.1.mul_mul_conjTranspose_same _, (pad_trace e X).trans hx.2⟩

omit [DecidableEq α] in
theorem block_pos {Y : B} (hy : Y.PosSemidef) : (block e Y).PosSemidef :=
  hy.conjTranspose_mul_mul_same _

omit [DecidableEq α] in
theorem probability (X : A) (Y : B) : odds Y (padN e X) = odds (block e Y) X := by
  change (Y * padN e X).trace.re = (block e Y * X).trace.re
  rw [block_apply, pad_apply, ← Matrix.mul_assoc Y, trace_mul_cycle]
  simp only [Matrix.mul_assoc]

def outside : B := 1 - padN e 1

theorem outside_pad (X : A) : outside e * padN e X = 0 := by
  rw [outside,sub_mul,pad_mul,one_mul,one_mul,sub_self]

theorem pad_outside (X : A) : padN e X * outside e = 0 := by
  rw [outside,mul_sub,pad_mul,mul_one,mul_one,sub_self]

omit [Fintype β] in
theorem outside_adj : (outside e)ᴴ = outside e := by
  rw [outside,conjTranspose_sub,conjTranspose_one,pad_adj,conjTranspose_one]

theorem outside_sq : outside e * outside e = outside e := by
  calc
    _ = outside e * (1 - padN e 1) := rfl
    _ = _ := by rw [mul_sub, outside_pad, mul_one, sub_zero]

theorem outside_pos : (outside e).PosSemidef := by
  simpa only [outside_adj, outside_sq] using posSemidef_conjTranspose_mul_self (outside e)

def levelsFace : Set B := {Y | Y ∈ densities β ∧ (Y * outside e).trace = 0}

theorem levelsFace_eq : levelsFace e = ⇑(padN e) '' densities α := by
  ext Y
  constructor
  · rintro ⟨hy,ht⟩
    have h := Capacity.mul_eq_zero_of_trace_mul_eq_zero _ _ hy.1 (outside_pos e) ht
    rw [outside,sub_mul,one_mul,sub_eq_zero] at h
    have h' := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul,hy.1.isHermitian.eq,pad_adj,conjTranspose_one] at h'
    have he : padN e (block e Y) = Y := by
      calc
        _ = padN e 1 * Y * padN e 1 := by simp only [pad_apply,block_apply,Matrix.mul_one,Matrix.mul_assoc]
        _ = _ := by rw [← h, ← h']
    refine ⟨block e Y,⟨block_pos e hy.1,?_⟩,he⟩
    rw [← pad_trace e,he,hy.2]
  · rintro ⟨X,hx,rfl⟩
    exact ⟨pad_mem e hx,by rw [pad_outside,trace_zero]⟩

theorem pad_effect {X : A} (hx : Effect X) : Effect (padN e X) := by
  refine ⟨hx.1.mul_mul_conjTranspose_same _,?_⟩
  have h : 1 - padN e X = outside e + padN e (1 - X) := by rw [outside,map_sub]; abel
  rw [h]
  exact (outside_pos e).add (hx.2.mul_mul_conjTranspose_same _)

theorem block_effect {Y : B} (hy : Effect Y) : Effect (block e Y) := by
  have h := block_pos e hy.2
  have hi : block e 1 = 1 := by rw [block_apply,Matrix.mul_one,isometry]
  rw [map_sub,hi] at h
  exact ⟨block_pos e hy.1,h⟩

def extend (U : A) : B := padN e U + outside e

theorem extend_unitary {U : A} (hu : Uᴴ * U = 1) : (extend e U)ᴴ * extend e U = 1 := by
  rw [extend,conjTranspose_add,pad_adj,outside_adj,add_mul,mul_add,mul_add,
    pad_mul,hu,pad_outside,outside_pad,outside_sq,add_zero,zero_add,outside]
  abel

theorem extend_conj (U X : A) : conjN (extend e U) (padN e X) = padN e (conjN U X) := by
  rw [conjN_apply,extend,add_mul,outside_pad,add_zero,pad_mul,conjTranspose_add,
    pad_adj,outside_adj,mul_add,pad_outside,add_zero,pad_mul,conjN_apply]

omit [DecidableEq α] in
theorem block_conj (W : B) (X : A) :
    block e (conjN W (padN e X)) = conjN (block e W) X := by
  simp only [conjN_apply,block_apply,pad_apply,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end
end Theory.LevelFace
