import math.BoundaryRelativeEntropy

/-!
# Exact reconstruction of a bulk subsystem

Let an arbitrary isometry encode X × Y into A × B. Ask for representatives
of every Y observable on B, including the adjoint action on the code. Feed
X one half of a maximally entangled pair, keeping its reference with A.
The full subsystem question becomes ordinary erasure correction. The
representative on B is the same for all X, even in superpositions.
-/
namespace Theory.HolographicCode
noncomputable section
open Matrix Composite QuantumCode ComplementRecovery Shannon
open scoped ComplexOrder Kronecker

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {V : Matrix (A × B) (X × Y) ℂ}

def slice (V : Matrix (A × B) (X × Y) ℂ) (x : X) := V.submatrix id (Prod.mk x)

def exchange (V : Matrix (A × B) (X × Y) ℂ) : Matrix (B × A) (Y × X) ℂ :=
  V.submatrix (Equiv.prodComm B A) (Equiv.prodComm Y X)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
    [DecidableEq A] [DecidableEq B] in
theorem exchange_twice (V : Matrix (A × B) (X × Y) ℂ) : exchange (exchange V) = V := rfl

omit [DecidableEq A] [DecidableEq B] [Fintype X] [Fintype Y] in
theorem exchange_iso (hv : Vᴴ * V = 1) : (exchange V)ᴴ * exchange V = 1 := by
  rw [exchange,conjTranspose_submatrix,submatrix_mul_equiv,hv,submatrix_one_equiv]

omit [DecidableEq A] [DecidableEq B] [Fintype X] [Fintype Y] in
theorem slice_iso (hv : Vᴴ * V = 1) (x : X) : (slice V x)ᴴ * slice V x = 1 := by
  rw [slice,conjTranspose_submatrix,← submatrix_mul _ _ _ id _ Function.bijective_id,hv,
    submatrix_one _ (by intro i j h; exact (Prod.mk.inj h).2)]

def liftRight (V : Matrix (A × B) (X × Y) ℂ) (P : Matrix B B ℂ) (L : Matrix Y Y ℂ) : Prop :=
  ((1 : Matrix A A ℂ) ⊗ₖ P) * V = V * ((1 : Matrix X X ℂ) ⊗ₖ L)

def Represents (V : Matrix (A × B) (X × Y) ℂ) : Prop :=
  ∀ L : Matrix Y Y ℂ, ∃ P : Matrix B B ℂ, liftRight V P L ∧ liftRight V Pᴴ Lᴴ

omit [DecidableEq B] [DecidableEq Y] in
theorem lift_iff {P : Matrix B B ℂ} {L : Matrix Y Y ℂ} :
    liftRight V P L ↔ ∀ x a, P * block (slice V x) a = block (slice V x) a * L := by
  have e (x : X) (a : A) (b : B) (y : Y) :
      (((1 : Matrix A A ℂ) ⊗ₖ P) * V) (a,b) (x,y) =
      (P * block (slice V x) a) b y := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,one_apply,slice,block,ite_mul]
  have f (x : X) (a : A) (b : B) (y : Y) :
      (V * ((1 : Matrix X X ℂ) ⊗ₖ L)) (a,b) (x,y) =
      (block (slice V x) a * L) b y := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,one_apply,slice,block,ite_mul]
  constructor
  · intro h x a
    ext b y
    rw [← e,← f,h]
  · intro h
    unfold liftRight
    ext ⟨a,b⟩ ⟨x,y⟩
    rw [e,f,h]

omit [DecidableEq B] [DecidableEq Y] in
theorem Represents.at_slice (h : Represents V) (x : X) : Reconstructs (slice V x) := by
  intro L
  obtain ⟨P,hP,hP'⟩ := h L
  exact ⟨P,fun a => ⟨lift_iff.mp hP x a,lift_iff.mp hP' x a⟩⟩

def wire (V : Matrix (A × B) (X × Y) ℂ) : Matrix ((X × A) × B) Y ℂ :=
  of fun i y => amp X * V (i.1.2,i.2) (i.1.1,y)

variable [Nonempty X]

omit [DecidableEq X] in
theorem amp_ne_zero : amp X ≠ 0 :=
  left_ne_zero_of_mul (by rw [amp_sq]; exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

omit [DecidableEq A] [DecidableEq B] [Fintype Y] in
theorem wire_iso (hv : Vᴴ * V = 1) : (wire V)ᴴ * wire V = 1 := by
  ext i j
  have t (x : X) :
      ∑ a, ∑ b, star (V (a,b) (x,i)) * V (a,b) (x,j) = (1 : Matrix Y Y ℂ) i j := by
    have h := congrArg (fun T => T (x,i) (x,j)) hv
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply] using h
  have h (x : X) (a : A) (b : B) :
      star (wire V ((x,a),b) i) * wire V ((x,a),b) j =
      (Fintype.card X : ℂ)⁻¹ * (star (V (a,b) (x,i)) * V (a,b) (x,j)) := by
    rw [← amp_sq,wire,of_apply,of_apply,star_mul]
    ring
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,conjTranspose_apply,h,← Finset.mul_sum,t]
  simp [Fintype.card_ne_zero]

omit [DecidableEq B] [DecidableEq Y] in
theorem wire_iff : Reconstructs (wire V) ↔ Represents V := by
  have eq (P : Matrix B B ℂ) (L : Matrix Y Y ℂ) (x : X) (a : A) :
      P * block (wire V) (x,a) = block (wire V) (x,a) * L ↔
      P * block (slice V x) a = block (slice V x) a * L := by
    have e : block (wire V) (x,a) = amp X • block (slice V x) a := rfl
    rw [e,Matrix.mul_smul,Matrix.smul_mul]
    exact smul_right_injective _ (amp_ne_zero (X := X)) |>.eq_iff
  constructor
  · intro h L
    obtain ⟨P,hP⟩ := h L
    exact ⟨P,lift_iff.mpr (fun x a => (eq _ _ x a).mp (hP (x,a)).1),
      lift_iff.mpr (fun x a => (eq _ _ x a).mp (hP (x,a)).2)⟩
  intro h L
  obtain ⟨P,hP,hP'⟩ := h L
  exact ⟨P,fun ⟨x,a⟩ => ⟨(eq _ _ x a).mpr (lift_iff.mp hP x a),
    (eq _ _ x a).mpr (lift_iff.mp hP' x a)⟩⟩

variable [Nonempty Y]

/-- One equality of three entropies certifies an entire matrix algebra. -/
theorem subsystem_criterion (hv : Vᴴ * V = 1) :
    Represents V ↔ vonNeumann 1 (kept (wire V) (flat Y)) =
      Real.log (Fintype.card Y) + vonNeumann 1 (lost (wire V) (flat Y)) :=
  wire_iff.symm.trans (reconstruction_iff (wire_iso hv))

theorem subsystem_tests (hv : Vᴴ * V = 1) :
    Represents V ↔ Calibrated (wire V) :=
  wire_iff.symm.trans (calibration_iff (wire_iso hv)).symm

end
end Theory.HolographicCode
