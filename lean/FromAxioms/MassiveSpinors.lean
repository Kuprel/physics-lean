import FromAxioms.MassiveModes

/-!
# Massive particle and antiparticle spinors

Use the two Weyl blocks of a Dirac spinor. A lift B of the rest momentum
acts by B and (B⁻¹)†. The negative-frequency solutions have the opposite
relative sign between the two blocks. The spin sums here use the Hermitian
adjoint, before multiplication by the constant Dirac adjoint matrix.
-/

namespace FromAxioms.MassiveSpinors
noncomputable section
open Matrix SpinFrame Wigner SpinOrbit
open scoped ComplexConjugate

abbrev Index := Fin 2 ⊕ Fin 2
abbrev Columns := Matrix Index (Fin 2) ℂ
abbrev Op := Matrix Index Index ℂ

def dual (B : Mat) := B.adjugateᴴ
def rep (B : Mat) : Op := fromBlocks B 0 0 (dual B)
def slash (p : Four) : Op := fromBlocks 0 (pack p) (pack p).adjugate 0
def pol (m : ℝ) (B : Mat) (anti : Bool) : Columns :=
  (Real.sqrt m : ℂ) • fromRows B (if anti then -dual B else dual B)

theorem dual_mul (A B : Mat) : dual (A * B) = dual A * dual B := by
  rw [dual,adjugate_mul_distrib,conjTranspose_mul]; rfl

theorem left (A : Spinor) : mat A * (dual (mat A))ᴴ = 1 := by
  simp [dual,mul_adjugate,det_mat]

theorem right (A : Spinor) : dual (mat A) * (mat A)ᴴ = 1 := by
  simpa using congrArg Matrix.conjTranspose (left A)

theorem rep_mul (A B : Mat) : rep (A*B) = rep A * rep B := by
  simp [rep,dual_mul,fromBlocks_multiply]

theorem transform (m : ℝ) (A B : Mat) (b : Bool) :
    rep A * pol m B b = pol m (A * B) b := by
  cases b <;> simp [pol,rep,dual_mul,Matrix.mul_smul,fromBlocks_mul_fromRows]

variable {m : ℝ} {p : Shell m} {B : Spinor} {hm : 0 < m}

theorem boosted (h : B • rest hm = p) :
    pack p.momentum = (m : ℂ) • (mat B * (mat B)ᴴ) ∧
    (pack p.momentum).adjugate = (m : ℂ) • (dual (mat B) * (dual (mat B))ᴴ) := by
  rw [← h, SpinOrbit.transform, SpinLittle.pack_rest, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  refine ⟨rfl, ?_⟩
  rw [adjugate_smul, adjugate_mul_distrib, ← adjugate_conjTranspose]
  simp [dual]

private theorem adj_neg (v : Four) : (pack (-v)).adjugate = -(pack v).adjugate := by
  rw [map_neg, ← neg_one_smul ℂ (pack v), adjugate_smul]
  simp

theorem dirac (h : B • rest hm = p) (b : Bool) :
    slash (if b then -p.momentum else p.momentum) * pol m (mat B) b =
      (m:ℂ) • pol m (mat B) b := by
  have h₁ : (mat B)ᴴ * dual (mat B) = 1 := mul_eq_one_comm.mp (right B)
  have h₂ : (dual (mat B))ᴴ * mat B = 1 := mul_eq_one_comm.mp (left B)
  have h₃ (a b : Mat) (c : ℂ) : c • fromRows a b = fromRows (c • a) (c • b) := by
    ext i j; cases i <;> rfl
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,slash,pol] <;>
    simp only [↓ adj_neg, map_neg, (boosted h).1, ↓ (boosted h).2, Matrix.mul_smul,
      fromBlocks_mul_fromRows, Matrix.zero_mul, smul_zero, add_zero, neg_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_assoc, h₁, h₂,
      mul_one, h₃, smul_neg, smul_comm (Real.sqrt m : ℂ) (m:ℂ)]

def sum (m : ℝ) (p : Four) : Op :=
  fromBlocks (pack p) ((m:ℂ) • (1:Mat)) ((m:ℂ) • (1:Mat)) (pack p).adjugate

private theorem rows_adjoint (A D : Mat) : (fromRows A D)ᴴ = fromCols Aᴴ Dᴴ := by
  ext i j
  cases j <;> rfl

theorem spin_sum (h : B • rest hm = p) (b : Bool) :
    pol m (mat B) b * (pol m (mat B) b)ᴴ =
      if b then -sum m (-p.momentum) else sum m p.momentum := by
  have t : (Real.sqrt m : ℂ) * (Real.sqrt m : ℂ) = m := by
    rw [← sq]; exact_mod_cast Real.sq_sqrt hm.le
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,pol,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,t,
    rows_adjoint,fromRows_mul_fromCols,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,
    left,right,neg_neg,fromBlocks_smul,smul_neg,sum,↓ adj_neg,map_neg,fromBlocks_neg,(boosted h).1,↓ (boosted h).2]


/-- A different rest-frame choice rotates both columns by the same unitary. -/
theorem rotation (U : Spinor) (hu : mat U ∈ SpinLittle.SU) :
    dual (mat U) = mat U := by
  have e := mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hu).1
  rw [Matrix.star_eq_conjTranspose] at e
  calc
    _ = dual (mat U) * ((mat U)ᴴ * mat U) := by rw [mul_eq_one_comm.mp e, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, right, one_mul]

def mode (p : Shell m) (B : Spinor) (b : Bool) (x : Four) : Columns :=
  (if b then conj (SpinWave.phase x p) else SpinWave.phase x p) • pol m (mat B) b

theorem covariance (h : B • rest hm = p) (A C : Spinor)
    (hc : C • rest hm = A • p) :
    ∃ U : SpinLittle.SU, ∀ (b : Bool) (x : Four),
      rep (mat A) * mode p B b x =
        mode (A • p) C b (matrix A *ᵥ x) * U.1 := by
  let R := C⁻¹ * (A * B)
  have hu : mat R ∈ SpinLittle.SU := by
    rw [← SpinLittle.mem_massive hm, SpinLittle.Massive, MulAction.mem_stabilizer_iff]
    unfold R
    rw [mul_smul, mul_smul, h, ← hc, inv_smul_smul]
  have hr : mat A * mat B = mat C * mat R := by
    rw [← mat_mul, ← mat_mul, show C * R = A * B from mul_inv_cancel_left C _]
  refine ⟨⟨mat R,hu⟩, fun b x => ?_⟩
  rw [mode,mode,MassiveModes.scalar_covariant,Matrix.mul_smul,Matrix.smul_mul,transform,hr]
  dsimp only
  cases b <;> simp [pol, dual_mul, rotation R hu, Matrix.smul_mul, fromRows_mul]

/-- The equal-component upper/lower contraction is independent of the
orientation of the momentum. It changes sign for antiparticles. -/
theorem mixed (h : B • rest hm = p) (i : Fin 2) (b : Bool) :
    ∑ s, pol m (mat B) b (.inl i) s * conj (pol m (mat B) b (.inr i) s) =
      if b then -(m:ℂ) else m := by
  change (pol m (mat B) b * (pol m (mat B) b)ᴴ) (.inl i) (.inr i) = _
  rw [spin_sum h]
  cases b <;> simp [sum]

end
end FromAxioms.MassiveSpinors
