import FromAxioms.SlaterEnergy

/-! # Hartree–Fock equations from constrained stationarity

The admissible tests rotate the entire occupied frame by arbitrary
one-parameter unitary groups. The interaction is a symmetric real kernel.
-/
namespace FromAxioms.SlaterEnergy
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

def fock (H W P : Matrix n n ℂ) := H + potential W P

theorem gradient (H W : Matrix n n ℂ) (hw : Wᵀ = W)
    {Q : ℝ → Matrix n n ℂ} {D : Matrix n n ℂ} (hd : HasDerivAt Q D 0) :
    HasDerivAt (fun t => energy H W (Q t)) (trace (fock H W (Q 0) * D)) 0 := by
  have hp : HasDerivAt (fun t => potential W (Q t)) (potential W D) 0 :=
    ((potential W).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hd
  have tr {A : ℝ → Matrix n n ℂ} {B : Matrix n n ℂ} (h : HasDerivAt A B 0) :
      HasDerivAt (fun t => trace (A t)) (trace B) 0 :=
    (traceLinearMap n ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h
  have e := (tr (hd.const_mul H)).add ((tr (hp.mul hd)).const_mul (1/2 : ℂ))
  change HasDerivAt (fun t => energy H W (Q t))
    (trace (H * D) + (1/2 : ℂ) * trace (potential W D * Q 0 + potential W (Q 0) * D)) 0 at e
  rw [fock, add_mul, trace_add]
  rw [trace_add, symmetric W hw D] at e
  convert e using 1
  ring

def rotate (K : Matrix n n ℂ) (U : Matrix n r ℂ) (t : ℝ) := exp (t • K) * U

omit [Fintype r] [DecidableEq r] in
theorem rotation (U : Matrix n r ℂ) (K : Matrix n n ℂ) (hk : Kᴴ = -K) (t : ℝ) :
    (exp (t • K))ᴴ = exp (t • (-K)) ∧
    (rotate K U t)ᴴ * rotate K U t = Uᴴ * U := by
  have he : (exp (t • K))ᴴ = exp (t • (-K)) := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial, hk]
  refine ⟨he, ?_⟩
  rw [rotate, conjTranspose_mul, he, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ,
    smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • K)).neg_left, neg_add_cancel,
    exp_zero, Matrix.mul_one]

theorem velocity (U : Matrix n r ℂ) (K : Matrix n n ℂ) (hk : Kᴴ = -K) :
    HasDerivAt (fun t => density (rotate K U t))
      (K * density U - density U * K) 0 := by
  have e (A : Matrix n n ℂ) : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0:ℝ)
  have h : (fun t => density (rotate K U t)) =
      (fun t : ℝ => exp (t • K) * density U * exp (t • (-K))) := by
    funext t
    rw [density, rotate, conjTranspose_mul, (rotation U K hk t).1, density]
    simp only [Matrix.mul_assoc]
  rw [h]
  simpa [sub_eq_add_neg, Pi.mul_def] using ((e K).mul_const (density U)).mul (e (-K))

theorem self_adjoint (H W P : Matrix n n ℂ) (hh : Hᴴ = H) (hW : Wᴴ = W)
    (hw : Wᵀ = W) (hp : Pᴴ = P) : (fock H W P)ᴴ = fock H W P := by
  rw [fock, conjTranspose_add, hh]
  congr 1
  have hW' (i j : n) : star (W j i) = W i j := congrArg (fun M => M i j) hW
  have hw' (i j : n) : W j i = W i j := congrArg (fun M => M i j) hw
  have hp' (i j : n) : star (P j i) = P i j := congrArg (fun M => M i j) hp
  ext i j
  by_cases he : i = j
  · subst j
    simp [potential, star_sum, hW', hp', hw' _ i]
  · simp [potential, he, Ne.symm he, hW', hp']

/-- A stationary Slater state satisfies the coupled orbital equations with
Hermitian Lagrange multiplier matrix Uᴴ F U. -/
theorem equations (H W : Matrix n n ℂ) (hh : Hᴴ = H) (hW : Wᴴ = W) (hw : Wᵀ = W)
    (U : Matrix n r ℂ) (h : Uᴴ * U = 1)
    (stationary : ∀ K : Matrix n n ℂ, Kᴴ = -K →
      HasDerivAt (fun t => slater H W (rotate K U t)) 0 0) :
    ∃ L : Matrix r r ℂ, Lᴴ = L ∧ fock H W (density U) * U = U * L := by
  let P := density U
  let F := fock H W P
  have hp : Pᴴ = P := by simp [P, density]
  have hf : Fᴴ = F := self_adjoint H W P hh hW hw hp
  let K := P * F - F * P
  have hk : Kᴴ = -K := by simp [K, hp, hf]
  have s := stationary K hk
  have eq : (fun t => slater H W (rotate K U t)) =
      (fun t => energy H W (density (rotate K U t))) := by
    funext t
    exact hartree_fock H W _ ((rotation U K hk t).2.trans h)
  rw [eq] at s
  have hz := (gradient H W hw (velocity U K hk)).unique s
  have hu : rotate K U 0 = U := by simp [rotate]
  rw [hu] at hz
  change trace (F * (K * P - P * K)) = 0 at hz
  rw [mul_sub, ← mul_assoc, ← mul_assoc, trace_sub, trace_mul_cycle F K P] at hz
  have hzero : trace (Kᴴ * K) = 0 := by
    rw [hk, neg_mul, trace_neg, neg_eq_zero]
    change trace ((P * F - F * P) * K) = 0
    rwa [sub_mul, trace_sub]
  have hcomm : P * F = F * P :=
    sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp
      ((posSemidef_conjTranspose_mul_self K).trace_eq_zero_iff.mp hzero))
  refine ⟨Uᴴ * F * U, by simp [hf, Matrix.mul_assoc], ?_⟩
  change F * U = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show U * Uᴴ = P from rfl,
    hcomm, Matrix.mul_assoc, show P * U = U by
      rw [show P = U * Uᴴ from rfl, Matrix.mul_assoc, h, Matrix.mul_one]]
end
end FromAxioms.SlaterEnergy
