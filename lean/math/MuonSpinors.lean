import math.ChargedExchange

/-!
# Left chiral wavefunctions and the current contraction

Columns label external spin states. The massless density has
rank at most one. Its square root supplies a possibly redundant
spin sum even at a zero-energy endpoint. The incoming muon is
at rest.
-/
namespace Theory.MuonDecay
open Matrix WeakDoublet NeutralDecay
open scoped ComplexConjugate
noncomputable section

def rest (m : ℝ) : Four := ![m,0,0,0]

def shell (p : Four) := 0 ≤ p 0 ∧ pair p p = 0

def left (p : Four) := density (p 0) (-(p 1)) (-(p 2)) (-(p 3))

theorem hermitian (p : Four) : (left p)ᴴ = left p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [left,density,spatial]

theorem quadratic {p : Four} (h : shell p) :
    left p * left p = ((2*p 0:ℝ):ℂ) • left p := by
  have e : p 0 ^ 2 = (-p 1)^2 + (-p 2)^2 + (-p 3)^2 := by
    have a := h.2
    rw [minkowski] at a
    nlinarith
  rw [left,density,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,square,← e,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
  module

def massless (p : Four) : Mat := ((Real.sqrt (2*p 0) : ℂ)⁻¹) • left p

theorem massless_sum {p : Four} (h : shell p) :
    massless p * (massless p)ᴴ = left p := by
  rcases h.1.eq_or_lt with hz | hp
  · have e := h.2
    rw [minkowski,← hz] at e
    have x : p 1 = 0 := by nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]
    have y : p 2 = 0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 3)]
    have z : p 3 = 0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2)]
    have hl : left p = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [left,density,spatial,x,y,z,← hz]
    simp [massless,hl]
  · rw [massless,conjTranspose_smul,hermitian,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,quadratic h,smul_smul,
      ← sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),
      smul_smul,inv_mul_cancel₀ (by exact_mod_cast (by positivity : 2*p 0 ≠ 0)),one_smul]

def incoming (m : ℝ) : Mat := (Real.sqrt m:ℂ) • (1 : Mat)

theorem rest_sum {m : ℝ} (hm : 0 ≤ m) :
    incoming m * (incoming m)ᴴ = left (rest m) := by
  rw [incoming,conjTranspose_smul,conjTranspose_one,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.one_mul,smul_smul,← sq,← Complex.ofReal_pow,Real.sq_sqrt hm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [left,rest,density,spatial]

def bilinear (u : Vec) (A : Mat) (v : Vec) := star u ⬝ᵥ (A *ᵥ v)

def current (u v : Vec) : Current :=
  ![bilinear u 1 v,-bilinear u σ₁ v,-bilinear u σ₂ v,-bilinear u σ₃ v]

def wedge (u v : Vec) := u 0*v 1 - u 1*v 0

theorem fierz (e b n p : Vec) :
    innerC (current e b) (current n p) = 2 * conj (wedge e n) * wedge b p := by
  simp [innerC,current,bilinear,Matrix.mulVec,dotProduct,Fin.sum_univ_two,σ₁,σ₂,σ₃,wedge]
  ring_nf
  simp only [Complex.I_sq]
  ring

def amplitude (G : ℝ) (e b n p : Vec) :=
  ((G / Real.sqrt 2:ℝ):ℂ) *
    innerC ((2:ℂ) • current e b) ((2:ℂ) • current n p)

theorem factor (G : ℝ) (e b n p : Vec) :
    amplitude G e b n p = (8:ℂ) * ((G / Real.sqrt 2:ℝ):ℂ) * conj (wedge e n) * wedge b p := by
  have h (J K : Current) : innerC ((2:ℂ) • J) ((2:ℂ) • K) = 4 * innerC J K := by
    simp only [innerC,Pi.smul_apply,smul_eq_mul]
    ring
  rw [amplitude,h,fierz]
  ring

end
end Theory.MuonDecay
