import math.TraceLifting
import math.RadialIsometry

/-!
# Mixed one-body operators from matrix traces

Start with ordinary power traces. Commutation with the matrix
Laplacian generates the normal ordered one-body operators ∑ Xᵃ ∂ᵇ
under radial restriction. This ordering matters for the diagonal
terms. No eigenvalue or fermionic variable enters the recursion.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial QuantumField

variable {ι : Type} [Fintype ι]

theorem lap_coordinate_power (i : ι) (a : ℕ) (p : Poly ι) :
    lap id (X i^(a+1) * p) =
      X i^(a+1) * lap id p + (2 * ((a:ℂ)+1)) • (X i^a * pderiv i p) +
        (((a:ℂ)+1)*a) • (X i^(a-1) * p) := by
  classical
  have e (j : ι) : pderiv j (pderiv j (X i^(a+1)*p)) =
      X i^(a+1)*pderiv j (pderiv j p) +
        (if j = i then (2 * ((a:ℂ)+1)) • (X i^a * pderiv i p) +
          (((a:ℂ)+1)*a) • (X i^(a-1) * p) else 0) := by
    have z : pderiv j (↑a : Poly ι) = 0 := by
      rw [← map_natCast (C : ℂ →+* Poly ι), pderiv_C]
    by_cases h : j = i
    · subst j
      simp only [ite_true, pderiv_mul, pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel,
        map_add, z, pderiv_one, MvPolynomial.smul_eq_C_mul, map_mul, map_natCast, map_one,
        map_ofNat, Nat.cast_succ]
      ring
    · simp only [ite_eq_right h, pderiv_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm h), mul_zero, zero_mul,
        zero_add, add_zero]
  simp only [lap_apply, id_eq, e, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_assoc]

def jets (i : ι) (b : ℕ) : Module.End ℂ (Poly ι) := fockLower i ^ b

omit [Fintype ι] in
theorem jets_step (i : ι) (b : ℕ) (p : Poly ι) :
    jets i (b+1) p = pderiv i (jets i b p) := by
  rw [jets, pow_succ', mul_apply_eq_comp, fockLower_apply]
  rfl

theorem jets_lap (i : ι) (b : ℕ) (p : Poly ι) :
    lap id (jets i b p) = jets i b (lap id p) := by
  induction b with
  | zero => simp [jets]
  | succ b ih => rw [jets_step, jets_step, lap_d, ih]

def normal (a b : ℕ) (p : Poly ι) := ∑ i, X i ^ a * jets i b p

theorem normal_step (a b : ℕ) (p : Poly ι) :
    lap id (normal (a+1) b p) - normal (a+1) b (lap id p) =
      (2 * ((a:ℂ)+1)) • normal a (b+1) p + (((a:ℂ)+1)*a) • normal (a-1) b p := by
  simp only [normal, map_sum, lap_coordinate_power, jets_lap, jets_step, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  abel

variable {n : ℕ} {f : Poly (Entry n)}

def matrixJet (n : ℕ) : ℕ → ℕ → Poly (Entry n) → Poly (Entry n)
  | a, 0, f => powerTrace n a * f
  | a, b+1, f => (2 * ((a:ℂ)+1))⁻¹ •
      (lap Prod.swap (matrixJet n (a+1) b f) - matrixJet n (a+1) b (lap Prod.swap f) -
        (((a:ℂ)+1)*a) • matrixJet n (a-1) b f)

theorem Invariant.smul (hf : Invariant f) (c : ℂ) : Invariant (c • f) :=
  fun i j => by rw [map_smul, hf, smul_zero]

theorem radial_smul (c : ℂ) (f : Poly (Entry n)) :
    radial (c • f) = c • radial f := by
  rw [radial, radial, map_smul, smul_mul_assoc]

theorem jet_radial (hf : Invariant f) (a b : ℕ) :
    Invariant (matrixJet n a b f) ∧ radial (matrixJet n a b f) = normal a b (radial f) := by
  induction b generalizing a f with
  | zero =>
    rw [matrixJet]
    refine ⟨(class_trace n a).invariant.mul hf, ?_⟩
    rw [radial_mul, restrict_trace, normal]
    simp [psum, jets, Finset.sum_mul]
  | succ b ih =>
    obtain ⟨hi,ei⟩ := ih hf (a+1)
    obtain ⟨hj,ej⟩ := ih hf.laplacian (a+1)
    obtain ⟨hk,ek⟩ := ih hf (a-1)
    rw [matrixJet]
    refine ⟨((hi.laplacian.sub hj).sub (hk.smul _)).smul _, ?_⟩
    rw [radial_smul, radial_sub, radial_sub, radial_lap hi, ei, ej, radial_lap hf, radial_smul,
      ek, normal_step, add_sub_cancel_right, inv_smul_smul₀]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero a)

end
end Theory.MatrixOscillator
