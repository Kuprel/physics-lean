import math.DropletCanonical

/-!
# A simultaneous polynomial realization of the circular modes

Pick any finite collection of positive frequencies. Use the factorial
Fock inner product, with each copy of the canonical pair scaled by its
own positive real constant. The sign-kernel quantization rule fixes
these constants uniquely.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Complex CompletedFock QuantumField
open scoped InnerProductSpace

variable {M : Type*}

def coordX (i : M) (c : ℝ) := ((c:ℂ)/2) • fockQ i
def coordY (i : M) (c : ℝ) := (c:ℂ) • fockP i

theorem lower_coord (i : M) (c : ℝ) :
    lower (coordX i c) (coordY i c) = (c:ℂ) • fockLower i := by
  rw [lower,coordX,coordY,fockQ,fockP,smul_smul,smul_smul]
  rw [show I * (c:ℂ) * -(I / 2) = c/2 by linear_combination (-(c:ℂ)/2)*I_sq]
  module

theorem raise_coord (i : M) (c : ℝ) :
    raise (coordX i c) (coordY i c) = (c:ℂ) • fockRaise i := by
  rw [raise,coordX,coordY,fockQ,fockP,smul_smul,smul_smul]
  rw [show I * (c:ℂ) * -(I / 2) = c/2 by linear_combination (-(c:ℂ)/2)*I_sq]
  module

theorem coord_commute [DecidableEq M] (i j : M) (c d : ℝ) :
    coordX i c * coordY j d - coordY j d * coordX i c =
      if i = j then (I * c * d / 2) • (1 : Module.End ℂ (Fock M)) else 0 := by
  unfold coordX coordY
  rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc]
  calc
    _ = ((c:ℂ)/2 * d) • (fockQ i * fockP j - fockP j * fockQ i) := by module
    _ = _ := by
      rw [fock_canonical]
      split
      · rw [smul_smul]
        congr 1
        ring
      simp

variable [Fintype M] {N q : ℕ}

theorem normalized_vacuum : ‖embed (1 : Fock M)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rw [show (1 : Fock M) = MvPolynomial.monomial 0 1 by rfl]
  rw [against_monomial]
  simp [weight]

theorem realization (hn : 0 < N) (hq : 0 < q) (i : M) :
    Canonical N q embed 1 (coordX i (Real.sqrt q / N)) (coordY i (Real.sqrt q / N)) := by
  classical
  refine ⟨normalized_vacuum,?_,?_,?_⟩
  · rw [lower_coord,LinearMap.smul_apply,fockLower_one,smul_zero]
  · intro u v
    rw [raise_coord,lower_coord,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
      map_smul,inner_smul_left,inner_smul_right,ladder_adjoint,conj_ofReal]
  rw [coord_commute,ite_eq_left rfl,bracket hn hq,planck]
  congr 1
  have sq : (Real.sqrt q:ℂ)^2 = q := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  rw [sq]

theorem unique_coord (hn : 0 < N) (hq : 0 < q) (i : M) {c : ℝ} (h : 0 ≤ c) :
    Canonical N q embed 1 (coordX i c) (coordY i c) ↔ c = Real.sqrt q / N := by
  refine ⟨fun t => ?_,fun e => e.symm ▸ realization hn hq i⟩
  have v := t.vacuum_scale hn hq
  rw [raise_coord,LinearMap.smul_apply,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg h] at v
  have d : ‖embed (fockRaise i 1)‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),ladder_adjoint,fockRaise_apply,mul_one,fockLower_apply]
    simp [inner_self_eq_norm_sq_to_K,normalized_vacuum]
  rwa [d,mul_one] at v

end
end Theory.Droplet.Edge
