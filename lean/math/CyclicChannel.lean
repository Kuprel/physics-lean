import math.CodeRecovery
import math.PetzOptimizer
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Two fixed states determining a quantum channel

A trace-preserving quantum channel fixing a faithful state γ and the
projector onto a cyclic vector for γ is the identity. This is a statement
about the entire channel on matrices. The witness is explicit for a
diagonal γ with distinct entries.

The proof follows each Kraus operator on the successive powers of γ
applied to the vector. Faithfulness rules out a transition into a fixed
ray from its orthogonal complement.
-/

namespace Theory.CyclicChannel
open Matrix QuantumChannels QuantumCode RelativeEntropy Universal
open scoped ComplexOrder
noncomputable section

variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J]
  {W : J → Matrix K K ℂ} {γ Y : Matrix K K ℂ} {z : J → ℂ}

/-- The powers of γ on the range of P span the input. We use the
equivalent annihilator test, with at most dim K powers. -/
def Cyclic (γ P : Matrix K K ℂ) : Prop :=
  ∀ D : Matrix K K ℂ, (∀ n : Fin (Fintype.card K), D * (γ ^ (n : ℕ) * P) = 0) → D = 0

theorem diagonal_cyclic {w : K → ℂ} (hw : Function.Injective w) {P : Matrix K K ℂ}
    (hp : ∀ i, P i i ≠ 0) : Cyclic (diagonal w) P := by
  intro D h
  let e := (Fintype.equivFin K).symm
  ext i j
  let v := fun a => D i a * P a j
  have hz : v ∘ e = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hw.comp e.injective)
    intro n
    have t := congrArg (fun A : Matrix K K ℂ => A i j) (h n)
    rw [diagonal_pow,Matrix.mul_apply,Matrix.zero_apply] at t
    simp only [diagonal_mul,Pi.pow_apply] at t
    rw [← t,← Equiv.sum_comp e (fun a => D i a * (w a ^ (n : ℕ) * P a j))]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp_apply,v]; ring
  have a := congrFun hz (e.symm j)
  rw [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] at a
  exact (mul_eq_zero.mp a).resolve_right (hp j)

private theorem vanish (hg : γ.PosSemidef) (hf : Supported 1 γ)
    (Z : J → Matrix K K ℂ) (h : (∑ i, Z i * γ * (Z i)ᴴ) = 0) (i : J) :
    Z i = 0 := by
  have zero : ∑ i, (γ * ((Z i)ᴴ * Z i)).trace.re = 0 := by
    rw [← Complex.re_sum]
    have eq (i : J) : (γ * ((Z i)ᴴ * Z i)).trace = (Z i * γ * (Z i)ᴴ).trace := by
      rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp_rw [eq]
    rw [← trace_sum,h,trace_zero,Complex.zero_re]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    (Capacity.trace_mul_posSemidef_nonneg _ _ hg
      (posSemidef_conjTranspose_mul_self (Z i))).1).mp zero i (Finset.mem_univ _)
  have a := Petz.vanish_of_trace (PosSemidef.one (n := K))
    (hf _ (posSemidef_conjTranspose_mul_self (Z i)) hi)
  rwa [Matrix.mul_one] at a

private theorem fixed_ray {v : K → ℂ} (hn : star v ⬝ᵥ v = 1)
    (h : evolve W (ketbra v v) = ketbra v v) :
    ∃ z : J → ℂ, (∑ i, star (z i) * z i) = 1 ∧ ∀ i, W i * ketbra v v = z i • ketbra v v := by
  let P := ketbra v v
  let Q := (1 : Matrix K K ℂ) - P
  have pp : P * P = P := by rw [show P = ketbra v v from rfl,ketbra_mul_ketbra,hn,one_smul]
  have starp : Pᴴ = P := ketbra_conjTranspose v v
  have z0 : Q * P = 0 := by rw [show Q = 1 - P from rfl,sub_mul,Matrix.one_mul,pp,sub_self]
  have a (i : J) : Q * W i * P = 0 := by
    refine vanish PosSemidef.one (fun _ _ h => h) (fun j => Q * W j * P) ?_ i
    have cell (j : J) : Q * W j * P * 1 * (Q * W j * P)ᴴ =
        Q * (W j * P * (W j)ᴴ) * Qᴴ := by
      rw [Matrix.mul_one,conjTranspose_mul,starp,conjTranspose_mul,
        ← Matrix.mul_assoc _ P,Matrix.mul_assoc _ P P,pp]
      simp only [Matrix.mul_assoc]
    simp only [cell,← Matrix.sum_mul,← Matrix.mul_sum]
    change Q * evolve W P * Qᴴ = 0
    rw [show evolve W P = P from h,z0,Matrix.zero_mul]
  let c := fun i => star v ⬝ᵥ (W i *ᵥ v)
  have e (i : J) : W i * P = c i • P := by
    have b := a i
    rw [show Q = 1-P from rfl,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,sub_eq_zero,
      Matrix.mul_assoc P] at b
    rw [b]
    have f : W i * P = ketbra (W i *ᵥ v) v := Matrix.mul_vecMulVec _ _ _
    rw [f,show P = ketbra v v from rfl,ketbra_mul_ketbra]
  refine ⟨c,?_,e⟩
  have eq (i : J) : W i * P * (W i)ᴴ = (star (c i) * c i) • P := by
    have b := congrArg conjTranspose (e i)
    rw [conjTranspose_mul,starp,conjTranspose_smul,starp] at b
    rw [e,Matrix.smul_mul,b,smul_smul,mul_comm]
  have t : (∑ i, star (c i) * c i) • P = P := by
    rw [Finset.sum_smul]
    simp_rw [← eq]
    exact h
  have tr : P.trace = 1 := (ketbra_trace _ _).trans hn
  simpa only [trace_smul,tr,smul_eq_mul,mul_one] using congrArg trace t


private def mean (W : J → Matrix K K ℂ) (z : J → ℂ) := ∑ i, star (z i) • W i
private def err (W : J → Matrix K K ℂ) (z : J → ℂ) (i : J) := W i - z i • (1 : Matrix K K ℂ)

private theorem squares (hw : (∑ i, (W i)ᴴ * W i) = 1)
    (hz : (∑ i, star (z i) * z i) = 1) :
    (∑ i, (err W z i)ᴴ * err W z i) = 1 - (mean W z)ᴴ - mean W z + 1 := by
  have e (i : J) : (err W z i)ᴴ * err W z i =
      (W i)ᴴ * W i - (star (z i) • W i)ᴴ - star (z i) • W i +
        (star (z i) * z i) • (1 : Matrix K K ℂ) := by
    simp only [err,conjTranspose_sub,conjTranspose_smul,star_star,conjTranspose_one,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      smul_sub,smul_smul]
    rw [mul_comm (z i)]
    abel
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← conjTranspose_sum,
    ← Finset.sum_smul,hw,hz,one_smul,mean]

private theorem stationary (h : evolve W γ = γ) (hz : (∑ i, star (z i) * z i) = 1) :
    evolve (err W z) γ = γ - mean W z * γ - γ * (mean W z)ᴴ + γ := by
  have e (i : J) : err W z i * γ * (err W z i)ᴴ =
      W i * γ * (W i)ᴴ - (star (z i) • W i) * γ - γ * (star (z i) • W i)ᴴ +
        (star (z i) * z i) • γ := by
    simp only [err,conjTranspose_sub,conjTranspose_smul,star_star,conjTranspose_one,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      smul_sub,smul_smul]
    abel
  unfold evolve at *
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Matrix.sum_mul,
    ← Matrix.mul_sum,← conjTranspose_sum,← Finset.sum_smul,h,hz,one_smul,mean]

private theorem saturates (hw : (∑ i, (W i)ᴴ * W i) = 1)
    (hz : (∑ i, star (z i) * z i) = 1) (hy : mean W z * Y = Y) (i : J) :
    W i * Y = z i • Y := by
  have a := congrArg conjTranspose hy
  rw [conjTranspose_mul] at a
  have zero : Yᴴ * (∑ j, (err W z j)ᴴ * err W z j) * Y = 0 := by
    rw [squares hw hz,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,a,Matrix.mul_one,
      sub_self,Matrix.add_mul,Matrix.sub_mul,Matrix.zero_mul,Matrix.mul_assoc _ (mean W z),hy]
    abel
  have v : (err W z i * Y)ᴴ = 0 := by
    refine vanish PosSemidef.one (fun _ _ h => h) (fun j => (err W z j * Y)ᴴ) ?_ i
    simpa only [conjTranspose_conjTranspose,Matrix.mul_one,conjTranspose_mul,Matrix.sum_mul,
      Matrix.mul_sum,Matrix.mul_assoc] using zero
  have b := congrArg conjTranspose v
  rwa [conjTranspose_conjTranspose,conjTranspose_zero,err,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.one_mul,sub_eq_zero] at b

/-- A ray fixed with amplitudes z is carried by the stationary density
into another such ray, with exactly the same amplitudes. -/
private theorem advance (hw : (∑ i, (W i)ᴴ * W i) = 1) (hg : γ.PosSemidef)
    (hf : Supported 1 γ) (h : evolve W γ = γ) (hz : (∑ i, star (z i) * z i) = 1)
    (hy : ∀ i, W i * Y = z i • Y) (i : J) :
    W i * (γ * Y) = z i • (γ * Y) := by
  have a : (mean W z)ᴴ * Y = Y := by
    calc
      _ = (∑ i, (W i)ᴴ * W i) * Y := by
        simp only [mean,conjTranspose_sum,conjTranspose_smul,star_star,Matrix.sum_mul,
          Matrix.mul_assoc,hy,Matrix.smul_mul,Matrix.mul_smul]
      _ = Y := by rw [hw,Matrix.one_mul]
  have b := congrArg conjTranspose a
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at b
  have zero : Yᴴ * evolve (err W z) γ * Y = 0 := by
    rw [stationary h hz,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc _ (mean W z),
      b,sub_self,Matrix.add_mul,Matrix.sub_mul,Matrix.zero_mul,Matrix.mul_assoc _ (γ * _),
      Matrix.mul_assoc γ,a,← Matrix.mul_assoc]
    abel
  have k (j : J) : Yᴴ * err W z j = 0 := by
    refine vanish hg hf (fun j => Yᴴ * err W z j) ?_ j
    simpa only [evolve,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.sum_mul,
      Matrix.mul_sum,Matrix.mul_assoc] using zero
  have s : evolve (err W z) γ * Y = 0 := by
    have l (j : J) : (err W z j)ᴴ * Y = 0 := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
        congrArg conjTranspose (k j)
    simp only [evolve,Matrix.sum_mul,Matrix.mul_assoc,l,Matrix.mul_zero,Finset.sum_const_zero]
  rw [stationary h hz,Matrix.add_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc γ,a,
    Matrix.mul_assoc (mean W z)] at s
  rw [sub_add_cancel,sub_eq_zero] at s
  exact saturates hw hz s.symm i

/-- The two fixed states determine every Kraus operator up to a scalar.
A cyclic vector also covers off-diagonal inputs. -/
theorem scalar (hw : (∑ i, (W i)ᴴ * W i) = 1) (hg : γ.PosSemidef) (hf : Supported 1 γ)
    (h : evolve W γ = γ) {v : K → ℂ} (hn : star v ⬝ᵥ v = 1)
    (cyc : Cyclic γ (ketbra v v)) (fix : evolve W (ketbra v v) = ketbra v v) :
    ∃ z : J → ℂ, (∑ i, star (z i) * z i) = 1 ∧ ∀ i, W i = z i • (1 : Matrix K K ℂ) := by
  obtain ⟨c,hc,e⟩ := fixed_ray hn fix
  have power (n : ℕ) (i : J) :
      W i * (γ ^ n * ketbra v v) = c i • (γ ^ n * ketbra v v) := by
    induction n generalizing i with
    | zero => simpa only [pow_zero,Matrix.one_mul] using e i
    | succ n ih =>
      rw [pow_succ',Matrix.mul_assoc γ]
      exact advance hw hg hf h hc ih i
  refine ⟨c,hc,fun i => sub_eq_zero.mp (cyc _ ?_)⟩
  intro n
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,power,sub_self]

theorem identity (hw : (∑ i, (W i)ᴴ * W i) = 1) (hg : γ.PosSemidef) (hf : Supported 1 γ)
    (h : evolve W γ = γ) {v : K → ℂ} (hn : star v ⬝ᵥ v = 1)
    (cyc : Cyclic γ (ketbra v v)) (fix : evolve W (ketbra v v) = ketbra v v)
    (ρ : Matrix K K ℂ) : evolve W ρ = ρ := by
  obtain ⟨c,hc,e⟩ := scalar hw hg hf h hn cyc fix
  simp only [evolve,e,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,← Finset.sum_smul,hc,one_smul]

end
end Theory.CyclicChannel
