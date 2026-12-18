import math.BosonGraphs

/-!
# Unitary Weyl displacements and their action on exponential vectors
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem dot_star (z w : ι → ℂ) : conj (dot z w) = dot w z := by
  simp [dot,mul_comm]

theorem dot_add (x y z : ι → ℂ) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_add' (x y z : ι → ℂ) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem dot_neg (x y : ι → ℂ) : dot (-x) y = -dot x y := by simp [dot]
theorem dot_neg' (x y : ι → ℂ) : dot x (-y) = -dot x y := by simp [dot]

def factor (a z : ι → ℂ) := exp (-(dot a a)/2 - dot a z)

theorem same_gram (a z w : ι → ℂ) :
    ⟪exponential z,exponential w⟫_ℂ =
      ⟪factor a z • exponential (a+z),factor a w • exponential (a+w)⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,gram,gram,factor,factor,← exp_conj,
    map_sub,map_div₀,map_neg,map_ofNat,dot_star,dot_star,← exp_add,← exp_add]
  simp only [dot_add,dot_add']
  congr 1
  ring

def shift (a : ι → ℂ) : Fock ι →ₗᵢ[ℂ] Fock ι :=
  (CyclicIsometry.extension exponential
    (fun z => factor a z • exponential (a+z)) total (same_gram a)).choose

theorem shift_exp (a z : ι → ℂ) :
    shift a (exponential z) = factor a z • exponential (a+z) :=
  (CyclicIsometry.extension exponential
    (fun z => factor a z • exponential (a+z)) total (same_gram a)).choose_spec z

theorem inverse (a : ι → ℂ) (x : Fock ι) : shift (-a) (shift a x) = x := by
  refine CyclicIsometry.determine total (A := (shift (-a)).comp (shift a))
    (B := LinearIsometry.id) ?_ x
  intro z
  change shift (-a) (shift a (exponential z)) = exponential z
  rw [shift_exp,map_smul,shift_exp,smul_smul,neg_add_cancel_left,factor,factor,← exp_add]
  simp only [dot_neg,dot_neg',dot_add']
  ring_nf
  simp

theorem onto (a : ι → ℂ) : Function.Surjective (shift a) := by
  intro x
  exact ⟨shift (-a) x,by simpa using inverse (-a) x⟩

/-- The Weyl displacement by a. Its action on exponential vectors
determines it uniquely on the Hilbert space. -/
def W (a : ι → ℂ) : Fock ι ≃ₗᵢ[ℂ] Fock ι := LinearIsometryEquiv.ofSurjective (shift a) (onto a)

theorem W_exp (a z : ι → ℂ) :
    W a (exponential z) = factor a z • exponential (a+z) := shift_exp a z

theorem cancel (a : ι → ℂ) (x : Fock ι) : W (-a) (W a x) = x := inverse a x

theorem cancel' (a : ι → ℂ) (x : Fock ι) : W a (W (-a) x) = x := by
  simpa using cancel (-a) x

theorem move (a : ι → ℂ) (x y : Fock ι) :
    ⟪x,W a y⟫_ℂ = ⟪W (-a) x,y⟫_ℂ := by
  rw [← (W (-a)).inner_map_map x,cancel]

theorem pairing (a z : ι → ℂ) (x : Fock ι) :
    ⟪exponential z,W a x⟫_ℂ =
      conj (factor (-a) z) * ⟪exponential (-a+z),x⟫_ℂ := by
  rw [move,W_exp,inner_smul_left]

theorem weyl (a b : ι → ℂ) (x : Fock ι) :
    W a (W b x) = exp ((dot b a - dot a b)/2) • W (a+b) x := by
  apply sub_eq_zero.mp
  apply total
  intro z
  have fac : conj (factor (-a) z) * conj (factor (-b) (-a+z)) =
      exp ((dot b a - dot a b)/2) * conj (factor (-(a+b)) z) := by
    simp only [factor,← exp_conj,map_add,map_sub,map_div₀,map_neg,map_ofNat,dot_star,
      dot_neg,dot_neg',dot_add,dot_add',← exp_add]
    congr 1
    ring
  rw [inner_sub_right,pairing,pairing,inner_smul_right,pairing,← mul_assoc,fac,
    show -b+(-a+z) = -(a+b)+z by abel,mul_assoc,sub_self]

variable [DecidableEq ι] {i : ι} {x y : Fock ι}

theorem Raises.displace (h : Raises i x y) (a : ι → ℂ) :
    Raises i (W a x) (W a (y + conj (a i) • x)) := by
  apply raises_iff.mpr
  intro z
  rw [pairing,pairing,inner_add_right,inner_smul_right,raises_iff.mp h,
    Pi.add_apply,Pi.neg_apply,map_add,map_neg]
  ring

theorem Lowers.displace (h : Lowers i x y) (a : ι → ℂ) :
    Lowers i (W a x) (W a (y + a i • x)) := by
  apply lowers_iff.mpr
  intro u v h'
  have e := adjoint (h'.displace (-a)) h
  rw [map_add,map_smul,inner_add_left,inner_smul_left,conj_conj,Pi.neg_apply] at e
  rw [move,move,inner_add_right,inner_smul_right]
  linear_combination e


end
end Theory.FiniteBosons
