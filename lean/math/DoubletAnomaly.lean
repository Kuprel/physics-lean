import math.DoubletReal
import math.Charges

/-!
# The global SU(2) sign

Use the central automorphism on a fixed gauge background. It acts
by minus one on the twisted fermion and trivially on the connection.
An invertible skew block has even size. Thus the nonzero modes drop
out at every cutoff, leaving the determinant on the actual kernel.
For general gauge loops the real Pfaffian line has isometric holonomy.
-/
namespace Theory.Doublet
open Matrix Filter Set
open scoped Topology
noncomputable section

def central : Two := -1

theorem central_mem : central ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
  norm_num [central,Matrix.det_neg]

theorem fixed (a : Two) : central * a * star central = a := by simp [central]
theorem changes_sign (v : V) : v * central = -v := by simp [central]

def onKernel : kernel →ₗ[ℂ] kernel := (-1:ℂ) • LinearMap.id

theorem kernel_action (u : kernel) (g : ↥orbit) :
    (onKernel u).val g = u.val g * central := by
  simp [onKernel,changes_sign]

theorem kernel_sign : LinearMap.det onKernel = -1 := by
  rw [onKernel, LinearMap.det_smul, LinearMap.det_id, dimension]
  simp

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem paired (K : Matrix N N ℂ) (h : Kᵀ = -K) (hn : K.det ≠ 0) :
    (-(1 : Matrix N N ℂ)).det = 1 := by
  have he := congrArg Matrix.det h
  rw [det_transpose,det_neg] at he
  have e : (-1:ℂ)^Fintype.card N = 1 :=
    mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm)
  rw [det_neg,det_one,e,one_mul]

def berezin (N : Type*) [Fintype N] [DecidableEq N] :=
  (LinearMap.det onKernel * (-(1 : Matrix N N ℂ)).det)⁻¹

theorem sign (K : Matrix N N ℂ) (h : Kᵀ = -K) (hn : K.det ≠ 0) :
    berezin N = -1 := by
  rw [berezin,kernel_sign,paired K h hn]
  norm_num

/-- Arbitrary finite nondegenerate complements may be retained. -/
structure Cutoff where
  size : ℕ → ℕ
  matrix : ∀ n, Matrix (Fin (size n)) (Fin (size n)) ℂ
  skew : ∀ n, (matrix n)ᵀ = -matrix n
  nonsingular : ∀ n, (matrix n).det ≠ 0

theorem sign_limit (C : Cutoff) (d : ℕ) :
    Tendsto (fun n => berezin (Fin (C.size n)) ^ d) atTop (𝓝 ((-1:ℂ)^d)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [sign (C.matrix n) (C.skew n) (C.nonsingular n)]

/-- A counterterm depending only on the background has the same
nonzero value at the two ends of a fixed-background test. -/
theorem odd_obstruction (C : Cutoff) {d : ℕ} (hd : Odd d) {z : ℂ} (hz : z ≠ 0) :
    ¬Tendsto (fun n => z * berezin (Fin (C.size n)) ^ d) atTop (𝓝 z) := by
  intro h
  have e := tendsto_nhds_unique h ((sign_limit C d).const_mul z)
  rw [hd.neg_one_pow,mul_neg_one] at e
  apply hz
  linear_combination e / 2

/-- The sign at the fixed background detects every odd multiplicity. -/
theorem invariant_iff (C : Cutoff) (d : ℕ) :
    Tendsto (fun n => berezin (Fin (C.size n)) ^ d) atTop (𝓝 1) ↔ Even d := by
  constructor
  · intro h
    rcases Nat.even_or_odd d with he | ho
    · exact he
    · exact False.elim (odd_obstruction C ho one_ne_zero (by simpa))
  · intro hd
    simpa only [hd.neg_one_pow] using sign_limit C d

/-- Tensor products multiply the holonomy scalars on a real metric
line. No knowledge of which sign a loop carries is required here. -/
theorem cancel_any_loop (L : ℝ ≃ₗᵢ[ℝ] ℝ) {d : ℕ} (hd : Even d) :
    (L 1)^d = 1 := by
  have he : (L 1)^2 = 1 := by
    rw [← sq_abs,← Real.norm_eq_abs,L.norm_map,norm_one,one_pow]
  obtain ⟨k,rfl⟩ := hd
  rw [← two_mul,pow_mul,he,one_pow]

def leftDoublets (kinds : List Charges.Kind) : ℕ :=
  (kinds.map fun k => if k.hand = 1 ∧ k.partners = 2 then k.colours else 0).sum

theorem count_family (qu qe : ℝ) :
    leftDoublets (Charges.family qu qe) = 3 + 1 ∧
      leftDoublets (Charges.familyWithNeutrino qu qe) = 3 + 1 := by
  norm_num [leftDoublets,Charges.family,Charges.familyWithNeutrino]

theorem family_cancels (qu qe : ℝ) (L : ℝ ≃ₗᵢ[ℝ] ℝ) :
    (L 1)^(leftDoublets (Charges.family qu qe)) = 1 ∧
    (L 1)^(leftDoublets (Charges.familyWithNeutrino qu qe)) = 1 := by
  rw [(count_family qu qe).1,(count_family qu qe).2]
  exact ⟨cancel_any_loop L (by decide),cancel_any_loop L (by decide)⟩

end
end Theory.Doublet
