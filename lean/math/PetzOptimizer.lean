import math.PetzRatios

/-!
# Equality in the quadratic variational problem

The loss from an arbitrary test is a sum of two weighted squares. In
particular, the action on the support of the reference is unique.
-/
namespace Theory.Petz
open Matrix RelativeEntropy StrongSubadditivity
open scoped ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ} {t : ℝ}

omit [DecidableEq n] in
private theorem tr_star (hp : ρ.PosSemidef) (X : Matrix n n ℂ) :
    (ρ * Xᴴ).trace.re = (ρ * X).trace.re := by
  rw [trace_mul_comm,← show (ρ * X)ᴴ = Xᴴ * ρ from by
    rw [conjTranspose_mul,hp.isHermitian.eq],trace_conjTranspose]
  exact Complex.conj_re _

omit [DecidableEq n] in
private theorem pair_normal (hp : ρ.PosSemidef) {Y : Matrix n n ℂ}
    (e : (1-t) • (ρ * Y) + t • (Y * σ) = ρ) (D : Matrix n n ℂ) :
    (1-t) * (ρ * (Y * Dᴴ)).trace.re + t * (σ * (Dᴴ * Y)).trace.re =
    (ρ * D).trace.re := by
  have a := congrArg (fun Z => (Z * Dᴴ).trace.re) e
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,
    Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,Matrix.mul_assoc,Matrix.mul_assoc Y,trace_mul_comm Y,
    Matrix.mul_assoc σ,tr_star hp] at a
  exact a

omit [DecidableEq n] in
theorem loss (hp : ρ.PosSemidef) (hq : σ.PosSemidef) {Y : Matrix n n ℂ}
    (e : (1-t) • (ρ * Y) + t • (Y * σ) = ρ) (X : Matrix n n ℂ) :
    quadraticTest ρ σ t Y - quadraticTest ρ σ t X =
      (1-t) * (ρ * ((X-Y) * (X-Y)ᴴ)).trace.re +
      t * (σ * ((X-Y)ᴴ * (X-Y))).trace.re := by
  obtain ⟨D,rfl⟩ : ∃ D, X = D + Y := ⟨X-Y, (sub_add_cancel X Y).symm⟩
  have a : (ρ * (D * Yᴴ)).trace.re = (ρ * (Y * Dᴴ)).trace.re := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using tr_star hp (Y * Dᴴ)
  have b : (σ * (Yᴴ * D)).trace.re = (σ * (Dᴴ * Y)).trace.re := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using tr_star hq (Dᴴ * Y)
  simp only [quadraticTest,add_sub_cancel_right,conjTranspose_add,Matrix.add_mul,
    Matrix.mul_add,trace_add,Complex.add_re,a,b]
  linarith only [pair_normal hp e D]

theorem vanish_of_trace (hq : σ.PosSemidef) {m : Type*} [Fintype m] {D : Matrix m n ℂ}
    (hz : (σ * (Dᴴ * D)).trace.re = 0) : D * σ = 0 := by
  have z : (σ * (Dᴴ * D)).trace = 0 := Complex.ext hz
    (Capacity.trace_mul_posSemidef_nonneg σ _ hq (posSemidef_conjTranspose_mul_self D)).2
  have h : D * root σ = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,root_star,← Matrix.mul_assoc,Matrix.mul_assoc (root σ),
      trace_mul_cycle,root_sq hq,z]
  rw [← root_sq hq,← Matrix.mul_assoc,h,Matrix.zero_mul]

theorem optimal (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {Y : Matrix n n ℂ} (e : (1-t) • (ρ * Y) + t • (Y * σ) = ρ) :
    IsGreatest (Set.range (quadraticTest ρ σ t)) (quadraticTest ρ σ t Y) := by
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro _ ⟨X,rfl⟩
  rw [← sub_nonneg,loss hp hq e]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2.le) (Capacity.trace_mul_posSemidef_nonneg _ _ hp
      (posSemidef_self_mul_conjTranspose _)).1)
    (mul_nonneg ht.1.le (Capacity.trace_mul_posSemidef_nonneg _ _ hq
      (posSemidef_conjTranspose_mul_self _)).1)

theorem unique_on_support (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Matrix n n ℂ} (e : (1-t) • (ρ * Y) + t • (Y * σ) = ρ)
    (he : quadraticTest ρ σ t X = quadraticTest ρ σ t Y) : (X-Y) * σ = 0 := by
  have a := mul_nonneg (sub_nonneg.mpr ht.2.le) (Capacity.trace_mul_posSemidef_nonneg _ _ hp
      (posSemidef_self_mul_conjTranspose (X-Y))).1
  have b := (Capacity.trace_mul_posSemidef_nonneg _ _ hq
      (posSemidef_conjTranspose_mul_self (X-Y))).1
  apply vanish_of_trace hq
  apply le_antisymm _ b
  apply nonpos_of_mul_nonpos_right _ ht.1
  linarith only [loss hp hq e X,he,a]

end
end Theory.Petz
