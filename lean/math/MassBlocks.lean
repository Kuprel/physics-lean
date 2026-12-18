import math.MassRephasing

/-!
# Exact stabilizer of a Dirac charged current

The left part of a singular basis may be rotated by the full unitary
group on each equal-mass block. This includes a zero singular block.
The two sectors act on opposite sides of their mixing matrix.
-/
namespace Theory.MassBlocks
noncomputable section
open Matrix YukawaSpectrum MassRephasing
variable {n : ℕ} {Y Z A B V W : Mat n} {m d : Fin n → ℝ}

structure Rotation (m : Fin n → ℝ) (A : Mat n) : Prop where
  unitary : Aᴴ * A = 1
  block : ∀ i j, m i ≠ m j → A i j = 0

theorem Rotation.adjoint (h : Rotation m A) : Rotation m Aᴴ where
  unitary := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp h.unitary]
  block i j hij := by rw [conjTranspose_apply,h.block j i (Ne.symm hij),star_zero]

theorem Rotation.mul (ha : Rotation m A) (hb : Rotation m B) : Rotation m (A*B) where
  unitary := product ha.unitary hb.unitary
  block i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases e : m i = m k
    · rw [hb.block k j (e ▸ hij),mul_zero]
    · rw [ha.block i k e,zero_mul]

theorem Rotation.phase {p : Fin n → ℂ} (hp : Phases p) : Rotation m (diagonal p) where
  unitary := (diagUnit p).mpr hp
  block _ _ h := diagonal_apply_ne p (ne_of_apply_ne m h)

theorem Rotation.identity : Rotation m (1 : Mat n) where
  unitary := by simp
  block _ _ h := one_apply_ne (ne_of_apply_ne m h)

theorem Rotation.commutes (h : Rotation m A) (f : ℝ → ℂ) :
    diagonal (f ∘ m) * A = A * diagonal (f ∘ m) := by
  ext i j
  simp only [diagonal_mul,mul_diagonal,Function.comp_apply]
  by_cases e : m i = m j
  · rw [e,mul_comm]
  · rw [h.block i j e,mul_zero,zero_mul]

theorem mass_iff {v : ℝ} (hv : v ≠ 0) :
    Rotation (mass v Y) A ↔ Rotation (singular Y) A := by
  have h (i j : Fin n) : mass v Y i = mass v Y j ↔ singular Y i = singular Y j :=
    mul_right_inj' (div_ne_zero hv (by positivity) : v / Real.sqrt 2 ≠ 0)
  constructor <;> intro ha
  · exact ⟨ha.unitary,fun i j he => ha.block i j (mt (h i j).mp he)⟩
  · exact ⟨ha.unitary,fun i j he => ha.block i j (mt (h i j).mpr he)⟩

def rotate (b : BasisPair Y) (h : Rotation (singular Y) A) : BasisPair Y where
  L := b.L * A
  R := b.R * A
  left := product b.left h.unitary
  right := product b.right h.unitary
  diag := by
    rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ Y,
      ← Matrix.mul_assoc _ _ A,b.diag]
    have e := h.commutes Complex.ofReal
    rw [show diagonal (fun i => (singular Y i : ℂ)) * A = _ from e,
      ← Matrix.mul_assoc,h.unitary,Matrix.one_mul]
    rfl

theorem freedom (b c : BasisPair Y) : Rotation (singular Y) (b.Lᴴ * c.L) := by
  let D := diagonal (fun i => (singular Y i : ℂ)^2)
  have e : b.L * (b.Lᴴ * c.L) = c.L := by
    rw [← Matrix.mul_assoc,mul_eq_one_comm.mp b.left,Matrix.one_mul]
  have hc : D * (b.Lᴴ * c.L) = (b.Lᴴ * c.L) * D := by
    apply_fun (b.L * ·) using Function.LeftInverse.injective
      (g := (b.Lᴴ * ·)) (fun X => by simp [← Matrix.mul_assoc,b.left])
    change b.L * (D * (b.Lᴴ * c.L)) = b.L * ((b.Lᴴ * c.L) * D)
    unfold D
    rw [← Matrix.mul_assoc,← eigen b,Matrix.mul_assoc,e,← Matrix.mul_assoc,e,eigen c]
  refine ⟨(currents b c).2.2.2,?_⟩
  intro i j hij
  have h := congrArg (fun X : Mat n => X i j) hc
  simp only [D,diagonal_mul,mul_diagonal] at h
  have hs : (singular Y i : ℂ)^2 ≠ (singular Y j : ℂ)^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Ne,Complex.ofReal_inj]
    exact mt (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hij
  exact (mul_eq_zero.mp (show ((singular Y i : ℂ)^2 - (singular Y j : ℂ)^2) *
    (b.Lᴴ * c.L) i j = 0 by rw [sub_mul,h,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr hs)

def Equivalent (m d : Fin n → ℝ) (V W : Mat n) : Prop :=
  ∃ A B, Rotation m A ∧ Rotation d B ∧ W = A * V * B

theorem orbit (b : BasisPair Y) (c : BasisPair Z) (W : Mat n) :
    (∃ b' : BasisPair Y, ∃ c' : BasisPair Z, W = mixing b' c') ↔
      Equivalent (singular Y) (singular Z) (mixing b c) W := by
  constructor
  · rintro ⟨b',c',rfl⟩
    refine ⟨_,_,freedom b' b,freedom c c',?_⟩
    simp only [mixing,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc c.L c.Lᴴ,mul_eq_one_comm.mp c.left,Matrix.one_mul,
      ← Matrix.mul_assoc b.L b.Lᴴ,mul_eq_one_comm.mp b.left,Matrix.one_mul]
  · rintro ⟨A,B,ha,hb,rfl⟩
    refine ⟨rotate b ha.adjoint,rotate c hb,?_⟩
    simp [mixing,rotate,conjTranspose_mul,Matrix.mul_assoc]

theorem simple (hm : Function.Injective m) :
    Rotation m A ↔ ∃ p, Phases p ∧ A = diagonal p := by
  constructor
  · intro h
    have e : A = diagonal (fun i => A i i) := by
      ext i j
      by_cases hij : i = j
      · simp [hij]
      · rw [h.block i j (hm.ne hij),diagonal_apply_ne _ hij]
    exact ⟨_,(diagUnit _).mp (e ▸ h.unitary),e⟩
  · rintro ⟨p,hp,rfl⟩
    exact Rotation.phase hp

theorem simple_moduli (hm : Function.Injective m) (hd : Function.Injective d)
    (h : Equivalent m d V W) (i j : Fin n) : ‖V i j‖ = ‖W i j‖ := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  obtain ⟨p,hp,rfl⟩ := (simple hm).mp ha
  obtain ⟨q,hq,rfl⟩ := (simple hd).mp hb
  simp [mul_diagonal,diagonal_mul,hp i,hq j]

theorem all_equal (hm : ∀ i j, m i = m j) (hv : Vᴴ*V = 1) (hw : Wᴴ*W = 1) :
    Equivalent m d V W := by
  refine ⟨W * Vᴴ,1,⟨product hw ?_,fun i j h => (h (hm i j)).elim⟩,Rotation.identity,?_⟩
  · rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hv]
  · rw [Matrix.mul_one,Matrix.mul_assoc,hv,Matrix.mul_one]

end
end Theory.MassBlocks
