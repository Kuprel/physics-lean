import FromAxioms.YukawaSpectrum

/-!
# Residual freedom of the mass basis

The same phase on a left and right field leaves its mass unchanged.
For a simple ordered mass-squared spectrum these phases exhaust the
freedom of the left basis. Degenerate masses can allow more rotations.
-/
namespace FromAxioms.MassRephasing
noncomputable section
open Matrix YukawaSpectrum
open scoped ComplexConjugate
variable {n : ℕ} {Y Z : Mat n}

def Phases (p : Fin n → ℂ) := ∀ i, ‖p i‖ = 1

theorem cancel {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

theorem diagUnit (p : Fin n → ℂ) :
    (diagonal p)ᴴ * diagonal p = 1 ↔ Phases p := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  constructor
  · intro h i
    have ht := congrArg (fun A : Mat n => A i i) h
    simp only [diagonal_apply_eq,Pi.star_apply,one_apply_eq] at ht
    have he := congrArg norm ht
    simp only [norm_mul,norm_star,norm_one] at he
    nlinarith [norm_nonneg (p i)]
  · intro h
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq,Pi.star_apply,one_apply_eq,mul_comm (star _),cancel (h i)]
    · simp [hij]

theorem product {A B : Mat n} (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) :
    (A*B)ᴴ*(A*B) = 1 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ,ha,Matrix.mul_one,hb]

def rephase (b : BasisPair Y) {p : Fin n → ℂ} (hp : Phases p) : BasisPair Y where
  L := b.L * diagonal p
  R := b.R * diagonal p
  left := product b.left ((diagUnit p).mpr hp)
  right := product b.right ((diagUnit p).mpr hp)
  diag := by
    rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ Y,
      ← Matrix.mul_assoc _ _ (diagonal p),b.diag,diagonal_conjTranspose,
      diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Pi.star_apply]
    linear_combination (singular Y i : ℂ) * cancel (hp i)

def change (V : Mat n) (p q : Fin n → ℂ) := diagonal p * V * diagonal q

theorem entry (V : Mat n) (p q : Fin n → ℂ) (i j : Fin n) :
    change V p q i j = p i * V i j * q j := by
  rw [change,mul_diagonal,diagonal_mul]

theorem realizable (u : BasisPair Y) (d : BasisPair Z) {p q : Fin n → ℂ}
    (hp : Phases p) (hq : Phases q) :
    ∃ u' : BasisPair Y, ∃ d' : BasisPair Z, mixing u' d' = change (mixing u d) p q := by
  have hc : Phases (star p) := fun i => by simp [hp i]
  refine ⟨rephase u hc,rephase d hq,?_⟩
  simp [rephase,mixing,change,conjTranspose_mul,diagonal_conjTranspose,Matrix.mul_assoc]

theorem eigen (b : BasisPair Y) :
    (Y * Yᴴ) * b.L = b.L * diagonal (fun i => (singular Y i : ℂ)^2) := by
  let D := diagonal (fun i => (singular Y i : ℂ))
  have he : D * Dᴴ = diagonal (fun i => (singular Y i : ℂ)^2) := by
    simp [D,diagonal_conjTranspose,diagonal_mul_diagonal,sq]
  rw [← he,show D = _ from b.diag.symm,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc b.R b.Rᴴ,mul_eq_one_comm.mp b.right,Matrix.one_mul,
    ← Matrix.mul_assoc b.L b.Lᴴ,mul_eq_one_comm.mp b.left,Matrix.one_mul]

theorem freedom (b c : BasisPair Y) (simple : Function.Injective (fun i => (singular Y i : ℂ)^2)) :
    ∃ p, Phases p ∧ c.L = b.L * diagonal p := by
  let M := b.Lᴴ * c.L
  let D := diagonal (fun i => (singular Y i : ℂ)^2)
  have he : c.L = b.L * M := by
    rw [show M = _ from rfl,← Matrix.mul_assoc,mul_eq_one_comm.mp b.left,Matrix.one_mul]
  have hc : D * M = M * D := by
    apply_fun (b.L * ·) using Function.LeftInverse.injective
      (g := (b.Lᴴ * ·)) (fun X => by simp [← Matrix.mul_assoc,b.left])
    change b.L * (D * M) = b.L * (M * D)
    unfold D
    rw [← Matrix.mul_assoc,← eigen b,Matrix.mul_assoc,← he,← Matrix.mul_assoc,← he,eigen c]
  have hd : M = diagonal (fun i => M i i) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    have h := congrArg (fun A : Mat n => A i j) hc
    simp only [D,diagonal_mul,mul_diagonal] at h
    rw [diagonal_apply_ne _ hij]
    exact (mul_eq_zero.mp (show ((singular Y i : ℂ)^2 - (singular Y j : ℂ)^2) * M i j = 0 by
      rw [sub_mul,h,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr (simple.ne hij))
  refine ⟨_, (diagUnit _).mp ?_,he.trans (congrArg (b.L * ·) hd)⟩
  rw [← hd]
  exact (currents b c).2.2.2

theorem exhaustive (u u' : BasisPair Y) (d d' : BasisPair Z)
    (sy : Function.Injective (fun i => (singular Y i : ℂ)^2))
    (sz : Function.Injective (fun i => (singular Z i : ℂ)^2)) :
    ∃ p q, Phases p ∧ Phases q ∧ mixing u' d' = change (mixing u d) p q := by
  obtain ⟨p,hp,h⟩ := freedom u u' sy
  obtain ⟨q,hq,k⟩ := freedom d d' sz
  refine ⟨star p,q,fun i => by simp [hp i],hq,?_⟩
  simp [h,k,mixing,change,conjTranspose_mul,diagonal_conjTranspose,Matrix.mul_assoc]

theorem preserves {V : Mat n} (unit : Vᴴ * V = 1)
    {p q : Fin n → ℂ} (hp : Phases p) (hq : Phases q) :
    (change V p q)ᴴ * change V p q = 1 :=
  product (product ((diagUnit p).mpr hp) unit) ((diagUnit q).mpr hq)

end
end FromAxioms.MassRephasing
