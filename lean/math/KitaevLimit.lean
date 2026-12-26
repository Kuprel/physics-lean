import math.KitaevBound

/-!
# Thermodynamic limit and first zero for the supersymmetric Kitaev chain

* `thermodynamic_limit` proves existence at every coupling in [0, 1/2].
  The convergence is uniform, with error at most 9/L per site (`ring_error`).
* `first_zero` locates the first zero of the continuous limiting density in
  [π/(π+4), 1/2], using the lower bound and the endpoint of `KitaevBound`.
* `target_iff` reduces the single-transition hypothesis to a statement about finite open chains. The narrower
  window and the absence of later positive values are still open.

Delete one summand from the charge. Only intersecting pairs survive in the
change of its square. Their operator norms give a constant bound for each cut.
After splitting the register, the right charge carries a left parity string.
This makes the mixed terms cancel, so the two ground energies add. Applying
subadditivity to both signs of the open-chain energy gives the error bounds.
-/

set_option autoImplicit false

namespace Theory.KitaevLimit
open Matrix Filter Set ManyBitPauli Kitaev KitaevBound
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator
noncomputable section

abbrev Mat (ι : Type) := Matrix ι ι ℂ

/-! ## Attained spectral lower bounds -/

section Spectral
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The same minimum condition as in `Kitaev.ground`, also for open chains. -/
def Bottom (H : Mat ι) (E : ℝ) : Prop :=
  (H - (E : ℂ) • 1).PosSemidef ∧
    ∃ ψ : ι → ℂ, ψ ≠ 0 ∧ H *ᵥ ψ = (E : ℂ) • ψ

theorem has_bottom [Nonempty ι] {H : Mat ι} (h : H.IsHermitian) : ∃ E, Bottom H E := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  refine ⟨h.eigenvalues i, ?_, ⇑(h.eigenvectorBasis i), ?_, ?_⟩
  · have le : algebraMap ℝ (Mat ι) (h.eigenvalues i) ≤ H := by
      apply algebraMap_le_of_le_spectrum _ (isHermitian_iff_isSelfAdjoint.mp h)
      rw [h.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨j, rfl⟩
      exact hi j (Finset.mem_univ _)
    rw [Algebra.algebraMap_eq_smul_one] at le
    rw [Complex.coe_smul]
    exact nonneg_iff_posSemidef.mp (sub_nonneg.mpr le)
  · exact (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
  · rw [Complex.coe_smul]
    exact h.mulVec_eigenvectorBasis i

variable {A B : Mat ι} {a b r : ℝ}

theorem Bottom.nonneg (ha : Bottom A a) (h : A.PosSemidef) : 0 ≤ a := by
  obtain ⟨_, ψ, hp, he⟩ := ha
  exact eigen_ge (μ := 0) (H := A) (by simpa using h) hp he

theorem Bottom.le_add (ha : Bottom A a) (hb : Bottom B b) (hn : ‖A - B‖ ≤ r) :
    a ≤ b + r := by
  have hA : A.IsHermitian := by
    simpa using ha.1.isHermitian.add (isHermitian_one.smul (show IsSelfAdjoint (a : ℂ) by
      rw [isSelfAdjoint_iff]; simp))
  have hB : B.IsHermitian := by
    simpa using hb.1.isHermitian.add (isHermitian_one.smul (show IsSelfAdjoint (b : ℂ) by
      rw [isSelfAdjoint_iff]; simp))
  have h := (isHermitian_iff_isSelfAdjoint.mp (hA.sub hB)).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h
  have hl : A - B ≤ (r : ℂ) • (1 : Mat ι) := by
    rw [Complex.coe_smul]
    exact h.trans (smul_le_smul_of_nonneg_right hn PosSemidef.one.nonneg)
  have hp : (B - ((a - r : ℝ) : ℂ) • 1).PosSemidef := by
    rw [Complex.ofReal_sub, sub_smul, show B - ((a : ℂ) • 1 - (r : ℂ) • 1) =
        (A - (a : ℂ) • 1) + ((r : ℂ) • 1 - (A - B)) by abel]
    exact ha.1.add (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hl))
  obtain ⟨_, ψ, hv, he⟩ := hb
  exact sub_le_iff_le_add.mp (eigen_ge hp hv he)

theorem Bottom.close (ha : Bottom A a) (hb : Bottom B b) (hn : ‖A - B‖ ≤ r) :
    |a - b| ≤ r := by
  have h := ha.le_add hb hn
  have k := hb.le_add ha (r := r) (by rw [norm_sub_rev]; exact hn)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem Bottom.relabel (ha : Bottom A a) (f : κ ≃ ι) : Bottom (A.submatrix f f) a := by
  obtain ⟨hp, ψ, hv, he⟩ := ha
  refine ⟨?_, ψ ∘ f, fun e => hv (funext fun i => ?_), ?_⟩
  · simpa only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply, submatrix_one_equiv] using hp.submatrix f
  · simpa using congrFun e (f.symm i)
  · funext i
    change (∑ j, A (f i) (f j) * ψ (f j)) = (a : ℂ) * ψ (f i)
    rw [Equiv.sum_comp f (fun j => A (f i) j * ψ j)]
    exact congrFun he (f i)

def pairVec (v : ι → ℂ) (w : κ → ℂ) (p : ι × κ) := v p.1 * w p.2

omit [DecidableEq ι] [DecidableEq κ] in
theorem pair_action (X : Mat ι) (Y : Mat κ) (v : ι → ℂ) (w : κ → ℂ) :
    (X ⊗ₖ Y) *ᵥ pairVec v w = pairVec (X *ᵥ v) (Y *ᵥ w) := by
  funext ⟨i,j⟩
  simp only [pairVec, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem Bottom.tensor {D : Mat κ} (ha : Bottom A a) (hd : Bottom D b) :
    Bottom (A ⊗ₖ (1 : Mat κ) + (1 : Mat ι) ⊗ₖ D) (a + b) := by
  obtain ⟨p, v, hv, he⟩ := ha
  obtain ⟨q, w, hw, hf⟩ := hd
  refine ⟨?_, pairVec v w, ?_, ?_⟩
  · have h := (p.kronecker (show (1 : Mat κ).PosSemidef from PosSemidef.one)).add
      ((show (1 : Mat ι).PosSemidef from PosSemidef.one).kronecker q)
    have h1 (X Y : Mat ι) (Z : Mat κ) : (X-Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
      ext ⟨i,j⟩ ⟨k,l⟩; simp [sub_mul]
    have h2 (X : Mat ι) (Y Z : Mat κ) : X ⊗ₖ (Y-Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
      ext ⟨i,j⟩ ⟨k,l⟩; simp [mul_sub]
    simp only [h1, h2, smul_kronecker, kronecker_smul, one_kronecker_one] at h
    rw [Complex.ofReal_add, add_smul, add_sub_add_comm]
    exact h
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    exact fun e => mul_ne_zero hi hj (congrFun e (i,j))
  · rw [add_mulVec, pair_action, pair_action, one_mulVec, one_mulVec, he, hf]
    funext ⟨i,j⟩
    simp only [pairVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add]
    ring

end Spectral

/-! ## Deleting one bond

Each odd summand has norm at most one. Only summands sharing a site with
the deleted bond can contribute to the anticommutator. -/

variable {L : ℕ}

/-- One summand of the supercharge, from site i to site j. -/
def edge (α : ℝ) (i j : Fin L) : Register L :=
  (1 - (α : ℂ)) • b i + (Complex.I * α) • (b i * b j * c i)

theorem edge_herm (α : ℝ) {i j : Fin L} (h : i ≠ j) : (edge α i j)ᴴ = edge α i j := by
  have hc : (b i * b j * c i)ᴴ = -(b i * b j * c i) := by
    rw [conjTranspose_mul, conjTranspose_mul, b_herm, b_herm, c_herm, ← mul_assoc]
    exact reverse_three (b_anti h.symm) (cb_anti i i) (cb_anti i j)
  rw [edge, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, b_herm, hc,
    smul_neg, ← neg_smul]
  simp

theorem anti_edge {W : Register L} (α : ℝ) {i j : Fin L}
    (h₁ : W * b i = -(b i * W)) (h₂ : W * b j = -(b j * W))
    (h₃ : W * c i = -(c i * W)) : W * edge α i j = -(edge α i j * W) := by
  have h := anti_three h₁ h₂ h₃
  have h' : W * (b i * b j * c i) = -(b i * b j * c i * W) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  simp only [edge, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h₁, h', smul_neg, neg_add]

theorem edge_far (α : ℝ) {i j k l : Fin L} (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) : edge α i j * edge α k l + edge α k l * edge α i j = 0 := by
  have hx (p : Fin L) (hp : p ≠ i) (hp' : p ≠ j) :
      edge α i j * b p = -(b p * edge α i j) := by
    rw [anti_edge α (b_anti hp) (b_anti hp') (bc_anti p i), neg_neg]
  have hz : edge α i j * c k = -(c k * edge α i j) := by
    rw [anti_edge α (cb_anti k i) (cb_anti k j) (c_anti hik.symm), neg_neg]
  rw [anti_edge α (hx k hik.symm hjk.symm) (hx l hil.symm hjl.symm) hz, neg_add_cancel]

theorem involution_norm {A : Register L} (h : Aᴴ = A) (h2 : A * A = 1) : ‖A‖ = 1 := by
  have e := CStarRing.norm_star_mul_self (x := A)
  rw [star_eq_conjTranspose, h, h2, norm_one] at e
  nlinarith [norm_nonneg A]

theorem edge_norm {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (i j : Fin L) : ‖edge α i j‖ ≤ 1 := by
  have h (k : Fin L) := involution_norm (b_herm k) (b_sq k)
  have h' := involution_norm (c_herm i) (c_sq i)
  have hc : ‖b i * b j * c i‖ ≤ 1 := by
    calc
      _ ≤ ‖b i * b j‖ * ‖c i‖ := norm_mul_le _ _
      _ ≤ ‖b i‖ * ‖b j‖ * ‖c i‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = 1 := by rw [h, h, h']; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, h, norm_mul, Complex.norm_I, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ha.1, abs_of_nonneg (show 0 ≤ 1 - α by linarith [ha.2])]
  nlinarith [ha.1]

def lineTerm (α : ℝ) (i : Fin L) : Register L :=
  if h : i.val + 1 < L then edge α i ⟨i.val + 1,h⟩ else 0

/-- Delete the entire last charge summand, including its linear part. -/
def lineQ (L : ℕ) (α : ℝ) : Register L := ∑ i, lineTerm α i

theorem line_herm (α : ℝ) : (lineQ L α)ᴴ = lineQ L α := by
  rw [lineQ, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineTerm]
  split
  · exact edge_herm α (by intro e; have := congrArg Fin.val e; simp at this)
  · exact conjTranspose_zero

theorem as_succ [NeZero L] (i : Fin L) (h : i.val + 1 < L) :
    i + 1 = ⟨i.val+1,h⟩ := by
  apply Fin.ext
  rw [val_succ (by omega), ite_eq_left h]

theorem ring_line (n : ℕ) (α : ℝ) :
    charge (n+1) α = lineQ (n+1) α + edge α (Fin.last n) 0 := by
  have e (i : Fin (n+1)) : edge α i (i+1) = lineTerm α i +
      (if i = Fin.last n then edge α (Fin.last n) 0 else 0) := by
    by_cases hi : i = Fin.last n
    · subst i
      simp [lineTerm]
    · have hl : i.val + 1 < n+1 := by have := mt Fin.ext hi; simp at this; omega
      rw [lineTerm, dite_eq_left hl, ite_eq_right hi, add_zero, as_succ i hl]
  change (∑ i : Fin (n+1), edge α i (i+1)) = _
  simp_rw [e]
  simp [Finset.sum_add_distrib,lineQ]

theorem bracket_norm [NeZero L] {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (x y : Fin L) :
    ‖lineQ L α * edge α x y + edge α x y * lineQ L α‖ ≤ 8 := by
  let cost (u v : Fin L) : ℝ := if u = v then 2 else 0
  have cp (u v : Fin L) : 0 ≤ cost u v := by unfold cost; split <;> norm_num
  have one (u : Fin L) : ∑ i, cost i u = 2 := by simp [cost]
  have shifted (u : Fin L) : ∑ i : Fin L, cost (i+1) u = 2 :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin L)) (fun i => cost i u)).trans (one u)
  rw [lineQ, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin L, (cost i x + cost i y + cost (i+1) x + cost (i+1) y) := by
      apply Finset.sum_le_sum
      intro i _
      have p := cp i x
      have q := cp i y
      have r := cp (i+1) x
      have s := cp (i+1) y
      rw [lineTerm]
      split
      next h =>
        rw [← as_succ i h]
        have t : ‖edge α i (i+1) * edge α x y + edge α x y * edge α i (i+1)‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
          have e := mul_le_mul (edge_norm ha i (i+1)) (edge_norm ha x y)
            (norm_nonneg _) (by norm_num)
          linarith
        by_cases h1 : i = x
        · have e : cost i x = 2 := ite_eq_left h1
          linarith
        by_cases h2 : i = y
        · have e : cost i y = 2 := ite_eq_left h2
          linarith
        by_cases h3 : i+1 = x
        · have e : cost (i+1) x = 2 := ite_eq_left h3
          linarith
        by_cases h4 : i+1 = y
        · have e : cost (i+1) y = 2 := ite_eq_left h4
          linarith
        rw [edge_far α h1 h2 h3 h4, norm_zero]
        linarith
      next => simp only [zero_mul, mul_zero, add_zero, norm_zero]; linarith
    _ = 8 := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      one, one, shifted, shifted]; norm_num

/-- Square the charge with the same factor of one half as on the ring. -/
def energy {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Mat ι) : Mat ι := (1/2 : ℂ) • (Q * Q)

theorem energy_psd {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Mat ι} (h : Qᴴ = Q) :
    (energy Q).PosSemidef := by
  have hp := posSemidef_conjTranspose_mul_self Q
  rw [h] at hp
  exact hp.smul (show (0 : ℂ) ≤ 1/2 by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1/2 by norm_num))

theorem change_one [NeZero L] {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (x y : Fin L)
    {s : ℂ} (hs : ‖s‖ = 1) :
    ‖energy (lineQ L α + s • edge α x y) - energy (lineQ L α)‖ ≤ 9/2 := by
  let Q := lineQ L α
  let T := edge α x y
  have e : energy (Q + s • T) - energy Q =
      (1/2 : ℂ) • (s • (Q*T + T*Q) + (s*s) • (T*T)) := by
    simp only [energy, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    abel
  rw [e, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  have hh := norm_add_le (s • (Q*T + T*Q)) ((s*s) • (T*T))
  rw [norm_smul, norm_smul, norm_mul, hs, one_mul, one_mul, one_mul] at hh
  have hb : ‖T*T‖ ≤ 1 := (norm_mul_le T T).trans <| by
    nlinarith [edge_norm ha x y, show 0 ≤ ‖edge α x y‖ from norm_nonneg _]
  have hx : ‖Q*T + T*Q‖ ≤ 8 := bracket_norm ha x y
  linarith

/-! ## Joining registers and their Jordan–Wigner strings -/

variable {m n : ℕ}

def glue (m n : ℕ) : Bits m × Bits n ≃ Bits (m+n) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  left_inv p := by ext <;> simp
  right_inv x := by
    funext i
    cases i using Fin.addCases <;> simp

def splitAtCut (m n : ℕ) (A : Register (m+n)) : Mat (Bits m × Bits n) :=
  A.submatrix (glue m n) (glue m n)

theorem split_mul (A B : Register (m+n)) :
    splitAtCut m n (A * B) = splitAtCut m n A * splitAtCut m n B :=
  (submatrix_mul_equiv _ _ _ _ _).symm

theorem split_add (A B : Register (m+n)) :
    splitAtCut m n (A + B) = splitAtCut m n A + splitAtCut m n B := rfl

theorem split_scale (s : ℂ) (A : Register (m+n)) :
    splitAtCut m n (s • A) = s • splitAtCut m n A := rfl

theorem split_string (P : Fin (m+n) → BitMat) :
    splitAtCut m n (piKron P) =
      piKron (fun i => P (Fin.castAdd n i)) ⊗ₖ piKron (fun i => P (Fin.natAdd m i)) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [splitAtCut, submatrix_apply, glue, Equiv.coe_fn_mk, piKron_apply,
    kroneckerMap_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

def parity (m : ℕ) : Register m := piKron (fun _ => Qubit.σz)

theorem parity_sq : parity m * parity m = 1 := by
  rw [parity, piKron_mul]
  simp only [sz_sq, piKron_one]

theorem parity_odd (i : Fin m) (P : BitMat) (h : P * Qubit.σz = -(Qubit.σz * P)) :
    parity m * majorana i P = -(majorana i P * parity m) := by
  rw [parity, majorana, piKron_mul, piKron_mul, ← piKron_neg_at _ i]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp [h]
  · rw [Function.update_of_ne e]
    split_ifs <;> simp_all

theorem parity_line (α : ℝ) : parity m * lineQ m α = -(lineQ m α * parity m) := by
  rw [lineQ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineTerm]
  split
  · exact anti_edge α (parity_odd i _ sx_sz) (parity_odd _ _ sx_sz) (parity_odd i _ sy_sz)
  · simp

theorem split_majorana_left (n : ℕ) (i : Fin m) (P : BitMat) :
    splitAtCut m n (majorana (Fin.castAdd n i) P) = majorana i P ⊗ₖ (1 : Register n) := by
  rw [majorana, split_string]
  have e₁ (j : Fin m) : (if Fin.castAdd n j < Fin.castAdd n i then Qubit.σz
      else if Fin.castAdd n j = Fin.castAdd n i then P else (1 : BitMat)) =
      if j < i then Qubit.σz else if j = i then P else 1 := by
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castAdd]
  have e₂ (j : Fin n) : (if Fin.natAdd m j < Fin.castAdd n i then Qubit.σz
      else if Fin.natAdd m j = Fin.castAdd n i then P else (1 : BitMat)) = 1 := by
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  simp_rw [e₁, e₂]
  rw [piKron_one]; rfl

theorem split_majorana_right (m : ℕ) (i : Fin n) (P : BitMat) :
    splitAtCut m n (majorana (Fin.natAdd m i) P) = parity m ⊗ₖ majorana i P := by
  rw [majorana, split_string]
  have e₁ (j : Fin m) : (if Fin.castAdd n j < Fin.natAdd m i then Qubit.σz
      else if Fin.castAdd n j = Fin.natAdd m i then P else (1 : BitMat)) = Qubit.σz :=
    ite_eq_left (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
  have e₂ (j : Fin n) : (if Fin.natAdd m j < Fin.natAdd m i then Qubit.σz
      else if Fin.natAdd m j = Fin.natAdd m i then P else (1 : BitMat)) =
      if j < i then Qubit.σz else if j = i then P else 1 := by
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  simp_rw [e₁,e₂]
  rfl

theorem split_edge_left (n : ℕ) (α : ℝ) (i j : Fin m) :
    splitAtCut m n (edge α (Fin.castAdd n i) (Fin.castAdd n j)) =
      edge α i j ⊗ₖ (1 : Register n) := by
  simp only [edge, b, c, split_add, split_scale, split_mul, split_majorana_left,
    ← mul_kronecker_mul, one_mul, add_kronecker, smul_kronecker]

theorem split_edge_right (m : ℕ) (α : ℝ) (i j : Fin n) :
    splitAtCut m n (edge α (Fin.natAdd m i) (Fin.natAdd m j)) =
      parity m ⊗ₖ edge α i j := by
  simp only [edge, b, c, split_add, split_scale, split_mul, split_majorana_right,
    ← mul_kronecker_mul, parity_sq, one_mul, kronecker_add, kronecker_smul]

def seam (m n : ℕ) (α : ℝ) : Register (m+1+(n+1)) :=
  edge α (Fin.castAdd (n+1) (Fin.last m)) (Fin.natAdd (m+1) (0 : Fin (n+1)))

def separated (m n : ℕ) (α : ℝ) : Register (m+1+(n+1)) :=
  lineQ (m+1+(n+1)) α - seam m n α

theorem split_sum {ι : Type} [Fintype ι] (F : ι → Register (m+n)) :
    splitAtCut m n (∑ i, F i) = ∑ i, splitAtCut m n (F i) := by
  ext i j; simp only [splitAtCut, submatrix_apply, Matrix.sum_apply]

theorem split_right (m n : ℕ) (α : ℝ) :
    splitAtCut m n (∑ j : Fin n, lineTerm α (Fin.natAdd m j)) = parity m ⊗ₖ lineQ n α := by
  rw [split_sum]
  have h (j : Fin n) : splitAtCut m n (lineTerm α (Fin.natAdd m j)) =
      parity m ⊗ₖ lineTerm α j := by
    by_cases hj : j.val+1 < n
    · have e : (Fin.natAdd m j).val+1 < m+n := by simp only [Fin.val_natAdd]; omega
      rw [lineTerm, dite_eq_left e, lineTerm, dite_eq_left hj,
        show (⟨(Fin.natAdd m j).val+1, e⟩ : Fin (m+n)) =
          Fin.natAdd m ⟨j.val+1,hj⟩ from Fin.ext (by simp [Nat.add_assoc])]
      exact split_edge_right _ _ _ _
    · have e : ¬(Fin.natAdd m j).val+1 < m+n := by simp only [Fin.val_natAdd]; omega
      rw [lineTerm, dite_eq_right e, lineTerm, dite_eq_right hj, kronecker_zero]
      rfl
  simp_rw [h]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [lineQ, Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

theorem split_left (m n : ℕ) (α : ℝ) :
    splitAtCut (m+1) (n+1) (∑ j : Fin (m+1), lineTerm α (Fin.castAdd (n+1) j)) =
      lineQ (m+1) α ⊗ₖ (1 : Register (n+1)) + splitAtCut (m+1) (n+1) (seam m n α) := by
  rw [Fin.sum_univ_castSucc, split_add, split_sum]
  have hs : lineTerm α (Fin.castAdd (n+1) (Fin.last m)) = seam m n α := by
    have h : (Fin.castAdd (n+1) (Fin.last m)).val+1 < m+1+(n+1) := by simp
    rw [lineTerm, dite_eq_left h, seam]
    congr 1
  rw [hs]
  congr 1
  have h (j : Fin m) : splitAtCut (m+1) (n+1) (lineTerm α (Fin.castAdd (n+1) j.castSucc)) =
      lineTerm α j.castSucc ⊗ₖ (1 : Register (n+1)) := by
    have h₁ : j.castSucc.val+1 < m+1 := by simp
    have h₂ : (Fin.castAdd (n+1) j.castSucc).val+1 < m+1+(n+1) := by
      simp only [Fin.val_castAdd]; omega
    rw [lineTerm, dite_eq_left h₂, lineTerm, dite_eq_left h₁]
    exact split_edge_left _ _ j.castSucc ⟨j.castSucc.val+1,h₁⟩
  simp_rw [h]
  rw [lineQ, Fin.sum_univ_castSucc, show lineTerm α (Fin.last m) = 0 by simp [lineTerm], add_zero]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

theorem split_separated (m n : ℕ) (α : ℝ) :
    splitAtCut (m+1) (n+1) (separated m n α) =
      lineQ (m+1) α ⊗ₖ (1 : Register (n+1)) + parity (m+1) ⊗ₖ lineQ (n+1) α := by
  have sub (A B : Register (m+1+(n+1))) :
      splitAtCut (m+1) (n+1) (A-B) = splitAtCut (m+1) (n+1) A - splitAtCut (m+1) (n+1) B := rfl
  rw [separated, sub, lineQ, Fin.sum_univ_add (a := m+1) (b := n+1), split_add,
    split_left, split_right]
  abel

theorem split_energy (m n : ℕ) (α : ℝ) :
    splitAtCut (m+1) (n+1) (energy (separated m n α)) =
      energy (lineQ (m+1) α) ⊗ₖ (1 : Register (n+1)) +
        (1 : Register (m+1)) ⊗ₖ energy (lineQ (n+1) α) := by
  have h' (X : Register (m+1)) (Y : Register (n+1)) :
      (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by ext; simp
  rw [energy, split_scale, split_mul, split_separated]
  simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul, parity_sq,
    parity_line, h', energy, smul_kronecker, kronecker_smul, smul_add, smul_neg]
  abel

/-! ## Almost additive minimum energies -/

theorem line_minimum (n : ℕ) (α : ℝ) : ∃ e, Bottom (energy (lineQ n α)) e :=
  has_bottom (energy_psd (line_herm α)).isHermitian

def lineE (α : ℝ) (n : ℕ) : ℝ := (line_minimum n α).choose

theorem line_bottom (α : ℝ) (n : ℕ) : Bottom (energy (lineQ n α)) (lineE α n) :=
  (line_minimum n α).choose_spec

theorem line_zero (α : ℝ) : lineE α 0 = 0 := by
  have h := line_bottom α 0
  have hz : energy (lineQ 0 α) = 0 := by simp [lineQ, energy]
  rw [hz] at h
  obtain ⟨_, v, hv, he⟩ := h
  rw [zero_mulVec, eq_comm, smul_eq_zero] at he
  exact_mod_cast he.resolve_right hv

theorem separated_bottom (m n : ℕ) (α : ℝ) :
    Bottom (energy (separated m n α)) (lineE α (m+1) + lineE α (n+1)) := by
  have h := (line_bottom α (m+1)).tensor (line_bottom α (n+1))
  rw [← split_energy m n α, splitAtCut] at h
  have h' := h.relabel (glue (m+1) (n+1)).symm
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h'

theorem almost_additive {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (m n : ℕ) :
    |lineE α (m+n) - (lineE α m + lineE α n)| ≤ 9/2 := by
  cases m with
  | zero => simp [line_zero]; norm_num
  | succ m =>
    cases n with
    | zero => simp [line_zero]; norm_num
    | succ n =>
      apply (line_bottom α _).close (separated_bottom m n α)
      rw [norm_sub_rev, separated, seam]
      simpa only [neg_one_smul, sub_eq_add_neg] using
        change_one ha (Fin.castAdd (n+1) (Fin.last m)) (Fin.natAdd (m+1) (0 : Fin (n+1)))
          (s := -1) (by simp)

theorem ring_minimum (α : ℝ) (n : ℕ) : ∃ E, ground (n+3) α E := by
  have h := has_bottom (energy_psd (charge_herm (L := n+3) (by omega) α)).isHermitian
  simpa only [ground, hamiltonian, pow_two, energy, Bottom] using h

def ringE (α : ℝ) (n : ℕ) : ℝ := (ring_minimum α n).choose

theorem ring_ground (α : ℝ) (n : ℕ) : ground (n+3) α (ringE α n) :=
  (ring_minimum α n).choose_spec

theorem ring_bottom (α : ℝ) (n : ℕ) :
    Bottom (energy (charge (n+3) α)) (ringE α n) := by
  simpa only [ground, hamiltonian, pow_two, energy, Bottom] using ring_ground α n

theorem ring_close {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (n : ℕ) :
    |ringE α n - lineE α (n+3)| ≤ 9/2 := by
  apply (ring_bottom α n).close (line_bottom α (n+3))
  rw [ring_line (n+2)]
  simpa only [one_smul] using
    change_one ha (Fin.last (n+2)) 0 (s := 1) (by simp)

/-! ## The limiting energy density and a uniform finite-size estimate -/

theorem sub_limit_bound {f : ℕ → ℝ} (hf : Subadditive f) {e : ℝ}
    (he : Tendsto (fun n => f n / n) atTop (𝓝 e)) {n : ℕ} (hn : n ≠ 0) :
    e ≤ f n / n := by
  by_contra! h
  obtain ⟨r, hr, hre⟩ := exists_between h
  have h₁ := hf.eventually_div_lt_of_div_lt hn hr
  have h₂ := he.eventually (lt_mem_nhds hre)
  obtain ⟨k, hk, hk'⟩ := (h₁.and h₂).exists
  exact lt_asymm hk hk'

theorem has_line_limit {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    ∃ e : ℝ, Tendsto (fun n : ℕ => lineE α n / n) atTop (𝓝 e) := by
  have hs : Subadditive (fun n => lineE α n + 9/2) := by
    intro m n
    have h := (abs_le.mp (almost_additive ha m n)).2
    linarith
  have hb : BddBelow (range (fun n : ℕ => (lineE α n + 9/2) / n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := (line_bottom α n).nonneg (energy_psd (line_herm α))
    exact div_nonneg (by linarith) (by positivity)
  have ht : Tendsto (fun n : ℕ => (9/2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨hs.lim, ?_⟩
  simpa only [add_div, add_sub_cancel_right, sub_zero] using (hs.tendsto_lim hb).sub ht

def densityE (α : ℝ) : ℝ := limUnder atTop (fun n : ℕ => lineE α n / n)

theorem line_limit {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    Tendsto (fun n : ℕ => lineE α n / n) atTop (𝓝 (densityE α)) := by
  obtain ⟨e, h⟩ := has_line_limit ha
  rwa [densityE, h.limUnder_eq]

theorem line_error {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) {n : ℕ} (hn : n ≠ 0) :
    |lineE α n - n * densityE α| ≤ 9/2 := by
  have hs : Subadditive (fun n => lineE α n + 9/2) := by
    intro m n
    linarith [(abs_le.mp (almost_additive ha m n)).2]
  have hs' : Subadditive (fun n => 9/2 - lineE α n) := by
    intro m n
    linarith [(abs_le.mp (almost_additive ha m n)).1]
  have hc : Tendsto (fun n : ℕ => (9/2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo := sub_limit_bound hs (e := densityE α)
    (by simpa only [add_div, add_zero] using (line_limit ha).add hc) hn
  have hhi := sub_limit_bound hs' (e := -densityE α)
    (by simpa only [sub_div, zero_sub] using hc.sub (line_limit ha)) hn
  have hp : (0 : ℝ) < n := by positivity
  rw [le_div_iff₀ hp] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

theorem ring_error {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (n : ℕ) :
    |ringE α n - ((n+3 : ℕ) : ℝ) * densityE α| ≤ 9 := by
  have e := line_error ha (n := n+3) (by omega)
  exact (abs_sub_le _ (lineE α (n+3)) _).trans
    ((add_le_add (ring_close ha n) e).trans (by norm_num))

theorem uniform_limit :
    TendstoUniformlyOn (fun n : ℕ => fun α => ringE α n / ((n+3 : ℕ) : ℝ))
      densityE atTop (Icc 0 (1/2 : ℝ)) := by
  have hc : Tendsto (fun n : ℕ => (9 : ℝ) / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with n hn
  intro α ha
  have hp : (0 : ℝ) < ((n+3 : ℕ) : ℝ) := by positivity
  rw [dist_comm, Real.dist_eq]
  apply lt_of_le_of_lt _ hn
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (ring_error ha n) hp.le

theorem ring_limit {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    Tendsto (fun n => ringE α n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 (densityE α)) :=
  uniform_limit.tendsto_at ha

/-- Thermodynamic limit for periodic rings of length n + 3. -/
theorem thermodynamic_limit (α : ℝ) (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) :=
  ⟨ringE α, densityE α, ring_ground α, ring_limit ha⟩

/-! ## Continuity and the first zero -/

theorem ring_continuous (n : ℕ) : Continuous (fun α => ringE α n) := by
  have hc : Continuous (fun α => charge (n+3) α) := by
    unfold charge
    apply continuous_finsetSum
    intro i _
    fun_prop
  have he : Continuous (fun α => energy (charge (n+3) α)) :=
    (continuous_const (y := (1/2 : ℂ))).smul (hc.mul hc)
  rw [continuous_iff_continuousAt]
  intro α
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun β => ?_)
    (tendsto_iff_dist_tendsto_zero.mp (he.tendsto α))
  rw [Real.dist_eq, dist_eq_norm]
  exact (ring_bottom β n).close (ring_bottom α n) le_rfl

theorem density_continuous : ContinuousOn densityE (Icc 0 (1/2 : ℝ)) :=
  uniform_limit.continuousOn <| Eventually.frequently <| Eventually.of_forall fun n =>
    ((ring_continuous n).div_const _).continuousOn

theorem density_nonneg {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) : 0 ≤ densityE α := by
  refine ge_of_tendsto' (line_limit ha) fun n => ?_
  exact div_nonneg ((line_bottom α n).nonneg (energy_psd (line_herm α))) (by positivity)

theorem density_half : densityE (1/2) = 0 := by
  have h := ring_limit (α := 1/2) ⟨by norm_num, le_rfl⟩
  have hz (n : ℕ) : ringE (1/2) n = 0 := ground_unique (ring_ground _ _) (ground_half' n)
  simp only [hz, zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem density_pos {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (hlt : α < π / (π + 4)) :
    0 < densityE α := by
  have hπ := Real.pi_pos
  have hs : α * (1 + 4 / π) < 1 := by
    rw [show α * (1 + 4 / π) = α * (π + 4) / π by
      rw [mul_div_assoc, add_div, div_self Real.pi_ne_zero], div_lt_one hπ]
    exact (lt_div_iff₀ (by positivity)).mp hlt
  apply lt_of_lt_of_le _ (density_ge_pi ha.1 hs.le (ring_ground α) (ring_limit ha))
  have := sub_pos.mpr hs
  positivity

/-- A first zero exists. This leaves open whether every larger coupling up to
one half also gives zero density. -/
theorem first_zero :
    ∃ a : ℝ, π / (π + 4) ≤ a ∧ a ≤ 1/2 ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α := by
  let Z := Icc 0 (1/2 : ℝ) ∩ densityE ⁻¹' {0}
  have hc : IsClosed Z :=
    density_continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hk : IsCompact Z := isCompact_Icc.of_isClosed_subset hc inter_subset_left
  have hn : Z.Nonempty := ⟨1/2, ⟨by norm_num, le_rfl⟩, density_half⟩
  obtain ⟨a, ha, hmin⟩ := hk.exists_isLeast hn
  have hz : densityE a = 0 := ha.2
  refine ⟨a, ?_, ha.1.2, hz, ?_⟩
  · exact le_of_not_gt fun h => (density_pos ha.1 h).ne' hz
  · intro α h0 hlt
    have hi : α ∈ Icc 0 (1/2 : ℝ) := ⟨h0, hlt.le.trans ha.1.2⟩
    exact lt_of_le_of_ne (density_nonneg hi) fun h => hlt.not_ge (hmin ⟨hi, h.symm⟩)

/-! ## Finite-chain criteria for the remaining phase question -/

/-- Positivity of the bulk density has a finite witness. Conversely, zero
density requires the bound at *all* lengths. -/
theorem zero_iff_bounded {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    densityE α = 0 ↔ ∀ n, lineE α n ≤ 9/2 := by
  constructor
  · intro h n
    by_cases hn : n = 0
    · rw [hn, line_zero]; norm_num
    · simpa only [h, mul_zero, sub_zero] using (abs_le.mp (line_error ha hn)).2
  · intro h
    have hc : Tendsto (fun n : ℕ => (9/2 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact le_antisymm (le_of_tendsto_of_tendsto' (line_limit ha) hc
      (fun n => div_le_div_of_nonneg_right (h n) (by positivity))) (density_nonneg ha)

theorem positive_iff_witness {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    0 < densityE α ↔ ∃ n, 9/2 < lineE α n := by
  rw [lt_iff_le_and_ne, and_iff_right (density_nonneg ha), ne_comm, Ne, zero_iff_bounded ha]
  push Not
  rfl

/-- Equivalent to the single-transition hypothesis. All spectral minima and limits are supplied above.
The remaining obligations are the location and shape of the zero set. -/
theorem target_iff :
    kitaevSupersymmetry ↔
      ∃ a : ℝ, 46/100 < a ∧ a < 47/100 ∧
        ∀ α ∈ Icc 0 (1/2 : ℝ), (a ≤ α ↔ ∀ n, lineE α n ≤ 9/2) := by
  constructor
  · rintro ⟨a, hlo, hhi, phases⟩
    refine ⟨a, hlo, hhi, fun α ha => ?_⟩
    obtain ⟨E, e, hE, he, hpos, hz⟩ := phases α ha
    have h : E = ringE α := funext fun n => ground_unique (hE n) (ring_ground α n)
    subst E
    have heq := tendsto_nhds_unique he (ring_limit ha)
    rw [← zero_iff_bounded ha, ← heq]
    exact ⟨hz, fun hzero => le_of_not_gt fun hlt => (hpos hlt).ne' hzero⟩
  · rintro ⟨a, hlo, hhi, phases⟩
    refine ⟨a, hlo, hhi, fun α ha =>
      ⟨ringE α, densityE α, ring_ground α, ring_limit ha, ?_, ?_⟩⟩
    · exact fun hlt => lt_of_le_of_ne (density_nonneg ha) fun h =>
        hlt.not_ge ((phases α ha).mpr ((zero_iff_bounded ha).mp h.symm))
    · exact fun hge => (zero_iff_bounded ha).mpr ((phases α ha).mp hge)

end

end Theory.KitaevLimit
