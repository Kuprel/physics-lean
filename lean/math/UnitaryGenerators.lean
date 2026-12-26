import math.WilsonGenerators
import math.WilsonStrongCoupling

/-!
# Generators of the unitary and special unitary groups

For i, j < n let A_ij = (E_ij - E_ji)/2 and B_ij = i(E_ij + E_ji)/2, with the matrix units E_ij.
These 2n² skew matrices obey ∑ X* X = n and Parseval's identity on the skew matrices. So their
exponentials are generators of U(n) with the Casimir sum n (`unitary`). Without the diagonal
matrices B_ii all of them have trace zero, and they are generators of SU(n) with the Casimir sum
n - 1 (`special`).
-/

set_option autoImplicit false

namespace Theory.UnitaryGenerators
open Matrix MeasureTheory Theory.WilsonTransfer Theory.WilsonFrobenius Theory.WilsonGenerators
open Theory.SpecialColour (SU)
open Finset hiding univ
open Set (univ)
open scoped Matrix.Norms.Frobenius InnerProductSpace
noncomputable section

variable {n : ℕ}

/-- The real skew matrices. -/
def rotor (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ := single i j (1/2) - single j i (1/2)

/-- The imaginary skew matrices. -/
def phase (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  single i j (Complex.I/2) + single j i (Complex.I/2)

theorem star_phase : star (Complex.I/2) = -(Complex.I/2) := by
  rw [Complex.star_def,map_div₀,Complex.conj_I,map_ofNat,neg_div]

theorem rotor_skew (i j : Fin n) : (rotor i j)ᴴ = -rotor i j := by
  rw [rotor,conjTranspose_sub,conjTranspose_single,conjTranspose_single,neg_sub]
  simp

theorem phase_skew (i j : Fin n) : (phase i j)ᴴ = -phase i j := by
  rw [phase,conjTranspose_add,conjTranspose_single,conjTranspose_single,star_phase,neg_add,
    add_comm,single_neg,single_neg]

/-- The squares of the two matrices of one pair. -/
theorem pair_square (i j : Fin n) : (rotor i j)ᴴ * rotor i j + (phase i j)ᴴ * phase i j =
    single i i (1/2) + single j j (1/2) := by
  have q : -(Complex.I/2) * (Complex.I/2) = 1/4 := by
    linear_combination (-1/4 : ℂ) * Complex.I_sq
  have s : star (1/2 : ℂ) = 1/2 := by simp
  have t (k : Fin n) : single k k (1/2 : ℂ) =
      single k k ((1/2 : ℂ) * (1/2)) + single k k (-(Complex.I/2) * (Complex.I/2)) := by
    rw [← single_add,q]
    exact congrArg (single k k) (by norm_num)
  rw [rotor,phase,conjTranspose_sub,conjTranspose_add,conjTranspose_single,conjTranspose_single,
    conjTranspose_single,conjTranspose_single,s,star_phase]
  by_cases h : i = j
  · subst h
    simp only [sub_self,mul_zero,zero_add,mul_add,add_mul,single_mul_single_same,← single_add]
    exact congrArg (single i i) (by linear_combination (4:ℂ) * q)
  simp only [mul_sub,sub_mul,mul_add,add_mul,single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h,single_mul_single_of_ne _ _ _ _ (Ne.symm h),sub_zero,
    zero_sub,add_zero,zero_add]
  rw [t i,t j]
  abel

theorem inner_single (i j : Fin n) (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ⟪single i j c,M⟫_ℝ = (star c * M i j).re := by
  rw [inner_def,conjTranspose_single,trace_single_mul,smul_eq_mul]

/-- Bessel's inequality for one pair. -/
theorem pair_bessel (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ⟪rotor i j,M⟫_ℝ^2 + ⟪phase i j,M⟫_ℝ^2 ≤ (‖M i j‖^2 + ‖M j i‖^2)/2 := by
  have s : star (1/2 : ℂ) = 1/2 := by simp
  have a : ⟪rotor i j,M⟫_ℝ = ((M i j).re - (M j i).re)/2 := by
    rw [rotor,inner_sub_left,inner_single,inner_single,s]
    simp [Complex.mul_re]
    ring
  have b : ⟪phase i j,M⟫_ℝ = ((M i j).im + (M j i).im)/2 := by
    rw [phase,inner_add_left,inner_single,inner_single,star_phase]
    simp [Complex.mul_re]
    ring
  rw [a,b,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply]
  nlinarith only [sq_nonneg ((M i j).re + (M j i).re),sq_nonneg ((M i j).im - (M j i).im)]

theorem sum_diagonal : ∑ i : Fin n, single i i (1:ℂ) = 1 := by
  ext a b
  rw [Matrix.sum_apply,Matrix.one_apply]
  simp only [single_apply]
  by_cases h : a = b
  · subst h
    simp
  rw [ite_eq_right h]
  exact sum_eq_zero fun i _ => ite_eq_right fun k => h (k.1.symm.trans k.2)

/-- The sum of the squares over all pairs. -/
theorem all_squares : ∑ i : Fin n, ∑ j : Fin n, (single i i (1/2 : ℂ) + single j j (1/2 : ℂ)) =
    (n:ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have h : ∑ i : Fin n, single i i (1/2 : ℂ) = (1/2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← sum_diagonal,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_single]
    congr 1
    simp
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,← smul_sum,h]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← add_smul]
  congr 1
  ring

/-- Bessel's inequality for all pairs. -/
theorem all_bessel (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin n, ∑ j : Fin n, (‖M i j‖^2 + ‖M j i‖^2)/2 = ‖M‖^2 := by
  have a := frobenius_sq M
  have b : ∑ i, ∑ j, ‖M j i‖^2 = ‖M‖^2 := by rw [sum_comm,a]
  simp only [← sum_div,sum_add_distrib]
  rw [b,← a]
  ring

/-- A direction: a pair of indices and one of the two kinds. -/
abbrev Direction (n : ℕ) := Fin n × Fin n × Bool

/-- The skew matrix of a direction. -/
def velocity (k : Direction n) : Matrix (Fin n) (Fin n) ℂ :=
  if k.2.2 then phase k.1 k.2.1 else rotor k.1 k.2.1

theorem velocity_skew (k : Direction n) : (velocity k)ᴴ = -velocity k := by
  unfold velocity
  split_ifs
  · exact phase_skew _ _
  exact rotor_skew _ _

theorem sum_directions {E : Type} [AddCommMonoid E] (f : Direction n → E) :
    ∑ k, f k = ∑ i, ∑ j, (f (i,j,false) + f (i,j,true)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,add_comm]

/-! ## Exponentials -/

theorem exp_unitary {X : Matrix (Fin n) (Fin n) ℂ} (h : Xᴴ = -X) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ unitaryGroup (Fin n) ℂ := by
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr ?_)
  rw [star_eq_conjTranspose,conjTranspose_smul,h,star_trivial,smul_neg]

theorem exp_sum (X : Matrix (Fin n) (Fin n) ℂ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)

/-- When a sign change turns X into -X, the exponentials of X have determinant one. -/
theorem exp_det {X D : Matrix (Fin n) (Fin n) ℂ} (hD : D * D = 1) (h : D * X * D = -X) (t : ℝ) :
    (NormedSpace.exp (t • X)).det = 1 := by
  have inv : D⁻¹ = D := Matrix.inv_eq_left_inv hD
  have u : IsUnit D := IsUnit.of_mul_eq_one D hD
  have half (s : ℝ) : (NormedSpace.exp (s • X)).det * (NormedSpace.exp (s • X)).det = 1 := by
    have a : D * (s • X) * D⁻¹ = (-s) • X := by
      rw [inv,mul_smul_comm,smul_mul_assoc,h,smul_neg,neg_smul]
    have b := Matrix.exp_conj D (s • X) u
    rw [a] at b
    have c := congrArg Matrix.det b
    rw [Matrix.det_conj u] at c
    nth_rw 1 [← c]
    rw [← det_mul,← exp_sum,neg_add_cancel,zero_smul,NormedSpace.exp_zero,det_one]
  have e : t = t/2 + t/2 := by ring
  rw [e,exp_sum,det_mul,half]

/-- The sign change of one coordinate. -/
def flipSign (i : Fin n) : Matrix (Fin n) (Fin n) ℂ := diagonal fun k => if k = i then -1 else 1

theorem flip_square (i : Fin n) : flipSign i * flipSign i = 1 := by
  rw [flipSign,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext k
  split_ifs <;> norm_num

theorem flip_row {i j : Fin n} (h : i ≠ j) (c : ℂ) :
    flipSign i * single i j c * flipSign i = -single i j c := by
  ext a b
  rw [flipSign,mul_diagonal,diagonal_mul,Matrix.neg_apply,single_apply]
  by_cases k : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := k
    rw [ite_eq_left rfl,ite_eq_right h.symm]
    simp
  rw [ite_eq_right k]
  simp

theorem flip_column {i j : Fin n} (h : i ≠ j) (c : ℂ) :
    flipSign i * single j i c * flipSign i = -single j i c := by
  ext a b
  rw [flipSign,mul_diagonal,diagonal_mul,Matrix.neg_apply,single_apply]
  by_cases k : j = a ∧ i = b
  · obtain ⟨rfl,rfl⟩ := k
    rw [ite_eq_left rfl,ite_eq_right h.symm]
    simp
  rw [ite_eq_right k]
  simp

theorem flip_velocity {k : Direction n} (h : k.1 ≠ k.2.1) :
    flipSign k.1 * velocity k * flipSign k.1 = -velocity k := by
  unfold velocity
  split_ifs
  · rw [phase,mul_add,add_mul,flip_row h,flip_column h,neg_add]
  rw [rotor,mul_sub,sub_mul,flip_row h,flip_column h]
  abel

/-- The derivative of an exponential at time zero. -/
theorem exp_deriv (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rwa [zero_smul,NormedSpace.exp_zero,one_mul] at h

/-! ## SU(n) -/

/-- The directions of SU(n). The diagonal ones are set to zero. -/
def offdiagonal (k : Direction n) : Matrix (Fin n) (Fin n) ℂ :=
  if k.1 = k.2.1 then 0 else velocity k

theorem offdiagonal_det (k : Direction n) (t : ℝ) :
    (NormedSpace.exp (t • offdiagonal k)).det = 1 := by
  unfold offdiagonal
  split_ifs with h
  · rw [smul_zero,NormedSpace.exp_zero,det_one]
  exact exp_det (flip_square k.1) (flip_velocity h) t

theorem offdiagonal_skew (k : Direction n) : (offdiagonal k)ᴴ = -offdiagonal k := by
  unfold offdiagonal
  split_ifs
  · simp
  exact velocity_skew k

/-- **Generators of SU(n)** with the Casimir sum n - 1. -/
def special (n : ℕ) :
    Generators (Theory.WilsonStrongCoupling.defining n) (Direction n) ((n:ℝ) - 1) where
  flow k t := ⟨NormedSpace.exp (t • offdiagonal k),mem_specialUnitaryGroup_iff.mpr
    ⟨exp_unitary (offdiagonal_skew k) t,offdiagonal_det k t⟩⟩
  add k s t := Subtype.ext (exp_sum _ _ _)
  X := offdiagonal
  skew := offdiagonal_skew
  deriv k := exp_deriv _
  casimir := by
    rw [sum_directions]
    have e (i j : Fin n) : (offdiagonal (i,j,false))ᴴ * offdiagonal (i,j,false) +
        (offdiagonal (i,j,true))ᴴ * offdiagonal (i,j,true) =
          (single i i (1/2 : ℂ) + single j j (1/2 : ℂ)) - if i = j then single i i 1 else 0 := by
      by_cases h : i = j
      · subst h
        simp only [offdiagonal,ite_true,conjTranspose_zero,zero_mul,add_zero,← single_add]
        rw [add_halves,sub_self]
      simp only [offdiagonal,ite_eq_right h,sub_zero]
      exact pair_square i j
    simp only [e,sum_sub_distrib,all_squares,sum_ite_eq,Finset.mem_univ,ite_true,sum_diagonal]
    rw [sub_smul,one_smul]
  bessel M := by
    rw [sum_directions,← all_bessel M]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · simp only [offdiagonal,ite_eq_left h,inner_zero_left]
      have a := sq_nonneg ‖M i j‖
      have b := sq_nonneg ‖M j i‖
      linarith only [a,b]
    simp only [offdiagonal,ite_eq_right h]
    exact pair_bessel i j M

/-! ## U(n) -/

/-- The unitary group. -/
abbrev UN (n : ℕ) := ↥(unitaryGroup (Fin n) ℂ)

theorem unitary_compact (n : ℕ) :
    IsCompact (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  refine (isCompact_closedBall (0:ℂ) 1).matrix.of_isClosed_subset isClosed_unitary ?_
  intro M h i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Theory.SpecialColour.entry M h i j

instance compactUN : CompactSpace (UN n) := isCompact_iff_compactSpace.mp (unitary_compact n)

instance secondUN : SecondCountableTopology (UN n) :=
  inferInstanceAs (SecondCountableTopology
    {M : Fin n → Fin n → ℂ // Matrix.of M ∈ unitaryGroup (Fin n) ℂ})

scoped instance measurableUN : MeasurableSpace (UN n) := borel _
scoped instance borelUN : BorelSpace (UN n) := ⟨rfl⟩

/-- The Haar probability on U(n). -/
def unitaryHaar (n : ℕ) : Measure (UN n) :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts (UN n))

instance unitaryHaar_prob : IsProbabilityMeasure (unitaryHaar n) where
  measure_univ := Measure.haarMeasure_self (K₀ :=
    (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts (UN n)))

instance unitaryHaar_invariant : Measure.IsHaarMeasure (unitaryHaar n) := by
  unfold unitaryHaar
  infer_instance

/-- The defining representation of U(n). -/
def unitaryColour (n : ℕ) : Colour (UN n) (Fin n) where
  ρ := (unitaryGroup (Fin n) ℂ).subtype
  cont := continuous_subtypeVal
  unitary _ := rfl

/-- **Generators of U(n)** with the Casimir sum n. -/
def unitary (n : ℕ) : Generators (unitaryColour n) (Direction n) (n:ℝ) where
  flow k t := ⟨NormedSpace.exp (t • velocity k),exp_unitary (velocity_skew k) t⟩
  add k s t := Subtype.ext (exp_sum _ _ _)
  X := velocity
  skew := velocity_skew
  deriv k := exp_deriv _
  casimir := by
    rw [sum_directions]
    have e (i j : Fin n) : (velocity (i,j,false))ᴴ * velocity (i,j,false) +
        (velocity (i,j,true))ᴴ * velocity (i,j,true) =
          single i i (1/2 : ℂ) + single j j (1/2 : ℂ) := pair_square i j
    simp only [e,all_squares]
  bessel M := by
    rw [sum_directions,← all_bessel M]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair_bessel i j M

end
end Theory.UnitaryGenerators
