import math.SpecialIrrep
import math.WilsonScreens

/-!
# Charges of the adjoint representation

Let ρ be a unitary representation of dimension N ≥ 2 of a compact group G. It acts on the
traceless N × N matrices by conjugation. `adjoint R` is this representation in an orthonormal
basis. Its normalized character is (|tr ρ(g)|² - 1)/(N² - 1) (`adjoint_trace`). For the defining
representation of SU(n) it is the representation of the gluons.

Let the Wilson action use ρ. If some ρ(g) is not a multiple of 1, then the traceless part of one
plaquette is a screen (`adjoint_screen`). So the static potential of two adjoint charges is
bounded and their string tension is zero, at every β > 0 and in every dimension d ≥ 3
(`adjoint_bounded`, `gluon_bounded`). The centre of G may be arbitrary.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCharge Theory.WilsonTension Theory.WilsonRail
open Theory.WilsonPotential Theory.WilsonStrongCoupling
open scoped Matrix
noncomputable section

/-! ## The conjugation of matrices -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- A matrix as a vector. -/
def flat (X : Matrix N N ℂ) : N × N → ℂ := fun p => X p.1 p.2

variable (N) in
/-- An orthonormal basis whose first vector is a multiple of the unit matrix. -/
theorem frame_exists [Nonempty N] : ∃ (o : N × N) (Q : Matrix (N × N) (N × N) ℂ) (c : ℂ),
    c ≠ 0 ∧ Qᴴ * Q = 1 ∧ ∀ p, Q p o = c * flat 1 p := by
  classical
  let o : N × N := Classical.arbitrary _
  let c : ℂ := ((√(Fintype.card N))⁻¹ : ℝ)
  have n0 : (0:ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have c0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr n0))
  let v : EuclideanSpace ℂ (N × N) := WithLp.toLp 2 fun p => c * flat 1 p
  have cc : star c * c = ((Fintype.card N : ℝ)⁻¹ : ℝ) := by
    simp only [c,Complex.star_def,Complex.conj_ofReal]
    rw [← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt n0.le]
  have v1 : inner ℂ v v = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ p : N × N, c * flat 1 p * star (c * flat 1 p) = 1
    have e (p : N × N) : c * flat 1 p * star (c * flat 1 p) =
        (star c * c) * if p.1 = p.2 then 1 else 0 := by
      rw [flat,Matrix.one_apply]
      split_ifs <;> simp [mul_comm]
    simp only [e]
    rw [← Finset.mul_sum,Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,cc]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast n0.ne')
  have on : Orthonormal ℂ (({o} : Set (N × N)).domRestrict fun _ => v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have : i = j := hi.trans hj.symm
    subst this
    simpa using v1
  obtain ⟨b,hb⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨o,Matrix.of fun p q => b q p,c,c0,?_,fun p => ?_⟩
  · ext i j
    have a := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at a
    rw [Matrix.mul_apply,Matrix.one_apply,← a]
    refine Finset.sum_congr rfl fun p _ => ?_
    change star (b i p) * b j p = b j p * star (b i p)
    exact mul_comm _ _
  change b o p = _
  rw [hb o rfl]

variable (N) [Nonempty N]

/-- The index of the unit matrix. -/
def unitIndex : N × N := (frame_exists N).choose

/-- The basis as a unitary matrix. -/
def basisMatrix : Matrix (N × N) (N × N) ℂ := (frame_exists N).choose_spec.choose

theorem basis_unitary : (basisMatrix N)ᴴ * basisMatrix N = 1 :=
  (frame_exists N).choose_spec.choose_spec.choose_spec.2.1

theorem basis_unitary' : basisMatrix N * (basisMatrix N)ᴴ = 1 :=
  mul_eq_one_comm.mp (basis_unitary N)

theorem basis_unit : ∃ c : ℂ, c ≠ 0 ∧ ∀ p, basisMatrix N p (unitIndex N) = c * flat 1 p :=
  ⟨_,(frame_exists N).choose_spec.choose_spec.choose_spec.1,
    (frame_exists N).choose_spec.choose_spec.choose_spec.2.2⟩

/-- The other indices, for the traceless matrices. -/
abbrev Gluon := {p : N × N // p ≠ unitIndex N}

instance [Nontrivial N] : Nonempty (Gluon N) := by
  obtain ⟨p,hp⟩ := exists_ne (unitIndex N)
  exact ⟨⟨p,hp⟩⟩

theorem gluon_card : (Fintype.card (Gluon N) : ℝ) = (Fintype.card N : ℝ)^2 - 1 := by
  have a : Fintype.card (Gluon N) = Fintype.card (N × N) - 1 := Set.card_ne_eq _
  have b : 1 ≤ Fintype.card (N × N) := Fintype.card_pos
  rw [a,Nat.cast_sub b,Fintype.card_prod]
  push_cast
  ring

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

/-- The conjugation X ↦ ρ(g) X ρ(g)* as a matrix. -/
def spin (g : G) : Matrix (N × N) (N × N) ℂ :=
  Matrix.of fun p q => R.ρ g p.1 q.1 * star (R.ρ g p.2 q.2)

theorem spin_flat (g : G) (X : Matrix N N ℂ) :
    spin R g *ᵥ flat X = flat (R.ρ g * X * R.ρ g⁻¹) := by
  funext p
  rw [R.unitary]
  simp only [Matrix.mulVec,dotProduct,spin,Matrix.of_apply,flat,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem spin_mul (g h : G) : spin R (g*h) = spin R g * spin R h := by
  ext p q
  simp only [spin,Matrix.of_apply,Matrix.mul_apply,map_mul,star_sum,Finset.sum_mul_sum,
    Fintype.sum_prod_type,star_mul']
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem spin_one : spin R 1 = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [spin,Matrix.of_apply,map_one,Matrix.one_apply,Prod.mk.injEq]
  by_cases h : a = c <;> by_cases k : b = d <;> simp [h,k]

theorem spin_star (g : G) : (spin R g)ᴴ = spin R g⁻¹ := by
  ext p q
  simp only [spin,Matrix.of_apply,Matrix.conjTranspose_apply,R.unitary,star_mul',star_star]

theorem spin_trace (g : G) : (spin R g).trace = Complex.normSq (R.ρ g).trace := by
  rw [← Complex.mul_conj,Matrix.trace,Matrix.trace,map_sum,Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  rfl

variable [Nonempty N]

/-- The conjugation in the orthonormal basis. -/
def spun (g : G) : Matrix (N × N) (N × N) ℂ := (basisMatrix N)ᴴ * spin R g * basisMatrix N

theorem spun_mul (g h : G) : spun R (g*h) = spun R g * spun R h := by
  have a := basis_unitary' N
  calc spun R (g*h) = (basisMatrix N)ᴴ * spin R g * 1 * (spin R h * basisMatrix N) := by
        rw [spun,spin_mul,Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← a,spun,spun]
        simp only [Matrix.mul_assoc]

theorem spun_one : spun R 1 = 1 := by
  rw [spun,spin_one,Matrix.mul_one,basis_unitary]

theorem spun_star (g : G) : (spun R g)ᴴ = spun R g⁻¹ := by
  rw [spun,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    spin_star,spun,Matrix.mul_assoc]

/-- The unit matrix is fixed. -/
theorem spun_column (g : G) (i : N × N) :
    spun R g i (unitIndex N) = if i = unitIndex N then 1 else 0 := by
  obtain ⟨c,_,hc⟩ := basis_unit N
  have a : (fun p => (spin R g * basisMatrix N) p (unitIndex N)) =
      fun p => basisMatrix N p (unitIndex N) := by
    have b : (fun p => basisMatrix N p (unitIndex N)) = c • flat (1 : Matrix N N ℂ) :=
      funext hc
    have e : (fun p => (spin R g * basisMatrix N) p (unitIndex N)) =
        spin R g *ᵥ fun p => basisMatrix N p (unitIndex N) := rfl
    rw [e,b,Matrix.mulVec_smul,spin_flat,Matrix.mul_one,← map_mul,mul_inv_cancel,map_one]
  have u := congrFun (congrFun (basis_unitary N) i) (unitIndex N)
  rw [Matrix.one_apply] at u
  rw [← u,spun,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ => congrArg _ (congrFun a p)

theorem spun_row (g : G) (i : N × N) :
    spun R g (unitIndex N) i = if i = unitIndex N then 1 else 0 := by
  have a := congrFun (congrFun (spun_star R g⁻¹) (unitIndex N)) i
  rw [Matrix.conjTranspose_apply,spun_column,inv_inv] at a
  rw [← a]
  split_ifs <;> simp

/-- **The adjoint representation** of R: the conjugation of the traceless matrices. -/
def adjoint [IsTopologicalGroup G] : Colour G (Gluon N) where
  ρ :=
    { toFun := fun g => (spun R g).submatrix Subtype.val Subtype.val
      map_one' := by
        rw [spun_one]
        exact Matrix.submatrix_one _ Subtype.val_injective
      map_mul' := fun g h => by
        ext i j
        rw [spun_mul,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply,
          Fintype.sum_eq_add_sum_subtype_ne _ (unitIndex N),spun_column,ite_eq_right i.2,zero_mul,
          zero_add]
        rfl }
  cont := by
    have c : Continuous (spin R) := by
      refine continuous_matrix fun p q => ?_
      have e (i j : N) : Continuous fun g => R.ρ g i j := R.cont.matrix_elem i j
      exact (e _ _).mul (e _ _).star
    exact ((continuous_const.matrix_mul c).matrix_mul continuous_const).matrix_submatrix _ _
  unitary g := by
    change (spun R g⁻¹).submatrix _ _ = ((spun R g).submatrix _ _)ᴴ
    rw [← spun_star,Matrix.conjTranspose_submatrix]

theorem adjoint_apply [IsTopologicalGroup G] (g : G) (i j : Gluon N) :
    (adjoint R).ρ g i j = spun R g i.1 j.1 := rfl

/-- The normalized character of the adjoint representation. -/
theorem adjoint_trace [IsTopologicalGroup G] (g : G) :
    (adjoint R).trace g = (Complex.normSq (R.ρ g).trace - 1) / ((Fintype.card N : ℝ)^2 - 1) := by
  rw [Colour.trace,gluon_card]
  congr 1
  have a : (spun R g).trace = Complex.normSq (R.ρ g).trace := by
    rw [spun,Matrix.trace_mul_comm,← Matrix.mul_assoc,basis_unitary',Matrix.one_mul,spin_trace]
  have b : (spun R g).trace = 1 + ((adjoint R).ρ g).trace := by
    rw [Matrix.trace,Fintype.sum_eq_add_sum_subtype_ne _ (unitIndex N),Matrix.diag_apply,
      spun_column,ite_eq_left rfl]
    rfl
  rw [b] at a
  have c := congrArg Complex.re a
  rw [Complex.add_re,Complex.one_re,Complex.ofReal_re] at c
  linarith only [c]

/-! ## The screen -/

/-- The traceless part of ρ(g), as a matrix with equal columns. -/
def tint (g : G) : Matrix (Gluon N) (Gluon N) ℂ :=
  Matrix.of fun i _ => ((basisMatrix N)ᴴ *ᵥ flat (R.ρ g)) i.1

theorem tint_turn [IsTopologicalGroup G] (h g : G) :
    tint R (h*g*h⁻¹) = (adjoint R).ρ h * tint R g := by
  have a : (basisMatrix N)ᴴ *ᵥ flat (R.ρ (h*g*h⁻¹)) =
      spun R h *ᵥ ((basisMatrix N)ᴴ *ᵥ flat (R.ρ g)) := by
    rw [map_mul,map_mul,← spin_flat,spun,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      Matrix.mul_assoc _ _ (basisMatrix N)ᴴ,basis_unitary',Matrix.mul_one]
  ext i j
  change ((basisMatrix N)ᴴ *ᵥ flat (R.ρ (h*g*h⁻¹))) i.1 = _
  rw [a,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Fintype.sum_eq_add_sum_subtype_ne _ (unitIndex N),spun_column,ite_eq_right i.2,zero_mul,zero_add]
  rfl

theorem tint_live [Nontrivial N] {g : G} (hg : ∀ c : ℂ, R.ρ g ≠ c • 1) : tint R g ≠ 0 := by
  intro z
  obtain ⟨j⟩ : Nonempty (Gluon N) := inferInstance
  obtain ⟨c,_,hc⟩ := basis_unit N
  set w := (basisMatrix N)ᴴ *ᵥ flat (R.ρ g) with hw
  have a (i : N × N) (hi : i ≠ unitIndex N) : w i = 0 := congrFun (congrFun z ⟨i,hi⟩) j
  have b : flat (R.ρ g) = basisMatrix N *ᵥ w := by
    rw [hw,Matrix.mulVec_mulVec,basis_unitary',Matrix.one_mulVec]
  refine hg (c * w (unitIndex N)) (Matrix.ext fun i k => ?_)
  have e := congrFun b (i,k)
  rw [Matrix.mulVec,dotProduct,Fintype.sum_eq_single (unitIndex N) fun p hp => by
    rw [a p hp,mul_zero],hc] at e
  change R.ρ g i k = _ at e
  rw [e,Matrix.smul_apply,smul_eq_mul]
  change c * (1 : Matrix N N ℂ) i k * w (unitIndex N) = _
  ring

variable [Extra] [IsTopologicalGroup G] [Nontrivial N]

/-- **The traceless part of a plaquette screens an adjoint charge.** -/
theorem adjoint_screen {g : G} (hg : ∀ c : ℂ, R.ρ g ≠ c • 1) :
    Screen R (adjoint R) rim fun x => tint R ((grid unit).face corner x) := by
  refine Screen.plaquette (α := tint R) ?_ (fun x y h => ?_) (tint_turn R) (tint_live R hg)
  · refine continuous_matrix fun i j => ?_
    refine continuous_finsetSum _ fun p _ => continuous_const.mul ?_
    exact R.cont.matrix_elem p.1 p.2
  rw [tint,tint,h]

variable [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {R} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)}

omit [Nontrivial N] [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
/-- The mean loop of the adjoint representation in terms of the loops of ρ. -/
theorem adjoint_mean (h : Limit R ν β P) (r T : ℕ) : mean (adjoint R) P r T =
    (∫ x, Complex.normSq (R.ρ (loop 0 1 0 r T x)).trace ∂P - 1) /
      ((Fintype.card N : ℝ)^2 - 1) := by
  have hp := h.prob
  have c : Continuous fun x : Cell → G => Complex.normSq (R.ρ (loop 0 1 0 r T x)).trace :=
    Complex.continuous_normSq.comp ((R.cont.comp (loop_cont 0 1 0 r T)).matrix_trace)
  simp only [mean,adjoint_trace]
  rw [integral_div,integral_sub (cont_int c) (integrable_const _),integral_const,probReal_univ,
    one_smul]

/-- **Adjoint charges are not confined, at any β > 0.** The action uses any unitary
representation ρ with a value which is not a multiple of 1. -/
theorem adjoint_bounded (h : Limit R ν β P) (hb : 0 < β) {g : G} (hg : ∀ c : ℂ, R.ρ g ≠ c • 1) :
    (∀ r T, 0 < mean (adjoint R) P r T) ∧
      (∀ r, Tendsto (fun T : ℕ => -Real.log (mean (adjoint R) P r T) / T) atTop
        (𝓝 (potential (adjoint R) P r))) ∧
      (∃ C : ℝ, ∀ r, potential (adjoint R) P r ≤ C) ∧ tension (adjoint R) P = 0 :=
  have s := adjoint_screen R hg
  ⟨s.loops_pos h hb,s.tendsto h hb,s.bounded h hb,s.tension_zero h hb⟩

end

/-! ## SU(n) -/

section
open Theory.SpecialColour
variable [Extra] {n : ℕ} [NeZero n] [Nontrivial (Fin n)] {β : ℝ} {P : Measure (Cell → SU n)}

omit [Extra] [NeZero n] in
/-- For n ≥ 2 some matrix of SU(n) is not a multiple of 1. -/
theorem special_twist : ∃ g : SU n, ∀ c : ℂ, (defining n).ρ g ≠ c • 1 := by
  obtain ⟨i,j,h⟩ := exists_pair_ne (Fin n)
  refine ⟨signedSwap i j h,fun c k => ?_⟩
  have a := congrFun (congrFun k i) j
  change standard n (signedSwap i j h) i j = _ at a
  rw [signed_entry h,Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero] at a
  norm_num at a

/-- **Adjoint charges of SU(n) are not confined, at any β > 0**, for n ≥ 2 and d ≥ 3. The action
uses the defining representation. -/
theorem gluon_bounded (h : Limit (defining n) (haar n) β P) (hb : 0 < β) :
    (∀ r T, 0 < mean (adjoint (defining n)) P r T) ∧
      (∀ r, Tendsto (fun T : ℕ => -Real.log (mean (adjoint (defining n)) P r T) / T) atTop
        (𝓝 (potential (adjoint (defining n)) P r))) ∧
      (∃ C : ℝ, ∀ r, potential (adjoint (defining n)) P r ≤ C) ∧
        tension (adjoint (defining n)) P = 0 :=
  have ⟨_,hg⟩ := special_twist (n := n)
  adjoint_bounded h hb hg

end

end
end Theory.WilsonScreening
