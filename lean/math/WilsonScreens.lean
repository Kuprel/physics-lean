import math.WilsonScreening

/-!
# Examples of screens

The gluon field can screen a static charge if there is a continuous function α of the group which
transforms like the charge under conjugation, α(h g h⁻¹) = S(h) α(g), and is not zero everywhere.
Then α of one plaquette is a screen (`Screen.plaquette`).

The example here is the defining representation of SO(3). There α is the rotation vector, the
antisymmetric part of g. So the static potential is bounded at every β > 0 and in every dimension
d ≥ 3 (`rotation_bounded`). The centre of SO(3) is trivial. The adjoint representation is in
`math.WilsonAdjoint`.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCharge Theory.WilsonTension Theory.WilsonRail
open Theory.WilsonPotential
open scoped Matrix
noncomputable section

/-! ## One plaquette -/

section
variable [Extra]

theorem one_lt_two : (1 : Axis) < 2 := by
  rw [Fin.lt_def]
  change 1 % (Extra.D+3) < 2 % (Extra.D+3)
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  norm_num

/-- The spatial plaquette at the origin with the axes 1 and 2. -/
def corner : (Axis → ℤ) × Plane := (0,⟨(1,2),one_lt_two⟩)

/-- Its four links. -/
def rim : Finset Cell := (grid unit).links corner

theorem rim_base : ∀ e ∈ rim, e.1 0 = 0 ∧ e.2 ≠ 0 ∧ 0 ≤ e.1 1 := by
  intro e he
  have a1 : (1 : Axis) ≠ 0 := axis10
  have a2 : (2 : Axis) ≠ 0 := axis20
  have a3 : (2 : Axis) ≠ 1 := axis21
  simp only [rim,Sides.links,grid,corner,Finset.mem_insert,Finset.mem_singleton,zero_add] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [unit,a1,a2,a1.symm,a2.symm,a3.symm]

variable {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] {R : Colour G N} {S : Colour G I}

/-- **A function of the group which transforms like the charge gives a screen.** -/
theorem Screen.plaquette {α : G → Matrix I I ℂ} (cα : Continuous α)
    (fiber : ∀ x y, R.ρ x = R.ρ y → α x = α y) (turn : ∀ h g, α (h*g*h⁻¹) = S.ρ h * α g) {g : G}
    (live : α g ≠ 0) : Screen R S rim fun x => α ((grid unit).face corner x) where
  thru := by
    refine ⟨cα.comp ?_,fun x y h => fiber _ _ ?_⟩
    · unfold Sides.face
      fun_prop
    unfold Sides.face
    simp only [map_mul]
    rw [h _ (by simp [rim,Sides.links]),h ((grid unit).b corner) (by simp [rim,Sides.links]),
      rho_inv R (h ((grid unit).c corner) (by simp [rim,Sides.links])),
      rho_inv R (h ((grid unit).d corner) (by simp [rim,Sides.links]))]
  base := rim_base
  gauge := fun h x => by
    rw [face_regauge,turn]
    rfl
  live := by
    refine ⟨fun e => if e = (0,1) then g else 1,?_⟩
    have a3 : (2 : Axis) ≠ 1 := axis21
    have u : (unit 2 : Axis → ℤ) ≠ 0 := fun k => by
      have := congrFun k 2
      simp [unit] at this
    have e : (grid unit).face corner (fun e : Cell => if e = (0,1) then g else 1) = g := by
      simp [Sides.face,grid,corner,a3,u]
    rwa [e]

end

/-! ## SO(3) -/

section
open Matrix

/-- The rotations of three dimensions. -/
abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

theorem rotation_orth (g : SO3) : g.val * g.valᵀ = 1 := by
  have a := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
  exact (Matrix.mem_orthogonalGroup_iff _ _).mp a

theorem rotation_det (g : SO3) : g.val.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2

theorem rotation_entry (g : SO3) (i j : Fin 3) : ‖g.val i j‖ ≤ 1 := by
  have a := congrFun (congrFun (rotation_orth g) i) i
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at a
  have b : g.val i j * g.val i j ≤ ∑ k, g.val i k * g.val i k :=
    Finset.single_le_sum (f := fun k => g.val i k * g.val i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [a] at b
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.mpr b

instance : CompactSpace SO3 := by
  refine isCompact_iff_compactSpace.mp ((isCompact_closedBall (0:ℝ) 1).matrix.of_isClosed_subset
    ?_ fun M h i j => ?_)
  · have a : (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        {M | M * Mᵀ = 1} ∩ {M | M.det = 1} := by
      ext M
      exact Matrix.mem_specialOrthogonalGroup_iff.trans
        (and_congr_left fun _ => Matrix.mem_orthogonalGroup_iff _ _)
    rw [a]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact rotation_entry ⟨M,h⟩ i j

instance : IsTopologicalGroup SO3 where
  continuous_mul := continuous_mul
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

instance : SecondCountableTopology SO3 :=
  inferInstanceAs (SecondCountableTopology
    {M : Fin 3 → Fin 3 → ℝ // Matrix.of M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ})

/-- The defining representation of SO(3), on ℂ³. -/
def rotation : Colour SO3 (Fin 3) where
  ρ := (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* _).toMonoidHom.comp
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ).subtype
  cont := continuous_subtype_val.matrix_map Complex.continuous_ofReal
  unitary g := by
    ext i j
    change ((g.val)ᵀ i j : ℂ) = star ((g.val j i : ℝ) : ℂ)
    simp

theorem rotation_apply (g : SO3) (i j : Fin 3) : rotation.ρ g i j = (g.val i j : ℂ) := rfl

/-- The rotation vector: the antisymmetric part of a matrix. -/
def swirl (m : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![m 1 2 - m 2 1,m 2 0 - m 0 2,m 0 1 - m 1 0]

/-- The cofactors of a rotation are its entries. -/
theorem rotation_cofactor (h : SO3) : Matrix.adjugate h.val = h.valᵀ := by
  have a := Matrix.mul_adjugate h.val
  rw [rotation_det,one_smul] at a
  have b : h.valᵀ * h.val = 1 := mul_eq_one_comm.mp (rotation_orth h)
  calc Matrix.adjugate h.val = h.valᵀ * h.val * Matrix.adjugate h.val := by rw [b,Matrix.one_mul]
    _ = h.valᵀ := by rw [Matrix.mul_assoc,a,Matrix.mul_one]

/-- The rotation vector is a vector. -/
theorem swirl_turn (h : SO3) (m : Matrix (Fin 3) (Fin 3) ℝ) :
    swirl (h.val * m * h.valᵀ) = h.val *ᵥ swirl m := by
  have c := rotation_cofactor h
  rw [Matrix.adjugate_fin_three] at c
  have e (i j : Fin 3) := congrFun (congrFun c i) j
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  simp only [Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Matrix.cons_val_fin_one,Matrix.transpose_apply]
    at e00 e01 e02 e10 e11 e12 e20 e21 e22
  funext i
  fin_cases i
  · simp [swirl,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    linear_combination (m 1 2 - m 2 1) * e00 + (m 2 0 - m 0 2) * e10 + (m 0 1 - m 1 0) * e20
  · simp [swirl,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    linear_combination (m 1 2 - m 2 1) * e01 + (m 2 0 - m 0 2) * e11 + (m 0 1 - m 1 0) * e21
  · simp [swirl,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    linear_combination (m 1 2 - m 2 1) * e02 + (m 2 0 - m 0 2) * e12 + (m 0 1 - m 1 0) * e22

/-- The quarter turn around the third axis. -/
def quarter : SO3 := ⟨!![0,-1,0;1,0,0;0,0,1],Matrix.mem_specialOrthogonalGroup_iff.mpr
  ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]),
    by simp [Matrix.det_fin_three]⟩⟩

/-- The rotation vector as a matrix with equal columns. -/
def vane (g : SO3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i _ => (swirl g.val i : ℂ)

variable [Extra]

/-- **The gluons of SO(3) screen a charge of the defining representation.** -/
theorem rotation_screen :
    Screen rotation rotation rim fun x => vane ((grid unit).face corner x) := by
  refine Screen.plaquette (α := vane) ?_ (fun x y h => ?_) (fun h g => ?_) (g := quarter) ?_
  · refine continuous_matrix fun i j => Complex.continuous_ofReal.comp ?_
    have c (i j : Fin 3) : Continuous fun g : SO3 => g.val i j :=
      (continuous_subtype_val : Continuous fun g : SO3 => g.val).matrix_elem i j
    fin_cases i
    · exact (c 1 2).sub (c 2 1)
    · exact (c 2 0).sub (c 0 2)
    exact (c 0 1).sub (c 1 0)
  · have e : x = y := Subtype.ext (Matrix.ext fun i j => by
      have := congrFun (congrFun h i) j
      rwa [rotation_apply,rotation_apply,Complex.ofReal_inj] at this)
    rw [e]
  · have k : (h*g*h⁻¹).val = h.val * g.val * h.valᵀ := rfl
    ext i j
    change (swirl (h*g*h⁻¹).val i : ℂ) = ∑ l, (h.val i l : ℂ) * (swirl g.val l : ℂ)
    rw [k,swirl_turn]
    simp [Matrix.mulVec,dotProduct]
  intro z
  have := congrFun (congrFun z 2) 0
  simp [vane,swirl,quarter] at this
  norm_num at this

variable [MeasurableSpace SO3] [BorelSpace SO3] {ν : Measure SO3} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → SO3)}

/-- **Charges of the defining representation of SO(3) are not confined, at any β > 0.** Their
static potential is bounded and their string tension is zero, in every infinite-volume limit and
in every dimension d ≥ 3. The action uses the same representation. -/
theorem rotation_bounded (h : Limit rotation ν β P) (hb : 0 < β) :
    (∀ r T, 0 < mean rotation P r T) ∧
      (∀ r, Tendsto (fun T : ℕ => -Real.log (mean rotation P r T) / T) atTop
        (𝓝 (potential rotation P r))) ∧
      (∃ C : ℝ, ∀ r, potential rotation P r ≤ C) ∧ tension rotation P = 0 :=
  ⟨rotation_screen.loops_pos h hb,rotation_screen.tendsto h hb,rotation_screen.bounded h hb,
    rotation_screen.tension_zero h hb⟩

end

end
end Theory.WilsonScreening
