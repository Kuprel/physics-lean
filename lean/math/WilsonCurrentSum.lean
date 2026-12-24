import math.WilsonLevels

/-!
# Sums along an axis

Let u and v be unitary functions and m a matrix function of the links in the slab 0 ≤ x_a ≤ 1. The
reflection of the slab maps u and v to their inverses and m to -u*mv. Then the sum

  S_T = ∑_{t<T} u_[0,t] m_t v_[0,t]*

over the translates along the axis a grows only like the root of T: its norm in L^q is at most
C q √T times the norm of m in L^(4q) (`Limit.odd_sum`). The constant depends only on the size of the
matrices.

For the proof η ↦ u*ηv is regarded as an isometry of the space of matrices (`conj`). Then S_T is a
walk in this space (`total_walk`), and the bound is `WilsonLevels.walk_bound`.
-/

set_option autoImplicit false

namespace Theory.WilsonCurrentSum
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonCarrier Theory.WilsonFrobenius
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [Fintype N] [DecidableEq N]

/-- The product of the first t translates of u along the axis a. -/
def rise (a : Axis) (u : (Cell → G) → Uni N) : ℕ → (Cell → G) → Uni N
  | 0, _ => 1
  | t+1, x => rise a u t x * u (shift (t • unit a) x)

/-- The sum of the transported currents. -/
def total (a : Axis) (u v : (Cell → G) → Uni N) (m : (Cell → G) → Matrix N N ℂ) (T : ℕ)
    (x : Cell → G) : Matrix N N ℂ :=
  ∑ t ∈ range T, (rise a u t x : Matrix N N ℂ) * m (shift (t • unit a) x) *
    (rise a v t x : Matrix N N ℂ)ᴴ

variable [TopologicalSpace G]

/-- An odd current with its two transports. -/
structure Odd (a : Axis) (u v : (Cell → G) → Uni N) (m : (Cell → G) → Matrix N N ℂ) : Prop where
  contu : Continuous u
  contv : Continuous v
  contm : Continuous m
  slabu : Needs (InSlab a 1) u
  slabv : Needs (InSlab a 1) v
  slabm : Needs (InSlab a 1) m
  turnu : ∀ x, u (turnSlab a 1 x) = (u x)⁻¹
  turnv : ∀ x, v (turnSlab a 1 x) = (v x)⁻¹
  turnm : ∀ x, m (turnSlab a 1 x) = -((u x : Matrix N N ℂ)ᴴ * m x * (v x : Matrix N N ℂ))

end

/-! ## The transport as an isometry -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- The isometry η ↦ u*ηv of the space of matrices. -/
def conj (u v : Uni N) : Matrix N N ℂ ≃ₗᵢ[ℝ] Matrix N N ℂ where
  toFun η := (u : Matrix N N ℂ)ᴴ * η * (v : Matrix N N ℂ)
  invFun η := (u : Matrix N N ℂ) * η * (v : Matrix N N ℂ)ᴴ
  left_inv η := by
    calc _ = ((u : Matrix N N ℂ) * (u : Matrix N N ℂ)ᴴ) * η *
          ((v : Matrix N N ℂ) * (v : Matrix N N ℂ)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = η := by rw [coe_mul_star,coe_mul_star,Matrix.one_mul,Matrix.mul_one]
  right_inv η := by
    calc _ = ((u : Matrix N N ℂ)ᴴ * (u : Matrix N N ℂ)) * η *
          ((v : Matrix N N ℂ)ᴴ * (v : Matrix N N ℂ)) := by simp only [Matrix.mul_assoc]
      _ = η := by rw [star_mul_coe,star_mul_coe,Matrix.one_mul,Matrix.mul_one]
  map_add' η ζ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t η := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl
  norm_map' η := (norm_mul_uni v _).trans (norm_star_mul u η)

theorem conj_apply (u v : Uni N) (η : Matrix N N ℂ) :
    conj u v η = (u : Matrix N N ℂ)ᴴ * η * (v : Matrix N N ℂ) := rfl

theorem conj_symm (u v : Uni N) (η : Matrix N N ℂ) :
    (conj u v).symm η = (u : Matrix N N ℂ) * η * (v : Matrix N N ℂ)ᴴ := rfl

theorem conj_inv (u v : Uni N) : conj u⁻¹ v⁻¹ = (conj u v).symm := by
  ext1 η
  rw [conj_apply,conj_symm,WilsonCayley.coe_inv,WilsonCayley.coe_inv,
    Matrix.conjTranspose_conjTranspose]

variable [Extra] {G : Type} [Group G] {a : Axis} {u v : (Cell → G) → Uni N}
  {m : (Cell → G) → Matrix N N ℂ}

omit [Group G] in
theorem rise_first (t : ℕ) (x : Cell → G) :
    rise a u (t+1) x = u x * rise a u t (shift (unit a) x) := by
  induction t with
  | zero => rw [rise,rise,rise,zero_smul,shift_none,one_mul,mul_one]
  | succ t ih => rw [rise,ih,rise,shift_succ,mul_assoc]

omit [Group G] in
/-- The sum of the transported currents is a walk. -/
theorem total_walk (T : ℕ) (x : Cell → G) :
    total a u v m T x = walk a (fun x => conj (u x) (v x)) m T x := by
  induction T generalizing x with
  | zero => rfl
  | succ T ih =>
    rw [walk,← ih,conj_symm,total,sum_range_succ',add_comm]
    congr 1
    · rw [rise,rise,zero_smul,shift_none,Submonoid.coe_one,Matrix.conjTranspose_one,
        Matrix.one_mul,Matrix.mul_one]
    · rw [total,Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [rise_first,rise_first,shift_succ,Submonoid.coe_mul,Submonoid.coe_mul,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

theorem Odd.cocycle [TopologicalSpace G] (o : Odd a u v m) :
    Cocycle a (fun x => conj (u x) (v x)) m where
  contA := by
    have cu : Continuous fun p : (Cell → G) × Matrix N N ℂ => (u p.1 : Matrix N N ℂ) :=
      continuous_subtype_val.comp (o.contu.comp continuous_fst)
    have cv : Continuous fun p : (Cell → G) × Matrix N N ℂ => (v p.1 : Matrix N N ℂ) :=
      continuous_subtype_val.comp (o.contv.comp continuous_fst)
    exact (cu.matrix_conjTranspose.mul continuous_snd).mul cv
  contm := o.contm
  slabA := needs_two o.slabu o.slabv conj
  slabm := o.slabm
  turnA x := by rw [o.turnu,o.turnv,conj_inv]
  turnm x := o.turnm x

end

section
variable [Extra]

/-- **The norm of a sum along an axis.** -/
theorem _root_.Theory.WilsonVacuum.Limit.odd_sum (N : Type) [Fintype N] [DecidableEq N] :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → ∀ {a : Axis} {u v : (Cell → G) → Uni N}
      {m : (Cell → G) → Matrix N N ℂ}, Odd a u v m → ∀ {q : ℕ}, 2 ≤ q → ∀ {δ : ℝ},
      Small P (4*q) m δ → ∀ T : ℕ, Small P q (total a u v m T) (C * q * √T * δ) := by
  refine ⟨16 * WilsonLevels.rate (Module.finrank ℝ (Matrix N N ℂ)),mul_pos (by norm_num)
    (lt_of_lt_of_le (by norm_num) (WilsonLevels.rate_large _)),?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h a u v m o q hq δ small T
  exact (WilsonLevels.walk_bound h o.cocycle hq small T).of_eq (total_walk T)

end

end
end Theory.WilsonCurrentSum
