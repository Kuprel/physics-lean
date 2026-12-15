import Mathlib
import FromAxioms.Gauge

/-!
# Wigner's construction: a mass and a spin give a particle

Step 7 of the page says what a particle is. It is a family of states that changes of frame
turn into each other, and the family is named by a mass and a spin. This file checks the
construction behind that sentence.

The recipe is Wigner's. Pick one standard momentum `k`, for a particle with mass the momentum
of the particle at rest. Every other allowed momentum `p` is reached from `k` by one chosen
change of frame, the standard boost `L p`. A change of frame `g` sends the momentum `p` to
`g p`, and what is left over,

  `(L (g p))⁻¹ * g * L p`,

leaves `k` alone. For a particle at rest the changes of frame that leave `k` alone are the
rotations of space. So the left-over piece is a rotation. It is called the Wigner rotation,
and it acts on the spin label.

## What is checked

Part 1 is abstract. It needs only a group that acts on a set.

* `wignerElement`: the left-over piece. It leaves the standard point alone.
* `wignerElement_mul`: the rule that makes everything fit together.
* `induced`, `inducedRep`: the action on wave functions. It is a representation of the group.
* `induced_single`: a state with a sharp momentum `x` goes to a state with the sharp momentum
  `g x`, and its inner label is turned by the left-over piece.
* `induced_norm`, `induced_total_weight`: if the inner label keeps its length, so does the
  wave function.

Part 2 is special relativity.

* `lorentzGroup`, `timeKeeping`: the changes of frame form a group. So do the ones that keep
  the direction of time.
* `IsFrame.interval_mulVec`, `IsFrame.forward`: a change of frame keeps the mass shell, and
  one that keeps the direction of time keeps the upper half of it.
* `boost_isFrame`, `boost_rest`: the standard boost is a change of frame and carries the
  particle at rest to the momentum `p`.
* `little_group_iff`: a change of frame leaves a particle at rest alone exactly when it is a
  rotation or a reflection of space. `little_group_proper_iff`: with determinant one it is a
  rotation.
* `wigner_rotation`: the left-over piece is a rotation or a reflection of space.
* `shell_is_one_orbit`: all momenta of one mass are turned into each other by changes of
  frame. They are one family.
* `littleGroupEquiv`: inside the group, the changes of frame that leave the particle at rest
  alone are the same group as the rotations and reflections of space.
* `massiveParticle`, `particle_from_mass_and_spin`: Part 1 applied to the mass shell. Every
  mass `m > 0` and every representation of the rotations give a representation of the changes
  of frame.
* `particle_at_rest_has_spin`: in that representation the particle at rest responds to a
  rotation through the chosen spin.
* `spin_zero_particle`, `vectorSpin`: the cases of spin zero and spin one.
* `integral_shell_invariant`, `integrable_shell_invariant`: the measure `d³p / E` on the mass
  shell is the same in every frame. The proof is the change of variables formula, with the
  Jacobian `E(Λ p) / E(p)` of `shellFlow_jacobian`.
* `massiveParticle_total_probability`, `massiveParticle_integrable_iff`: so the total
  probability `∫ |ψ(p)|² d³p / E` of a wave function is the same in every frame, and it is
  finite in one frame exactly when it is finite in every frame.
* `planeMotion_mul`, `planeMotion_fixes_momentum`: without mass, the rotation about the
  direction of travel and the two sideways shifts of `Gauge.lean` leave the momentum of a
  light ray alone. Together they obey the rule for the moves of a flat plane.

## What is not checked

Wigner's theorem has a second half. It says that every particle arises in this way and that
the families do not break into smaller ones. That half needs the theory of unitary
representations on spaces with infinitely many dimensions. It is cited, not proved here.

Scope and continuations.

* The wave functions here are plain functions on the mass shell. The total probability is
  the integral `∫ |ψ(p)|² d³p / E` (`massiveParticle_total_probability`). The older sum
  `massiveParticle_total_weight` is kept for compatibility. A sum over the uncountably many
  points of the shell is zero for every smooth wave packet, so it says something only about
  wave functions that are nonzero at countably many momenta.
* The representation `U` is built and shown to exist. That it is the only representation
  with these properties is not shown.
* The ordinary group here includes spatial reflections. `SpinAccess.det_boost`
  and `SpinAccess.orientation` show that the standard boost has determinant one
  and the Wigner rotation has the orientation of the given frame change.
* `SpinOrbit` implements the action of SL(2,ℂ) on both shells. `SpinPoincare`
  includes translations, and `SpinParticle` constructs the wavefunctions for
  all integer and half-integer spins on the proper double cover.
* `Helicity.light_ray_little_group` identifies the full ordinary stabilizer.
  `SpinLittle` identifies its proper spinor counterpart. `LightMeasure` proves
  invariance of the probability integral and its convergence criterion on the
  future light cone. Both arguments use `momentum_jacobian` below. Its
  positivity hypotheses apply at every momentum for positive mass and
  at every nonzero momentum for zero mass. The origin is excluded from
  the change of variables in the massless case.
-/

namespace FromAxioms.Wigner

open Matrix

noncomputable section

/-! ## Part 1: the construction for any group that acts on a set -/

section Abstract

variable {G X W : Type*} [Group G] [MulAction G X] [AddCommGroup W] [Module ℂ W]
variable (k : X) (L : X → G) (hL : ∀ x, L x • k = x)

/-- **The left-over piece.** The group element `L x` carries the standard point `k` to `x`.
Go from `k` to `x`, apply `g`, and come back from `g x` to `k`. The round trip leaves `k`
where it was. -/
def wignerElement (g : G) (x : X) : MulAction.stabilizer G k :=
  ⟨(L (g • x))⁻¹ * g * L x, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hL x, inv_smul_eq_iff, hL (g • x)]⟩

/-- The left-over piece, written out. -/
@[simp]
theorem wignerElement_coe (g : G) (x : X) :
    (wignerElement k L hL g x : G) = (L (g • x))⁻¹ * g * L x :=
  rfl

/-- Doing nothing leaves nothing over. -/
theorem wignerElement_one (x : X) : wignerElement k L hL 1 x = 1 := by
  apply Subtype.ext
  simp

/-- **The rule that makes it fit.** The left-over piece of two changes in a row is the
product of the two left-over pieces, the second one taken at the point that the first change
has already reached. -/
theorem wignerElement_mul (g₁ g₂ : G) (x : X) :
    wignerElement k L hL (g₁ * g₂) x
      = wignerElement k L hL g₁ (g₂ • x) * wignerElement k L hL g₂ x := by
  apply Subtype.ext
  simp [mul_smul, mul_assoc]

variable (D : MulAction.stabilizer G k →* Module.End ℂ W)

/-- **The action on wave functions.** A wave function gives an inner label, such as a spin
state, to every point of `X`. The group element `g` moves the points, and it turns the inner
label by the left-over piece. -/
def induced (g : G) : Module.End ℂ (X → W) where
  toFun ψ := fun x => D (wignerElement k L hL g (g⁻¹ • x)) (ψ (g⁻¹ • x))
  map_add' ψ φ := by
    ext x
    simp
  map_smul' c ψ := by
    ext x
    simp

/-- The action on wave functions, written out. -/
theorem induced_apply (g : G) (ψ : X → W) (x : X) :
    induced k L hL D g ψ x = D (wignerElement k L hL g (g⁻¹ • x)) (ψ (g⁻¹ • x)) :=
  rfl

/-- The value of the new wave function at the moved point. -/
theorem induced_apply_smul (g : G) (ψ : X → W) (x : X) :
    induced k L hL D g ψ (g • x) = D (wignerElement k L hL g x) (ψ x) := by
  rw [induced_apply, inv_smul_smul]

/-- Doing nothing changes no wave function. -/
theorem induced_one : induced k L hL D 1 = 1 := by
  ext ψ x
  simp [induced_apply, wignerElement_one]

/-- **Two changes in a row.** Acting with `g₁ * g₂` is acting with `g₂` and then with
`g₁`. -/
theorem induced_mul (g₁ g₂ : G) :
    induced k L hL D (g₁ * g₂) = induced k L hL D g₁ * induced k L hL D g₂ := by
  ext ψ x
  simp only [induced_apply, Module.End.mul_apply]
  rw [wignerElement_mul, map_mul, Module.End.mul_apply]
  simp [mul_smul, _root_.mul_inv_rev]

/-- **The construction gives a representation.** The action on wave functions respects the
group law. In physics the group is the group of changes of frame, the set `X` is the mass
shell, and `D` says how a particle at rest responds to rotations, which is its spin. -/
def inducedRep : G →* Module.End ℂ (X → W) where
  toFun := induced k L hL D
  map_one' := induced_one k L hL D
  map_mul' := induced_mul k L hL D

/-- The representation is the action on wave functions. -/
@[simp]
theorem inducedRep_apply (g : G) : inducedRep k L hL D g = induced k L hL D g :=
  rfl

/-- A wave function that vanishes away from `x` is sent to one that vanishes away from
`g x`. -/
theorem induced_concentrated (g : G) (ψ : X → W) (x : X) (hψ : ∀ y, y ≠ x → ψ y = 0) :
    ∀ y, y ≠ g • x → induced k L hL D g ψ y = 0 := by
  intro y hy
  have h : g⁻¹ • y ≠ x := fun h' => hy (by rw [← h', smul_inv_smul])
  rw [induced_apply, hψ _ h, map_zero]

/-- **A sharp momentum stays sharp.** The state that sits at the single point `x` with the
inner label `w` is sent to the state that sits at `g x`, with the inner label turned by the
left-over piece. This is the textbook formula for how a particle state changes from one
frame to another. -/
theorem induced_single [DecidableEq X] (g : G) (x : X) (w : W) :
    induced k L hL D g (Pi.single x w)
      = Pi.single (g • x) (D (wignerElement k L hL g x) w) := by
  ext y
  by_cases h : y = g • x
  · subst h
    rw [induced_apply_smul, Pi.single_eq_same, Pi.single_eq_same]
  · have h' : g⁻¹ • y ≠ x := fun h' => h (by rw [← h', smul_inv_smul])
    rw [induced_apply, Pi.single_eq_of_ne h', map_zero, Pi.single_eq_of_ne h]

/-- Suppose the standard point is reached from itself by doing nothing. Then the left-over
piece of a change that leaves the standard point alone, taken at the standard point, is that
change itself. -/
theorem wignerElement_stabilizer (hk : L k = 1) (h : MulAction.stabilizer G k) :
    wignerElement k L hL (h : G) k = h := by
  apply Subtype.ext
  have hh : (h : G) • k = k := MulAction.mem_stabilizer_iff.mp h.2
  simp [hh, hk]

/-- **The standard point carries the inner label.** A change that leaves the standard point
alone acts on the value of a wave function there through `D` and through nothing else. -/
theorem induced_stabilizer (hk : L k = 1) (h : MulAction.stabilizer G k) (ψ : X → W) :
    induced k L hL D (h : G) ψ k = D h (ψ k) := by
  have hh : (h : G) • k = k := MulAction.mem_stabilizer_iff.mp h.2
  have h1 := induced_apply_smul k L hL D (h : G) ψ k
  rw [hh, wignerElement_stabilizer k L hL hk] at h1
  exact h1

end Abstract

section AbstractNorm

variable {G X V : Type*} [Group G] [MulAction G X] [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (k : X) (L : X → G) (hL : ∀ x, L x • k = x)
variable (D : MulAction.stabilizer G k →* Module.End ℂ V)

/-- If the inner label keeps its length under every left-over piece, then the wave function
keeps its size from point to moved point. -/
theorem induced_norm (hD : ∀ h v, ‖D h v‖ = ‖v‖) (g : G) (ψ : X → V) (x : X) :
    ‖induced k L hL D g ψ (g • x)‖ = ‖ψ x‖ := by
  rw [induced_apply_smul, hD]

/-- If the inner label keeps its length, a wave function has a finite total weight after the
change exactly when it had one before. -/
theorem induced_summable_iff (hD : ∀ h v, ‖D h v‖ = ‖v‖) (g : G) (ψ : X → V) :
    (Summable fun x => ‖induced k L hL D g ψ x‖ ^ 2) ↔ Summable fun x => ‖ψ x‖ ^ 2 := by
  have h : (fun x => ‖induced k L hL D g ψ x‖ ^ 2)
      = (fun x => ‖ψ x‖ ^ 2) ∘ (MulAction.toPerm g⁻¹) := by
    funext x
    rw [induced_apply, hD]
    rfl
  rw [h]
  exact (MulAction.toPerm g⁻¹).summable_iff

/-- **The total weight is kept.** If the inner label keeps its length, the sum of the
squared sizes of a wave function over all points is the same before and after. This stands
for the statement that the action is unitary. The physical version replaces the sum by an
integral over the mass shell. When the sum does not converge, Lean reads both sides as zero,
so `induced_summable_iff` is the companion statement. On the mass shell, which has
uncountably many points, the sum is zero for every wave function that is nonzero at
uncountably many points, so there `massiveParticle_total_probability` is the statement to
use. -/
theorem induced_total_weight (hD : ∀ h v, ‖D h v‖ = ‖v‖) (g : G) (ψ : X → V) :
    ∑' x, ‖induced k L hL D g ψ x‖ ^ 2 = ∑' x, ‖ψ x‖ ^ 2 := by
  have h : ∀ x,
      ‖induced k L hL D g ψ x‖ ^ 2 = ‖ψ ((MulAction.toPerm g⁻¹) x)‖ ^ 2 := by
    intro x
    rw [induced_apply, hD]
    rfl
  simp_rw [h]
  exact (MulAction.toPerm g⁻¹).tsum_eq fun x => ‖ψ x‖ ^ 2

end AbstractNorm

/-! ## Part 2: changes of frame in special relativity -/

section Lorentz

local notation "η" => FromAxioms.Gauge.metric

/-! ### The group of changes of frame -/

/-- The metric is its own inverse. -/
theorem metric_mul_metric : η * η = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.metric, Matrix.mul_apply, Fin.sum_univ_four]

/-- The metric is a symmetric matrix. -/
theorem metric_transpose : ηᵀ = η := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.metric]

/-- Two metrics in a row cancel. -/
theorem metric_mul_metric_mul (X : Matrix (Fin 4) (Fin 4) ℝ) : η * (η * X) = X := by
  rw [← Matrix.mul_assoc, metric_mul_metric, Matrix.one_mul]

/-- The metric is the diagonal matrix used in `Spin.lean`. -/
theorem metric_eq_diagonal : η = Matrix.diagonal ![-1, 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.metric]

/-- The entries of `Aᵀ η B`, written out. -/
theorem frame_entry (A B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (Aᵀ * η * B) i j = -(A 0 i * B 0 j) + A 1 i * B 1 j + A 2 i * B 2 j + A 3 i * B 3 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, Gauge.metric]

/-- The entries of `A η Bᵀ`, written out. -/
theorem row_entry (A B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * η * Bᵀ) i j = -(A i 0 * B j 0) + A i 1 * B j 1 + A i 2 * B j 2 + A i 3 * B j 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, Gauge.metric]

/-- A matrix times a vector, written out. -/
theorem mulVec_apply4 (A : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) (i : Fin 4) :
    (A *ᵥ p) i = A i 0 * p 0 + A i 1 * p 1 + A i 2 * p 2 + A i 3 * p 3 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **A change of frame.** A 4×4 matrix `Λ` is a change of frame of special relativity when
it keeps the interval `-t² + x² + y² + z²`. As a matrix equation: `Λᵀ η Λ = η`. -/
def IsFrame (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * η * Λ = η

/-- The defining equation of a change of frame. -/
theorem IsFrame.eq {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) : Λᵀ * η * Λ = η :=
  h

/-- Doing nothing is a change of frame. -/
theorem isFrame_one : IsFrame 1 := by
  simp [IsFrame]

/-- Two changes of frame in a row make a change of frame. -/
theorem IsFrame.mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsFrame A) (hB : IsFrame B) :
    IsFrame (A * B) := by
  unfold IsFrame
  calc (A * B)ᵀ * η * (A * B) = Bᵀ * (Aᵀ * η * A) * B := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = η := by rw [hA.eq, hB.eq]

/-- The inverse of a change of frame, written out: `η Λᵀ η`. -/
def frameInv (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  η * Λᵀ * η

/-- `frameInv Λ` undoes `Λ`. -/
theorem IsFrame.inv_mul {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) :
    frameInv Λ * Λ = 1 := by
  unfold frameInv
  calc η * Λᵀ * η * Λ = η * (Λᵀ * η * Λ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h.eq, metric_mul_metric]

/-- `Λ` undoes `frameInv Λ`. -/
theorem IsFrame.mul_inv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) : Λ * frameInv Λ = 1 :=
  mul_eq_one_comm.mp h.inv_mul

/-- `frameInv Λ` is the inverse matrix. -/
theorem IsFrame.inv_eq {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) : Λ⁻¹ = frameInv Λ :=
  Matrix.inv_eq_left_inv h.inv_mul

/-- A change of frame also keeps the interval when it acts on rows: `Λ η Λᵀ = η`. -/
theorem IsFrame.row {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) : Λ * η * Λᵀ = η := by
  have h1 : Λ * (η * Λᵀ * η) = 1 := h.mul_inv
  calc Λ * η * Λᵀ = Λ * (η * Λᵀ * η) * η := by
        simp only [Matrix.mul_assoc, metric_mul_metric, Matrix.mul_one]
    _ = η := by rw [h1, Matrix.one_mul]

/-- The inverse of a change of frame is a change of frame. -/
theorem IsFrame.inv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) : IsFrame (frameInv Λ) := by
  unfold IsFrame frameInv
  calc (η * Λᵀ * η)ᵀ * η * (η * Λᵀ * η) = η * (Λ * η * Λᵀ) * η := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, metric_transpose,
          Matrix.mul_assoc, metric_mul_metric_mul]
    _ = η := by rw [h.row, metric_mul_metric, Matrix.one_mul]

/-- The inverse of a change of frame has the same time-time entry. -/
theorem frameInv_zero_zero (Λ : Matrix (Fin 4) (Fin 4) ℝ) : frameInv Λ 0 0 = Λ 0 0 := by
  simp [frameInv, Gauge.metric, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- The inverse in the group of invertible matrices is `frameInv`. -/
theorem coe_inv_of_isFrame {a : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (ha : IsFrame (a : Matrix (Fin 4) (Fin 4) ℝ)) :
    ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)
      = frameInv (a : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [Matrix.coe_units_inv]
  exact ha.inv_eq

/-- **The changes of frame form a group.** It is the Lorentz group, here as a subgroup of
the invertible 4×4 matrices. -/
def lorentzGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) where
  carrier := {Λ | IsFrame (Λ : Matrix (Fin 4) (Fin 4) ℝ)}
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Units.val_mul]
    exact ha.mul hb
  one_mem' := by
    rw [Set.mem_ofPred_eq, Units.val_one]
    exact isFrame_one
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [coe_inv_of_isFrame ha]
    exact ha.inv

/-- Membership in the group of changes of frame. -/
theorem mem_lorentzGroup {Λ : Matrix.GeneralLinearGroup (Fin 4) ℝ} :
    Λ ∈ lorentzGroup ↔ IsFrame (Λ : Matrix (Fin 4) (Fin 4) ℝ) :=
  Iff.rfl

/-! ### The interval and the direction of time -/

/-- The interval `-t² + x² + y² + z²` of a vector of spacetime. For an energy and momentum
it equals `-m²`, with `m` the mass. -/
def interval (p : Fin 4 → ℝ) : ℝ :=
  -(p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2

/-- The interval as a product with the metric. -/
theorem interval_eq (p : Fin 4 → ℝ) : interval p = p ⬝ᵥ (η *ᵥ p) := by
  simp [interval, Gauge.metric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- **A change of frame keeps the interval.** So it keeps the mass shell: all observers
agree on the mass. -/
theorem IsFrame.interval_mulVec {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ)
    (p : Fin 4 → ℝ) : interval (Λ *ᵥ p) = interval p := by
  rw [interval_eq, interval_eq]
  calc (Λ *ᵥ p) ⬝ᵥ (η *ᵥ (Λ *ᵥ p)) = (p ᵥ* Λᵀ) ⬝ᵥ (η *ᵥ (Λ *ᵥ p)) := by
        rw [Matrix.vecMul_transpose]
    _ = p ⬝ᵥ (Λᵀ *ᵥ (η *ᵥ (Λ *ᵥ p))) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = p ⬝ᵥ ((Λᵀ * η * Λ) *ᵥ p) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = p ⬝ᵥ (η *ᵥ p) := by rw [h.eq]

/-- **Keeping the direction of time.** Let `Λ` be a change of frame whose time-time entry is
positive. Then `Λ` sends every vector that points forward in time, inside or on the light
cone, to a vector that points forward in time. -/
theorem IsFrame.forward {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) (h0 : 0 < Λ 0 0)
    (p : Fin 4 → ℝ) (hp : interval p ≤ 0) (hp0 : 0 < p 0) : 0 < (Λ *ᵥ p) 0 := by
  have hrow : -(Λ 0 0 * Λ 0 0) + Λ 0 1 * Λ 0 1 + Λ 0 2 * Λ 0 2 + Λ 0 3 * Λ 0 3 = -1 := by
    have h1 := congrFun (congrFun h.row 0) 0
    rw [row_entry] at h1
    have hη : η 0 0 = -1 := by simp [Gauge.metric]
    rw [hη] at h1
    exact h1
  rw [mulVec_apply4]
  unfold interval at hp
  have hCS : (Λ 0 1 * p 1 + Λ 0 2 * p 2 + Λ 0 3 * p 3) ^ 2
      ≤ (Λ 0 1 ^ 2 + Λ 0 2 ^ 2 + Λ 0 3 ^ 2) * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
    nlinarith [sq_nonneg (Λ 0 1 * p 2 - Λ 0 2 * p 1), sq_nonneg (Λ 0 1 * p 3 - Λ 0 3 * p 1),
      sq_nonneg (Λ 0 2 * p 3 - Λ 0 3 * p 2)]
  have hr : Λ 0 1 ^ 2 + Λ 0 2 ^ 2 + Λ 0 3 ^ 2 = Λ 0 0 ^ 2 - 1 := by linear_combination hrow
  have hpp : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 := by linarith
  have hr0 : 0 ≤ Λ 0 0 ^ 2 - 1 := by
    rw [← hr]
    positivity
  have hlt : (Λ 0 1 * p 1 + Λ 0 2 * p 2 + Λ 0 3 * p 3) ^ 2 < (Λ 0 0 * p 0) ^ 2 := by
    have h1 : (Λ 0 0 ^ 2 - 1) * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) ≤ (Λ 0 0 ^ 2 - 1) * p 0 ^ 2 :=
      mul_le_mul_of_nonneg_left hpp hr0
    have h2 : 0 < p 0 ^ 2 := by positivity
    rw [hr] at hCS
    nlinarith
  have habs := abs_lt_of_sq_lt_sq hlt (mul_pos h0 hp0).le
  have hneg := neg_abs_le (Λ 0 1 * p 1 + Λ 0 2 * p 2 + Λ 0 3 * p 3)
  linarith

/-- For a change of frame, a positive time-time entry is at least one. So "positive" here
says the same as the usual condition "at least one". -/
theorem IsFrame.one_le_time {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) (h0 : 0 < Λ 0 0) :
    1 ≤ Λ 0 0 := by
  have h1 := congrFun (congrFun h.row 0) 0
  rw [row_entry] at h1
  have hη : η 0 0 = -1 := by simp [Gauge.metric]
  rw [hη] at h1
  nlinarith [mul_self_nonneg (Λ 0 1), mul_self_nonneg (Λ 0 2), mul_self_nonneg (Λ 0 3)]

/-- The time-time entry of two time-keeping changes of frame in a row is positive. -/
theorem IsFrame.mul_time {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsFrame A) (hA0 : 0 < A 0 0)
    (hB : IsFrame B) (hB0 : 0 < B 0 0) : 0 < (A * B) 0 0 := by
  have hcol : interval (fun i => B i 0) = -1 := by
    have h1 := congrFun (congrFun hB.eq 0) 0
    rw [frame_entry] at h1
    have hη : η 0 0 = -1 := by simp [Gauge.metric]
    rw [hη] at h1
    show -(B 0 0) ^ 2 + (B 1 0) ^ 2 + (B 2 0) ^ 2 + (B 3 0) ^ 2 = -1
    linear_combination h1
  have h2 := hA.forward hA0 (fun i => B i 0) (by rw [hcol]; norm_num) hB0
  rw [mulVec_apply4] at h2
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  exact h2

/-- **The changes of frame that keep the direction of time form a group.** -/
def timeKeeping : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) where
  carrier := {Λ | IsFrame (Λ : Matrix (Fin 4) (Fin 4) ℝ) ∧
    0 < (Λ : Matrix (Fin 4) (Fin 4) ℝ) 0 0}
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact ha.mul hb
    · rw [Units.val_mul]
      exact ha.mul_time ha0 hb hb0
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one]
      exact isFrame_one
    · rw [Units.val_one]
      simp
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨?_, ?_⟩
    · rw [coe_inv_of_isFrame ha]
      exact ha.inv
    · rw [coe_inv_of_isFrame ha, frameInv_zero_zero]
      exact ha0

/-- A change of frame that keeps the direction of time is a change of frame. -/
theorem timeKeeping_le_lorentzGroup : timeKeeping ≤ lorentzGroup :=
  fun _ h => h.1

/-- The matrix of a time-keeping change of frame. -/
def toMatrix (Λ : timeKeeping) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((Λ : Matrix.GeneralLinearGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)

/-- It is a change of frame. -/
theorem isFrame_toMatrix (Λ : timeKeeping) : IsFrame (toMatrix Λ) :=
  Λ.2.1

/-- It keeps the direction of time. -/
theorem toMatrix_time (Λ : timeKeeping) : 0 < toMatrix Λ 0 0 :=
  Λ.2.2

/-- The matrix of doing nothing is the unit matrix. -/
@[simp]
theorem toMatrix_one : toMatrix 1 = 1 :=
  rfl

/-- The matrix of two changes in a row is the product of the matrices. -/
@[simp]
theorem toMatrix_mul (a b : timeKeeping) : toMatrix (a * b) = toMatrix a * toMatrix b :=
  rfl

/-- The matrix of the inverse change. -/
theorem toMatrix_inv (a : timeKeeping) : toMatrix a⁻¹ = (toMatrix a)⁻¹ := by
  rw [(isFrame_toMatrix a).inv_eq]
  exact coe_inv_of_isFrame (isFrame_toMatrix a)

/-- A time-keeping change of frame is known by its matrix. -/
theorem toMatrix_injective : Function.Injective toMatrix :=
  fun _ _ h => Subtype.ext (Units.ext h)

/-- A matrix that is a change of frame and keeps the direction of time, as an element of the
group. -/
def mkFrame (A : Matrix (Fin 4) (Fin 4) ℝ) (h : IsFrame A) (h0 : 0 < A 0 0) : timeKeeping :=
  ⟨⟨A, frameInv A, h.mul_inv, h.inv_mul⟩, ⟨h, h0⟩⟩

/-- The matrix of `mkFrame A` is `A`. -/
@[simp]
theorem toMatrix_mkFrame (A : Matrix (Fin 4) (Fin 4) ℝ) (h : IsFrame A) (h0 : 0 < A 0 0) :
    toMatrix (mkFrame A h h0) = A :=
  rfl

/-! ### The mass shell -/

/-- **The upper mass shell.** The allowed energies and momenta of a particle of mass `m`:
the interval is `-m²` and the energy is positive. -/
@[ext]
structure Shell (m : ℝ) where
  /-- The energy and the three components of the momentum. -/
  momentum : Fin 4 → ℝ
  /-- The interval is that of a particle of mass `m`. -/
  on_shell : interval momentum = -m ^ 2
  /-- The energy is positive. -/
  energy_pos : 0 < momentum 0

/-- **The changes of frame that keep the direction of time act on the mass shell.** A
momentum on the upper shell goes to a momentum on the upper shell. -/
instance shellAction (m : ℝ) : MulAction timeKeeping (Shell m) where
  smul Λ p :=
    { momentum := toMatrix Λ *ᵥ p.momentum
      on_shell := by rw [(isFrame_toMatrix Λ).interval_mulVec, p.on_shell]
      energy_pos := (isFrame_toMatrix Λ).forward (toMatrix_time Λ) p.momentum
        (by rw [p.on_shell]; nlinarith [sq_nonneg m]) p.energy_pos }
  one_smul p := Shell.ext (Matrix.one_mulVec p.momentum)
  mul_smul a b p := Shell.ext (Matrix.mulVec_mulVec p.momentum (toMatrix a) (toMatrix b)).symm

/-- The moved momentum, written out. -/
@[simp]
theorem smul_momentum {m : ℝ} (Λ : timeKeeping) (p : Shell m) :
    (Λ • p).momentum = toMatrix Λ *ᵥ p.momentum :=
  rfl

/-! ### The standard boost -/

/-- **The standard boost.** The change of frame that carries a particle of mass `m` at rest
to the energy and momentum `p`, without turning it. Its blocks are `E/m`, `p⃗/m` and
`1 + p⃗ p⃗ᵀ / (m (E + m))`. -/
def boost (m : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0 / m, p 1 / m, p 2 / m, p 3 / m;
     p 1 / m, 1 + p 1 * p 1 / (m * (p 0 + m)), p 1 * p 2 / (m * (p 0 + m)),
       p 1 * p 3 / (m * (p 0 + m));
     p 2 / m, p 2 * p 1 / (m * (p 0 + m)), 1 + p 2 * p 2 / (m * (p 0 + m)),
       p 2 * p 3 / (m * (p 0 + m));
     p 3 / m, p 3 * p 1 / (m * (p 0 + m)), p 3 * p 2 / (m * (p 0 + m)),
       1 + p 3 * p 3 / (m * (p 0 + m))]

/-- How far the boost matrix is from keeping the interval, for any energy and momentum. The
difference is a multiple of `E² - m² - |p⃗|²`, which vanishes on the mass shell. -/
theorem boost_frame_defect {m : ℝ} (hm : m ≠ 0) (p : Fin 4 → ℝ) (hE : p 0 + m ≠ 0) :
    (boost m p)ᵀ * η * boost m p
      = η - ((p 0 ^ 2 - m ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2) / (m ^ 2 * (p 0 + m) ^ 2)) •
          Matrix.vecMulVec ![p 0 + m, p 1, p 2, p 3] ![p 0 + m, p 1, p 2, p 3] := by
  ext i j
  rw [frame_entry]
  fin_cases i <;> fin_cases j <;>
    simp [boost, Gauge.metric, Matrix.vecMulVec] <;> field_simp <;> ring

/-- **The standard boost is a change of frame.** -/
theorem boost_isFrame {m : ℝ} (hm : 0 < m) {p : Fin 4 → ℝ} (hp : interval p = -m ^ 2)
    (hp0 : 0 < p 0) : IsFrame (boost m p) := by
  have hE : p 0 + m ≠ 0 := (add_pos hp0 hm).ne'
  have h : p 0 ^ 2 - m ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = 0 := by
    unfold interval at hp
    linarith
  unfold IsFrame
  rw [boost_frame_defect hm.ne' p hE, h, zero_div, zero_smul, sub_zero]

/-- **The standard boost carries the particle at rest to the momentum `p`.** -/
theorem boost_rest {m : ℝ} (hm : m ≠ 0) (p : Fin 4 → ℝ) :
    boost m p *ᵥ ![m, 0, 0, 0] = p := by
  ext i
  rw [mulVec_apply4]
  fin_cases i <;> simp [boost, hm]

/-- The standard boost of a particle that is already at rest does nothing. -/
theorem boost_at_rest {m : ℝ} (hm : m ≠ 0) : boost m ![m, 0, 0, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost, hm]

/-- The standard boost keeps the direction of time. -/
theorem boost_time {m : ℝ} (hm : 0 < m) {p : Fin 4 → ℝ} (hp0 : 0 < p 0) :
    0 < boost m p 0 0 := by
  show 0 < p 0 / m
  exact div_pos hp0 hm

/-- Undoing the standard boost brings the momentum `q` back to rest. -/
theorem frameInv_boost_mulVec {m : ℝ} (hm : 0 < m) {q : Fin 4 → ℝ} (hq : interval q = -m ^ 2)
    (hq0 : 0 < q 0) : frameInv (boost m q) *ᵥ q = ![m, 0, 0, 0] := by
  have h := boost_rest hm.ne' q
  calc frameInv (boost m q) *ᵥ q = frameInv (boost m q) *ᵥ (boost m q *ᵥ ![m, 0, 0, 0]) := by
        rw [h]
    _ = (frameInv (boost m q) * boost m q) *ᵥ ![m, 0, 0, 0] := by rw [Matrix.mulVec_mulVec]
    _ = ![m, 0, 0, 0] := by rw [(boost_isFrame hm hq hq0).inv_mul, Matrix.one_mulVec]

/-! ### The little group of a particle at rest -/

/-- A 3×3 matrix placed in the space block of a 4×4 matrix. Time is left alone. -/
def embed (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, R 0 0, R 0 1, R 0 2; 0, R 1 0, R 1 1, R 1 2; 0, R 2 0, R 2 1, R 2 2]

/-- The space block of a 4×4 matrix. -/
def spaceBlock (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 1 1, A 1 2, A 1 3; A 2 1, A 2 2, A 2 3; A 3 1, A 3 2, A 3 3]

/-- Taking the space block undoes the placing. -/
@[simp]
theorem spaceBlock_embed (R : Matrix (Fin 3) (Fin 3) ℝ) : spaceBlock (embed R) = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spaceBlock, embed]

/-- The unit matrix placed in the space block is the unit matrix. -/
theorem embed_one : embed 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed]

/-- Placing respects products. -/
theorem embed_mul (R S : Matrix (Fin 3) (Fin 3) ℝ) : embed (R * S) = embed R * embed S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

/-- Placing respects the transpose. -/
theorem embed_transpose (R : Matrix (Fin 3) (Fin 3) ℝ) : embed Rᵀ = (embed R)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed]

/-- A matrix that acts on space alone commutes with the metric. -/
theorem metric_mul_embed (R : Matrix (Fin 3) (Fin 3) ℝ) : η * embed R = embed R * η := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed, Gauge.metric, Matrix.mul_apply, Fin.sum_univ_four]

/-- A rotation or reflection of space is a change of frame. -/
theorem embed_isFrame {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) : IsFrame (embed R) := by
  unfold IsFrame
  rw [Matrix.mul_assoc, metric_mul_embed, ← Matrix.mul_assoc, ← embed_transpose, ← embed_mul,
    hR, embed_one, Matrix.one_mul]

/-- A matrix that acts on space alone leaves a particle at rest alone. -/
theorem embed_fixes_rest (R : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) :
    embed R *ᵥ ![m, 0, 0, 0] = ![m, 0, 0, 0] := by
  ext i
  rw [mulVec_apply4]
  fin_cases i <;> simp [embed]

/-- **The little group of a particle with mass, at the level of the group.** A change of
frame leaves the energy and momentum `(m, 0, 0, 0)` of a particle at rest alone exactly when
it does not touch time and acts on space by a matrix `R` with `Rᵀ R = 1`. Such an `R` is a
rotation or a reflection. How a particle at rest responds to these is its spin. -/
theorem little_group_iff {m : ℝ} (hm : m ≠ 0) (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    (IsFrame Λ ∧ Λ *ᵥ ![m, 0, 0, 0] = ![m, 0, 0, 0]) ↔
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ Λ = embed R := by
  constructor
  · rintro ⟨hΛ, hfix⟩
    have hΛ' : Λᵀ * Matrix.diagonal ![-1, 1, 1, 1] * Λ = Matrix.diagonal ![-1, 1, 1, 1] := by
      rw [← metric_eq_diagonal]
      exact hΛ
    have hfix' : Λ.mulVec ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
      have h1 : (![m, 0, 0, 0] : Fin 4 → ℝ) = m • ![1, 0, 0, 0] := by
        ext i
        fin_cases i <;> simp
      rw [h1, Matrix.mulVec_smul] at hfix
      exact smul_right_injective _ hm hfix
    obtain ⟨h00, hz, horth⟩ := Spin.little_group_massive Λ hΛ' hfix'
    have h01 := (hz 1 (by decide)).1
    have h02 := (hz 2 (by decide)).1
    have h03 := (hz 3 (by decide)).1
    have h10 := (hz 1 (by decide)).2
    have h20 := (hz 2 (by decide)).2
    have h30 := (hz 3 (by decide)).2
    refine ⟨spaceBlock Λ, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j
      · simpa [spaceBlock] using horth 1 1 (by decide) (by decide)
      · simpa [spaceBlock] using horth 1 2 (by decide) (by decide)
      · simpa [spaceBlock] using horth 1 3 (by decide) (by decide)
      · simpa [spaceBlock] using horth 2 1 (by decide) (by decide)
      · simpa [spaceBlock] using horth 2 2 (by decide) (by decide)
      · simpa [spaceBlock] using horth 2 3 (by decide) (by decide)
      · simpa [spaceBlock] using horth 3 1 (by decide) (by decide)
      · simpa [spaceBlock] using horth 3 2 (by decide) (by decide)
      · simpa [spaceBlock] using horth 3 3 (by decide) (by decide)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [embed, spaceBlock, h00, h01, h02, h03, h10, h20, h30]
  · rintro ⟨R, hR, rfl⟩
    exact ⟨embed_isFrame hR, embed_fixes_rest R m⟩

/-- The space block of a placed matrix, as a submatrix. -/
theorem embed_submatrix (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (embed R).submatrix Fin.succ Fin.succ = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Placing a matrix in the space block does not change its determinant. -/
theorem det_embed (R : Matrix (Fin 3) (Fin 3) ℝ) : (embed R).det = R.det := by
  have h00 : embed R 0 0 = 1 := rfl
  have h01 : embed R 0 1 = 0 := rfl
  have h02 : embed R 0 2 = 0 := rfl
  have h03 : embed R 0 3 = 0 := rfl
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, h00, h01, h02, h03, embed_submatrix]

/-- **The little group, with handedness.** A change of frame of determinant one leaves the
particle at rest alone exactly when it acts on space by a rotation: a matrix `R` with
`Rᵀ R = 1` and determinant one, with no reflection. -/
theorem little_group_proper_iff {m : ℝ} (hm : m ≠ 0) (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    (IsFrame Λ ∧ Λ.det = 1 ∧ Λ *ᵥ ![m, 0, 0, 0] = ![m, 0, 0, 0]) ↔
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧ Λ = embed R := by
  constructor
  · rintro ⟨hΛ, hdet, hfix⟩
    obtain ⟨R, hR, rfl⟩ := (little_group_iff hm Λ).mp ⟨hΛ, hfix⟩
    exact ⟨R, hR, by rw [← det_embed]; exact hdet, rfl⟩
  · rintro ⟨R, hR, hdet, rfl⟩
    exact ⟨embed_isFrame hR, by rw [det_embed]; exact hdet, embed_fixes_rest R m⟩

/-! ### The Wigner rotation -/

/-- **The Wigner rotation.** Let `Λ` be a change of frame that keeps the direction of time,
and let `p` be the energy and momentum of a particle of mass `m > 0`. Boost from rest to
`p`, apply `Λ`, and boost back from `Λ p` to rest. The result does not touch time and acts
on space by a rotation or a reflection `R`. It acts on the spin of the particle.

The condition on the direction of time is needed. Without it `Λ p` could have negative
energy, where the standard boost is not defined. -/
theorem wigner_rotation {m : ℝ} (hm : 0 < m) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsFrame Λ)
    (hΛ0 : 0 < Λ 0 0) {p : Fin 4 → ℝ} (hp : interval p = -m ^ 2) (hp0 : 0 < p 0) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧
      (boost m (Λ *ᵥ p))⁻¹ * Λ * boost m p = embed R := by
  have hp' : interval (Λ *ᵥ p) = -m ^ 2 := by rw [hΛ.interval_mulVec, hp]
  have hp0' : 0 < (Λ *ᵥ p) 0 :=
    hΛ.forward hΛ0 p (by rw [hp]; nlinarith [sq_nonneg m]) hp0
  have hB := boost_isFrame hm hp hp0
  have hB' := boost_isFrame hm hp' hp0'
  rw [hB'.inv_eq]
  apply (little_group_iff hm.ne' _).mp
  refine ⟨(hB'.inv.mul hΛ).mul hB, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, boost_rest hm.ne' p]
  exact frameInv_boost_mulVec hm hp' hp0'

/-- The left-over piece leaves the particle at rest alone. -/
theorem wigner_rotation_fixes_rest {m : ℝ} (hm : 0 < m) {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsFrame Λ) (hΛ0 : 0 < Λ 0 0) {p : Fin 4 → ℝ} (hp : interval p = -m ^ 2)
    (hp0 : 0 < p 0) :
    ((boost m (Λ *ᵥ p))⁻¹ * Λ * boost m p) *ᵥ ![m, 0, 0, 0] = ![m, 0, 0, 0] := by
  obtain ⟨R, -, h⟩ := wigner_rotation hm hΛ hΛ0 hp hp0
  rw [h]
  exact embed_fixes_rest R m

end Lorentz

/-! ## Part 1 meets Part 2: a particle from a mass and a spin -/

section Particle

variable {m : ℝ}

/-- The energy and momentum of the particle at rest, as a point of the mass shell. -/
def rest (hm : 0 < m) : Shell m where
  momentum := ![m, 0, 0, 0]
  on_shell := by simp [interval]
  energy_pos := hm

/-- The standard boost as an element of the group. -/
def boostFrame (hm : 0 < m) (p : Shell m) : timeKeeping :=
  mkFrame (boost m p.momentum) (boost_isFrame hm p.on_shell p.energy_pos)
    (boost_time hm p.energy_pos)

/-- The standard boost carries the particle at rest to the momentum `p`. So every point of
the mass shell is reached from the particle at rest. -/
theorem boostFrame_rest (hm : 0 < m) (p : Shell m) : boostFrame hm p • rest hm = p :=
  Shell.ext (boost_rest hm.ne' p.momentum)

/-- The standard boost of the particle at rest is doing nothing. -/
theorem boostFrame_at_rest (hm : 0 < m) : boostFrame hm (rest hm) = 1 :=
  toMatrix_injective (boost_at_rest hm.ne')

/-- **One mass, one family.** Any allowed energy and momentum of a particle of mass `m > 0`
can be turned into any other by a change of frame that keeps the direction of time. -/
theorem shell_is_one_orbit (hm : 0 < m) (p q : Shell m) : ∃ Λ : timeKeeping, Λ • p = q := by
  refine ⟨boostFrame hm q * (boostFrame hm p)⁻¹, ?_⟩
  rw [mul_smul, inv_smul_eq_iff.mpr (boostFrame_rest hm p).symm, boostFrame_rest]

/-- **The little group, inside the group.** Every time-keeping change of frame that leaves
the particle at rest alone acts on space by a rotation or a reflection, and does nothing
else. -/
theorem stabilizer_is_rotation (hm : 0 < m)
    (h : MulAction.stabilizer timeKeeping (rest hm)) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ toMatrix (h : timeKeeping) = embed R := by
  apply (little_group_iff hm.ne' _).mp
  exact ⟨isFrame_toMatrix _, congrArg Shell.momentum (MulAction.mem_stabilizer_iff.mp h.2)⟩

/-- The space block of a member of the little group, as a member of the group of rotations
and reflections of space. -/
def littleGroupToRotation (hm : 0 < m) (h : MulAction.stabilizer timeKeeping (rest hm)) :
    Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨spaceBlock (toMatrix (h : timeKeeping)), by
    obtain ⟨R, hR, hh⟩ := stabilizer_is_rotation hm h
    rw [hh, spaceBlock_embed]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr hR⟩

/-- A rotation or reflection of space, as a member of the little group. -/
def rotationToLittleGroup (hm : 0 < m) (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    MulAction.stabilizer timeKeeping (rest hm) :=
  ⟨mkFrame (embed R.1) (embed_isFrame ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2))
      (by simp [embed]),
    MulAction.mem_stabilizer_iff.mpr (Shell.ext (embed_fixes_rest R.1 m))⟩

/-- **The little group of a particle with mass is the group of rotations and reflections of
space.** The two groups match element by element, and products match products. -/
def littleGroupEquiv (hm : 0 < m) :
    MulAction.stabilizer timeKeeping (rest hm) ≃* Matrix.orthogonalGroup (Fin 3) ℝ where
  toFun := littleGroupToRotation hm
  invFun := rotationToLittleGroup hm
  left_inv h := by
    obtain ⟨R, -, hh⟩ := stabilizer_is_rotation hm h
    apply Subtype.ext
    apply toMatrix_injective
    show embed (spaceBlock (toMatrix (h : timeKeeping))) = toMatrix (h : timeKeeping)
    rw [hh, spaceBlock_embed]
  right_inv R := Subtype.ext (spaceBlock_embed R.1)
  map_mul' a b := by
    obtain ⟨Ra, -, ha⟩ := stabilizer_is_rotation hm a
    obtain ⟨Rb, -, hb⟩ := stabilizer_is_rotation hm b
    apply Subtype.ext
    show spaceBlock (toMatrix (a : timeKeeping) * toMatrix (b : timeKeeping))
      = spaceBlock (toMatrix (a : timeKeeping)) * spaceBlock (toMatrix (b : timeKeeping))
    rw [ha, hb, ← embed_mul, spaceBlock_embed, spaceBlock_embed, spaceBlock_embed]

/-- **A particle from a mass and a rule for the particle at rest.** Take a mass `m > 0` and a
rule `D` for how the particle at rest responds to the changes of frame that leave it alone.
The construction of Part 1 gives an action of all time-keeping changes of frame on the wave
functions over the mass shell, and the action respects the group law. -/
def massiveParticle (hm : 0 < m) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : MulAction.stabilizer timeKeeping (rest hm) →* Module.End ℂ W) :
    timeKeeping →* Module.End ℂ (Shell m → W) :=
  inducedRep (rest hm) (boostFrame hm) (boostFrame_rest hm) D

/-- The Wigner rotation of the change of frame `Λ` at the momentum `p`, as a member of the
group of rotations and reflections of space. -/
def wignerRotation (hm : 0 < m) (Λ : timeKeeping) (p : Shell m) :
    Matrix.orthogonalGroup (Fin 3) ℝ :=
  littleGroupEquiv hm (wignerElement (rest hm) (boostFrame hm) (boostFrame_rest hm) Λ p)

/-- The Wigner rotation is what is left of "boost from rest to `p`, change frame, boost back
from `Λ p` to rest". -/
theorem embed_wignerRotation (hm : 0 < m) (Λ : timeKeeping) (p : Shell m) :
    embed (wignerRotation hm Λ p : Matrix (Fin 3) (Fin 3) ℝ)
      = (boost m (toMatrix Λ *ᵥ p.momentum))⁻¹ * toMatrix Λ * boost m p.momentum := by
  obtain ⟨R, -, hh⟩ := stabilizer_is_rotation hm
    (wignerElement (rest hm) (boostFrame hm) (boostFrame_rest hm) Λ p)
  have h1 : (wignerRotation hm Λ p : Matrix (Fin 3) (Fin 3) ℝ) = R := by
    show spaceBlock (toMatrix _) = R
    rw [hh, spaceBlock_embed]
  rw [h1, ← hh, wignerElement_coe, toMatrix_mul, toMatrix_mul, toMatrix_inv]
  rfl

/-- **Wigner rotations fit together.** The Wigner rotation of two changes of frame in a row
is the product of the two Wigner rotations, the second taken at the momentum that the first
change has already reached. -/
theorem wignerRotation_mul (hm : 0 < m) (Λ₁ Λ₂ : timeKeeping) (p : Shell m) :
    wignerRotation hm (Λ₁ * Λ₂) p
      = wignerRotation hm Λ₁ (Λ₂ • p) * wignerRotation hm Λ₂ p := by
  unfold wignerRotation
  rw [wignerElement_mul, map_mul]

/-- **A mass and a spin give a particle.** Let `m > 0` be a mass and let `ρ` be a
representation of the rotations and reflections of space, the group `O(3)`, on a space `W` of
spin states. Then the time-keeping changes of frame act on the wave functions over the mass
shell, the action respects the group law, and it does what the textbook formula says. A
state with the sharp momentum `p` goes to a state with the sharp momentum `Λ p`, and its spin
is turned by the Wigner rotation.

The theorem gives such an action. It does not say that the action is the only one. The
group is that of the time-keeping changes of frame, mirror images of space included. -/
theorem particle_from_mass_and_spin (hm : 0 < m) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix.orthogonalGroup (Fin 3) ℝ →* Module.End ℂ W) :
    ∃ U : timeKeeping →* Module.End ℂ (Shell m → W),
      ∀ (Λ : timeKeeping) (p : Shell m) (ψ : Shell m → W), (∀ q, q ≠ p → ψ q = 0) →
        U Λ ψ (Λ • p) = ρ (wignerRotation hm Λ p) (ψ p) ∧
          ∀ q, q ≠ Λ • p → U Λ ψ q = 0 := by
  refine ⟨massiveParticle hm (ρ.comp (littleGroupEquiv hm).toMonoidHom), ?_⟩
  intro Λ p ψ hψ
  exact ⟨induced_apply_smul (rest hm) (boostFrame hm) (boostFrame_rest hm)
      (ρ.comp (littleGroupEquiv hm).toMonoidHom) Λ ψ p,
    induced_concentrated (rest hm) (boostFrame hm) (boostFrame_rest hm)
      (ρ.comp (littleGroupEquiv hm).toMonoidHom) Λ ψ p hψ⟩

/-- **The particle at rest carries the spin.** Turn space by a rotation or reflection `R`.
The wave function at the rest momentum responds through `ρ R` and through nothing else.
This is what it means to say that the particle has the spin `ρ`. -/
theorem particle_at_rest_has_spin (hm : 0 < m) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix.orthogonalGroup (Fin 3) ℝ →* Module.End ℂ W)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) (ψ : Shell m → W) :
    massiveParticle hm (ρ.comp (littleGroupEquiv hm).toMonoidHom)
        (rotationToLittleGroup hm R : timeKeeping) ψ (rest hm) = ρ R (ψ (rest hm)) := by
  have h := induced_stabilizer (rest hm) (boostFrame hm) (boostFrame_rest hm)
    (ρ.comp (littleGroupEquiv hm).toMonoidHom) (boostFrame_at_rest hm)
    (rotationToLittleGroup hm R) ψ
  have h2 : littleGroupEquiv hm (rotationToLittleGroup hm R) = R :=
    (littleGroupEquiv hm).apply_symm_apply R
  refine h.trans ?_
  show ρ (littleGroupEquiv hm (rotationToLittleGroup hm R)) (ψ (rest hm)) = ρ R (ψ (rest hm))
  rw [h2]

/-- **Spin zero.** With the rule "do nothing" for the particle at rest, a change of frame
only moves the wave function along the mass shell. -/
theorem spin_zero_particle (hm : 0 < m) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Λ : timeKeeping) (ψ : Shell m → W) (p : Shell m) :
    massiveParticle hm
        (1 : MulAction.stabilizer timeKeeping (rest hm) →* Module.End ℂ W) Λ ψ p
      = ψ (Λ⁻¹ • p) :=
  rfl

/-- **Spin one.** The spin states are the complex 3-vectors, and a rotation of space acts on
them as itself. This is an honest representation of the rotations, so by
`particle_from_mass_and_spin` every mass `m > 0` has a particle of spin one. -/
def vectorSpin : Matrix.orthogonalGroup (Fin 3) ℝ →* Module.End ℂ (Fin 3 → ℂ) where
  toFun R := Matrix.toLin' ((R : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ))
  map_one' := by
    show Matrix.toLin' ((1 : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)) = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]
    rfl
  map_mul' R S := by
    show Matrix.toLin' ((R.1 * S.1).map (algebraMap ℝ ℂ))
      = Matrix.toLin' (R.1.map (algebraMap ℝ ℂ)) * Matrix.toLin' (S.1.map (algebraMap ℝ ℂ))
    rw [Matrix.map_mul, Matrix.toLin'_mul]
    rfl

/-- Spin one, written out: the rotation `R` sends the spin state `w` to `R w`. -/
theorem vectorSpin_apply (R : Matrix.orthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℂ) :
    vectorSpin R w = (R : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) *ᵥ w :=
  rfl

/-- If the spin states keep their length when the particle at rest is turned, the sum of
`‖ψ(p)‖²` over the points of the mass shell is the same in every frame.

Kept for compatibility. The sum runs over the uncountably many points of the shell with
equal weight, so for every smooth wave packet both sides are zero. It says something only
about wave functions that are nonzero at countably many momenta. The physical statement,
with the integral `∫ ‖ψ(p)‖² d³p / E`, is `massiveParticle_total_probability`. -/
theorem massiveParticle_total_weight (hm : 0 < m) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (D : MulAction.stabilizer timeKeeping (rest hm) →* Module.End ℂ V)
    (hD : ∀ h v, ‖D h v‖ = ‖v‖) (Λ : timeKeeping) (ψ : Shell m → V) :
    ∑' p, ‖massiveParticle hm D Λ ψ p‖ ^ 2 = ∑' p, ‖ψ p‖ ^ 2 :=
  induced_total_weight (rest hm) (boostFrame hm) (boostFrame_rest hm) D hD Λ ψ

end Particle

/-! ## The integral over the mass shell -/

section Measure

open MeasureTheory


variable {m : ℝ}

/-- The energy `√(m² + |v|²)` of a particle of mass `m` with momentum `v`. -/
def energyOf (m : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))

theorem energyOf_pos (hm : 0 < m) (v : Fin 3 → ℝ) : 0 < energyOf m v :=
  Real.sqrt_pos.2 (by positivity)

theorem energyOf_sq (m : ℝ) (v : Fin 3 → ℝ) :
    energyOf m v ^ 2 = m ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- The three components of the momentum, without the energy. -/
def spatial (p : Fin 4 → ℝ) : Fin 3 → ℝ := ![p 1, p 2, p 3]

/-- The point of the mass shell with momentum `v`. -/
def shellPoint (hm : 0 < m) (v : Fin 3 → ℝ) : Shell m where
  momentum := ![energyOf m v, v 0, v 1, v 2]
  on_shell := by
    simp only [interval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [energyOf_sq]
    ring
  energy_pos := by simpa using energyOf_pos hm v

theorem spatial_shellPoint (hm : 0 < m) (v : Fin 3 → ℝ) :
    spatial (shellPoint hm v).momentum = v := by
  funext i
  fin_cases i <;> rfl

/-- On the upper shell the energy is fixed by the momentum. -/
theorem Shell.energy_eq (p : Shell m) : p.momentum 0 = energyOf m (spatial p.momentum) := by
  have h := p.on_shell
  have h0 := p.energy_pos
  unfold interval at h
  unfold energyOf spatial
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos h0]
  linarith

theorem shellPoint_spatial (hm : 0 < m) (p : Shell m) :
    shellPoint hm (spatial p.momentum) = p := by
  apply Shell.ext
  funext i
  fin_cases i
  · exact (Shell.energy_eq p).symm
  · rfl
  · rfl
  · rfl

/-- The mass shell, labeled by the momentum alone. -/
def shellEquiv (hm : 0 < m) : Shell m ≃ (Fin 3 → ℝ) where
  toFun p := spatial p.momentum
  invFun := shellPoint hm
  left_inv := shellPoint_spatial hm
  right_inv := spatial_shellPoint hm

/-- A change of frame, seen on the momentum alone. -/
def shellFlow (hm : 0 < m) (Λ : timeKeeping) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  spatial (Λ • shellPoint hm v).momentum

theorem shellPoint_shellFlow (hm : 0 < m) (Λ : timeKeeping) (v : Fin 3 → ℝ) :
    shellPoint hm (shellFlow hm Λ v) = Λ • shellPoint hm v :=
  shellPoint_spatial hm _

theorem shellFlow_injective (hm : 0 < m) (Λ : timeKeeping) :
    Function.Injective (shellFlow hm Λ) := by
  intro v w h
  have h2 := congrArg (shellPoint hm) h
  rw [shellPoint_shellFlow, shellPoint_shellFlow, smul_left_cancel_iff] at h2
  rw [← spatial_shellPoint hm v, ← spatial_shellPoint hm w, h2]

theorem shellFlow_surjective (hm : 0 < m) (Λ : timeKeeping) :
    Function.Surjective (shellFlow hm Λ) := by
  intro w
  refine ⟨spatial (Λ⁻¹ • shellPoint hm w).momentum, ?_⟩
  unfold shellFlow
  rw [shellPoint_spatial, smul_inv_smul, spatial_shellPoint]

/-- `shellFlow`, written out. -/
theorem shellFlow_eq (hm : 0 < m) (Λ : timeKeeping) :
    shellFlow hm Λ = fun v i => toMatrix Λ i.succ 0 * energyOf m v
      + ∑ k : Fin 3, toMatrix Λ i.succ k.succ * v k := by
  funext v i
  fin_cases i <;>
    simp [shellFlow, spatial, shellPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three] <;> ring

/-- One component of the momentum, as a linear map. -/
abbrev proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- Away from zero energy the derivative also works at mass zero. -/
theorem energy_gradient (v : Fin 3 → ℝ) (hE : 0 < energyOf m v) :
    ∃ E' : (Fin 3 → ℝ) →L[ℝ] ℝ, HasFDerivAt (energyOf m) E' v ∧
      ∀ k, E' (Pi.single k 1) = v k / energyOf m v := by
  have hs : HasFDerivAt (fun w : Fin 3 → ℝ => m ^ 2 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))
      ((2 * v 0) • proj3 0 + (2 * v 1) • proj3 1 + (2 * v 2) • proj3 2) v := by
    have h : ∀ i : Fin 3, HasFDerivAt (fun w : Fin 3 → ℝ => w i ^ 2) ((2 * v i) • proj3 i) v := by
      intro i
      have := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i v).pow 2
      simpa [pow_one, mul_comm] using this
    exact (((h 0).add (h 1)).add (h 2)).const_add _
  have hne : m ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mp hE).ne'
  refine ⟨_, hs.sqrt hne, ?_⟩
  intro k
  unfold energyOf at hE ⊢
  fin_cases k <;> simp <;> field_simp

/-- The energy, as a function of the momentum, has a derivative. -/
theorem hasFDerivAt_energyOf (hm : 0 < m) (v : Fin 3 → ℝ) :
    ∃ E' : (Fin 3 → ℝ) →L[ℝ] ℝ, HasFDerivAt (energyOf m) E' v ∧
      ∀ k, E' (Pi.single k 1) = v k / energyOf m v :=
  energy_gradient v (energyOf_pos hm v)

/-! ### The Jacobian of a change of frame on the mass shell -/

/-- **The determinant of a matrix plus a column times a row.** For any 4×4 matrix `A` and any
`u`, the 3×3 matrix `A_{ik} + A_{i0} u_k` (with `i, k` running over space) has determinant
`adj(A)₀₀ - Σ_k u_k adj(A)_{k0}`. This is expansion along a row, written out. -/
theorem det_space_block_update (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    (Matrix.of fun i k : Fin 3 => A i.succ k.succ + A i.succ 0 * u k).det
      = A.adjugate 0 0 - ∑ k : Fin 3, u k * A.adjugate k.succ 0 := by
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.sum_univ_three, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- The adjugate of a change of frame is its determinant times its inverse. -/
theorem IsFrame.adjugate_eq {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame A) :
    A.adjugate = A.det • frameInv A := by
  calc A.adjugate = A.adjugate * (A * frameInv A) := by rw [h.mul_inv, Matrix.mul_one]
    _ = (A.adjugate * A) * frameInv A := by rw [Matrix.mul_assoc]
    _ = A.det • frameInv A := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

/-- The first column of the inverse of a matrix, below the top entry. -/
theorem frameInv_succ_zero (A : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 3) :
    frameInv A k.succ 0 = -A 0 k.succ := by
  fin_cases k <;>
    simp [frameInv, Matrix.mul_apply, Fin.sum_univ_four, Gauge.metric, Matrix.vecMul,
      dotProduct]

/-- A change of frame has determinant `1` or `-1`. -/
theorem IsFrame.abs_det {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame A) : |A.det| = 1 := by
  have h1 := congrArg Matrix.det h.eq
  have hη : (Gauge.metric).det = -1 := by
    rw [metric_eq_diagonal, Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hη] at h1
  have h2 : A.det * A.det = 1 := by linarith
  have h3 : |A.det| * |A.det| = 1 := by rw [← abs_mul, h2, abs_one]
  nlinarith [abs_nonneg A.det]

/-- The energy after a change of frame, written out. -/
theorem energyOf_shellFlow (hm : 0 < m) (Λ : timeKeeping) (v : Fin 3 → ℝ) :
    energyOf m (shellFlow hm Λ v) = toMatrix Λ 0 0 * energyOf m v
      + ∑ k : Fin 3, toMatrix Λ 0 k.succ * v k := by
  have h : energyOf m (shellFlow hm Λ v) = (Λ • shellPoint hm v).momentum 0 :=
    (Shell.energy_eq _).symm
  rw [h]
  simp [shellPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- The spatial Jacobian at a positive-energy point, for either kind of shell.
Only the time component and its positivity are needed at the chosen point. -/
theorem momentum_jacobian (Λ : timeKeeping) (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (v : Fin 3 → ℝ)
    (hv : 0 < energyOf m v) (hout : 0 < energyOf m (F v))
    (space : F = fun w i => toMatrix Λ i.succ 0 * energyOf m w
      + ∑ k : Fin 3, toMatrix Λ i.succ k.succ * w k)
    (time : energyOf m (F v) = toMatrix Λ 0 0 * energyOf m v
      + ∑ k : Fin 3, toMatrix Λ 0 k.succ * v k) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), HasFDerivAt F L v ∧
      |L.det| = energyOf m (F v) / energyOf m v := by
  obtain ⟨E', hE, hE'⟩ := energy_gradient v hv
  set A := toMatrix Λ
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i => A i.succ 0 • E' + ∑ k : Fin 3, A i.succ k.succ • proj3 k
  have hL : HasFDerivAt F L v := by
    rw [space]
    refine hasFDerivAt_pi.2 fun i => ?_
    refine (hE.const_mul (A i.succ 0)).add (HasFDerivAt.fun_sum fun k _ => ?_)
    exact (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) k v).const_mul _
  refine ⟨L, hL, ?_⟩
  have hmat : LinearMap.toMatrix' (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      = Matrix.of fun i k : Fin 3 => A i.succ k.succ + A i.succ 0 * (v k / energyOf m v) := by
    ext i k
    simp [L, LinearMap.toMatrix'_apply, hE', Pi.single_apply]
    ring
  have hdet : L.det = A.det * (energyOf m (F v) / energyOf m v) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hmat, det_space_block_update,
      (isFrame_toMatrix Λ).adjugate_eq, time]
    simp only [Matrix.smul_apply, smul_eq_mul, frameInv_zero_zero, frameInv_succ_zero]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    field_simp
    ring
  rw [hdet, abs_mul, (isFrame_toMatrix Λ).abs_det, one_mul, abs_of_pos]
  exact div_pos hout hv

/-- **The Jacobian of a change of frame on the mass shell.** Label the shell by the momentum
`v`. The change of frame `Λ` moves `v` to `shellFlow Λ v`. This map has a derivative, and the
size of its Jacobian determinant is the ratio of the energies after and before. -/
theorem shellFlow_jacobian (hm : 0 < m) (Λ : timeKeeping) (v : Fin 3 → ℝ) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), HasFDerivAt (shellFlow hm Λ) L v ∧
      |L.det| = energyOf m (shellFlow hm Λ v) / energyOf m v :=
  momentum_jacobian Λ _ v (energyOf_pos hm v) (energyOf_pos hm _)
    (shellFlow_eq hm Λ) (energyOf_shellFlow hm Λ v)

/-! ### The measure `d³p / E` is the same in every frame -/

/-- **The measure `d³p / E` is unchanged by a change of frame.** Label the mass shell by the
momentum `v` and weigh each momentum by one over its energy. For every function `g` on the
mass shell, integrating `g` after a time-keeping change of frame `Λ` gives the same result as
integrating `g` itself. This is the standard fact that `d³p / E` is Lorentz invariant
(Weinberg, The Quantum Theory of Fields, Volume I, section 2.5). The proof is the change of
variables formula, with the Jacobian of `shellFlow_jacobian`. When the integral does not
converge, Lean reads both sides as zero, so `integrable_shell_invariant` is the companion. -/
theorem integral_shell_invariant (hm : 0 < m) (Λ : timeKeeping) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Shell m → F) :
    ∫ v, (energyOf m v)⁻¹ • g (Λ • shellPoint hm v)
      = ∫ v, (energyOf m v)⁻¹ • g (shellPoint hm v) := by
  choose L hL hdet using shellFlow_jacobian hm Λ
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun v _ => (hL v).hasFDerivWithinAt) (shellFlow_injective hm Λ).injOn
    (fun w => (energyOf m w)⁻¹ • g (shellPoint hm w))
  rw [Set.image_univ, (shellFlow_surjective hm Λ).range_eq, Measure.restrict_univ] at h
  rw [h]
  congr 1
  funext v
  rw [hdet, shellPoint_shellFlow, smul_smul]
  congr 1
  have h1 := energyOf_pos hm (shellFlow hm Λ v)
  have h2 := energyOf_pos hm v
  field_simp

/-- **Integrability is unchanged as well.** A function on the mass shell can be integrated
against `d³p / E` after a change of frame exactly when it can be before. -/
theorem integrable_shell_invariant (hm : 0 < m) (Λ : timeKeeping) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Shell m → F) :
    Integrable (fun v => (energyOf m v)⁻¹ • g (Λ • shellPoint hm v))
      ↔ Integrable (fun v => (energyOf m v)⁻¹ • g (shellPoint hm v)) := by
  choose L hL hdet using shellFlow_jacobian hm Λ
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun v _ => (hL v).hasFDerivWithinAt) (shellFlow_injective hm Λ).injOn
    (fun w => (energyOf m w)⁻¹ • g (shellPoint hm w))
  rw [Set.image_univ, (shellFlow_surjective hm Λ).range_eq, integrableOn_univ,
    integrableOn_univ] at h
  rw [h]
  have e : (fun v => |(L v).det| • (energyOf m (shellFlow hm Λ v))⁻¹
      • g (shellPoint hm (shellFlow hm Λ v)))
      = fun v => (energyOf m v)⁻¹ • g (Λ • shellPoint hm v) := by
    funext v
    rw [hdet, shellPoint_shellFlow, smul_smul]
    congr 1
    have h1 := energyOf_pos hm (shellFlow hm Λ v)
    have h2 := energyOf_pos hm v
    field_simp
  rw [e]

end Measure

section Probability

open MeasureTheory

variable {m : ℝ}

/-- The size of the moved wave function at a point is the size of the old one at the point
the change of frame came from. -/
theorem norm_massiveParticle (hm : 0 < m) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (D : MulAction.stabilizer timeKeeping (rest hm) →* Module.End ℂ V)
    (hD : ∀ h v, ‖D h v‖ = ‖v‖) (Λ : timeKeeping) (ψ : Shell m → V) (p : Shell m) :
    ‖massiveParticle hm D Λ ψ p‖ = ‖ψ (Λ⁻¹ • p)‖ := by
  show ‖induced (rest hm) (boostFrame hm) (boostFrame_rest hm) D Λ ψ p‖ = _
  rw [induced_apply, hD]

/-- **Total probability is kept.** Suppose the spin states keep their length when the particle
at rest is turned. Then the total probability `∫ |ψ(p)|² d³p / E` of a wave function over the
mass shell is the same in every frame. This is the integral over the mass shell that physics
uses, so it covers smooth wave packets. -/
theorem massiveParticle_total_probability (hm : 0 < m) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (D : MulAction.stabilizer timeKeeping (rest hm) →* Module.End ℂ V)
    (hD : ∀ h v, ‖D h v‖ = ‖v‖) (Λ : timeKeeping) (ψ : Shell m → V) :
    ∫ v, (energyOf m v)⁻¹ * ‖massiveParticle hm D Λ ψ (shellPoint hm v)‖ ^ 2
      = ∫ v, (energyOf m v)⁻¹ * ‖ψ (shellPoint hm v)‖ ^ 2 := by
  simp_rw [norm_massiveParticle hm D hD]
  exact integral_shell_invariant hm Λ⁻¹ (fun p => ‖ψ p‖ ^ 2)

/-- **Finite total probability is kept.** A wave function has a finite total probability
`∫ |ψ(p)|² d³p / E` after a change of frame exactly when it had one before. -/
theorem massiveParticle_integrable_iff (hm : 0 < m) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (D : MulAction.stabilizer timeKeeping (rest hm) →* Module.End ℂ V)
    (hD : ∀ h v, ‖D h v‖ = ‖v‖) (Λ : timeKeeping) (ψ : Shell m → V) :
    Integrable (fun v => (energyOf m v)⁻¹ * ‖massiveParticle hm D Λ ψ (shellPoint hm v)‖ ^ 2)
      ↔ Integrable (fun v => (energyOf m v)⁻¹ * ‖ψ (shellPoint hm v)‖ ^ 2) := by
  simp_rw [norm_massiveParticle hm D hD]
  exact integrable_shell_invariant hm Λ⁻¹ (fun p => ‖ψ p‖ ^ 2)

end Probability

/-! ## Without mass: the moves of a flat plane -/

section Massless

/-- The rotation of space about the z axis by the angle `θ`. -/
def rotZ (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, Real.cos θ, -Real.sin θ, 0; 0, Real.sin θ, Real.cos θ, 0; 0, 0, 0, 1]

/-- The rotation about the z axis is a change of frame. -/
theorem rotZ_isFrame (θ : ℝ) : IsFrame (rotZ θ) := by
  unfold IsFrame
  ext i j
  rw [frame_entry]
  fin_cases i <;> fin_cases j <;> simp [rotZ, Gauge.metric] <;>
    first
    | ring1
    | linear_combination Real.cos_sq_add_sin_sq θ

/-- Turning by nothing changes nothing. -/
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

/-- Two turns about the z axis make one turn. The angles add. -/
theorem rotZ_mul (θ φ : ℝ) : rotZ θ * rotZ φ = rotZ (θ + φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring

/-- The rotation about the z axis leaves the momentum of a light ray along z alone. -/
theorem rotZ_fixes_momentum (θ : ℝ) : rotZ θ *ᵥ Gauge.q = Gauge.q := by
  ext i
  rw [mulVec_apply4]
  fin_cases i <;> simp [rotZ, Gauge.q]

/-- **Turning a shift.** Turn back, shift, and turn forward: the result is a shift again, by
the turned pair of amounts. This is how the shifts of a flat plane respond to its
rotations. -/
theorem rotZ_conj_shift (θ a b : ℝ) :
    rotZ θ * Gauge.shiftFrame a b * rotZ (-θ)
      = Gauge.shiftFrame (a * Real.cos θ - b * Real.sin θ)
          (a * Real.sin θ + b * Real.cos θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Gauge.shiftFrame, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first
    | ring1
    | linear_combination Real.cos_sq_add_sin_sq θ
    | linear_combination (-1 : ℝ) * Real.cos_sq_add_sin_sq θ
    | linear_combination ((a ^ 2 + b ^ 2) / 2) * Real.cos_sq_add_sin_sq θ
    | linear_combination (-(a ^ 2 + b ^ 2) / 2) * Real.cos_sq_add_sin_sq θ
    | linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq θ
    | linear_combination (-(a ^ 2 + b ^ 2)) * Real.cos_sq_add_sin_sq θ

/-- A move of the plane: turn by `θ`, then shift by `a` and `b`. As a change of frame it is
the rotation about z followed by the two sideways shifts of `Gauge.lean`. -/
def planeMotion (a b θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Gauge.shiftFrame a b * rotZ θ

/-- Every move of the plane is a change of frame. -/
theorem planeMotion_isFrame (a b θ : ℝ) : IsFrame (planeMotion a b θ) :=
  (show IsFrame (Gauge.shiftFrame a b) from Gauge.shiftFrame_lorentz a b).mul (rotZ_isFrame θ)

/-- **The moves of the plane leave the light ray alone.** The momentum `(1, 0, 0, 1)` of a
massless particle that travels along z is not changed. -/
theorem planeMotion_fixes_momentum (a b θ : ℝ) : planeMotion a b θ *ᵥ Gauge.q = Gauge.q := by
  unfold planeMotion
  rw [← Matrix.mulVec_mulVec, rotZ_fixes_momentum, Gauge.shiftFrame_fixes_momentum]

/-- The moves of the plane keep the direction of time. -/
theorem planeMotion_time (a b θ : ℝ) : 0 < planeMotion a b θ 0 0 := by
  have h : planeMotion a b θ 0 0 = 1 + (a ^ 2 + b ^ 2) / 2 := by
    simp [planeMotion, Gauge.shiftFrame, rotZ, Matrix.mul_apply, Fin.sum_univ_four]
  rw [h]
  positivity

/-- **The rule for the moves of a flat plane.** Two moves in a row make one move. The angles
add, and the second shift is turned by the first angle before it is added. This is the group
law of the rotations and shifts of a plane. It is the little group of a massless
particle. -/
theorem planeMotion_mul (a b θ a' b' θ' : ℝ) :
    planeMotion a b θ * planeMotion a' b' θ'
      = planeMotion (a + (a' * Real.cos θ - b' * Real.sin θ))
          (b + (a' * Real.sin θ + b' * Real.cos θ)) (θ + θ') := by
  have h1 : rotZ θ * Gauge.shiftFrame a' b'
      = Gauge.shiftFrame (a' * Real.cos θ - b' * Real.sin θ)
          (a' * Real.sin θ + b' * Real.cos θ) * rotZ θ := by
    rw [← rotZ_conj_shift θ a' b', Matrix.mul_assoc, rotZ_mul, neg_add_cancel, rotZ_zero,
      Matrix.mul_one]
  unfold planeMotion
  calc Gauge.shiftFrame a b * rotZ θ * (Gauge.shiftFrame a' b' * rotZ θ')
      = Gauge.shiftFrame a b * (rotZ θ * Gauge.shiftFrame a' b') * rotZ θ' := by
        simp only [Matrix.mul_assoc]
    _ = Gauge.shiftFrame a b * Gauge.shiftFrame (a' * Real.cos θ - b' * Real.sin θ)
          (a' * Real.sin θ + b' * Real.cos θ) * (rotZ θ * rotZ θ') := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = Gauge.shiftFrame (a + (a' * Real.cos θ - b' * Real.sin θ))
          (b + (a' * Real.sin θ + b' * Real.cos θ)) * rotZ (θ + θ') := by
        rw [Gauge.shiftFrame_mul, rotZ_mul]

/-- The move that does nothing. -/
theorem planeMotion_zero : planeMotion 0 0 0 = 1 := by
  unfold planeMotion
  rw [Gauge.shiftFrame_zero, rotZ_zero, Matrix.one_mul]

/-- The momentum of a light ray along z, as a point of the mass shell for mass zero. -/
def lightRay : Shell 0 where
  momentum := Gauge.q
  on_shell := by simp [interval, Gauge.q]
  energy_pos := by simp [Gauge.q]

/-- **The moves of the plane lie in the little group of the light ray.** Each is a
time-keeping change of frame that leaves the momentum of the light ray alone. -/
theorem planeMotion_mem_stabilizer (a b θ : ℝ) :
    mkFrame (planeMotion a b θ) (planeMotion_isFrame a b θ) (planeMotion_time a b θ)
      ∈ MulAction.stabilizer timeKeeping lightRay :=
  MulAction.mem_stabilizer_iff.mpr (Shell.ext (planeMotion_fixes_momentum a b θ))

end Massless

end

end FromAxioms.Wigner
