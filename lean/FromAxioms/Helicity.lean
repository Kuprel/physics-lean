import Mathlib
import FromAxioms.Spin
import FromAxioms.Gauge
import FromAxioms.Wigner

/-!
# A massless particle has two states of helicity

Published sources: E. P. Wigner, "On unitary representations of the inhomogeneous Lorentz
group", Annals of Mathematics 40 (1939) 149-204; S. Weinberg, The Quantum Theory of Fields,
Volume I (Cambridge University Press, 1995), section 2.5 (massless particle states, the little
group ISO(2) and helicity) and section 2.6 (a mirror reverses helicity).

Step 7 of the page says that a particle with mass and spin `s` has `2 s + 1` states, while a
particle without mass has two, however large its spin: the spin points along the motion or
against it. `Spin.little_group_massless` found the generators that are left over for a light
ray, one turn and two sideways shifts, and `Spin.translations_act_trivially` showed that on
finitely many states the shifts must act as zero. This file builds the particle that those
rules describe.

## The little group of a light ray

* `light_ray_little_group`: a change of frame that leaves the momentum `(1, 0, 0, 1)` of a
  light ray alone is a move of the plane (a sideways shift after a turn about `z`), perhaps
  followed by the mirror `y ↦ -y`. With determinant one there is no mirror
  (`light_ray_little_group_proper`). This is the group form of `Spin.little_group_massless`,
  and it is the step that `Wigner.lean` lists as missing.
* `light_ray_keeps_time`: such a change of frame never reverses time.
* `littleGroup`, `fullLittleGroup`: the little group as a group, without and with mirrors.
  `exists_move` and `exists_moveM` list every element.

## One state: helicity

* `helicity n`: for every whole number `n`, a representation of the little group by numbers
  of size one. The shifts act as nothing (`helicity_shift`) and the turn by `θ` acts as
  `exp(-i n θ)` (`helicity_rotation`): the state has helicity `n`.
* `character_kills_shifts`: every representation by numbers sends the shifts to `1`. No
  continuity is needed.
* `character_eq_helicity`: every representation by numbers that is differentiable in the
  angle of the turn is `helicity n` for one whole number `n`.

## Two states: the mirror

* `mirror_flips_helicity`: the mirror turns a state of helicity `h` into one of helicity `-h`.
* `two_states`, `two_le_finrank`: so with mirrors a state of helicity `h ≠ 0` comes with a
  second, independent state.
* `helicity_pair_invariant`, `finrank_eq_two`: when the shifts act as nothing, the two states
  span a piece that the group keeps. So a representation that cannot be split and holds a
  state of helicity `h ≠ 0` has exactly two dimensions.
* `twoState`, `twoState_spec`, `twoState_unitary`: two states are enough. This is the
  representation by unitary 2×2 matrices. For `n ≠ 0` it cannot be split
  (`twoStateRep_irreducible`), so the premises of `finrank_eq_two` can all hold
  (`twoStateRep_meets_finrank_eq_two`).
* `helicity_is_whole`: helicity is a whole number, because a full turn does nothing.

## The particle

* `nullBoost`, `nullFrame_smul`: a standard boost that carries the light ray to every
  massless momentum. So the massless momenta form one family (`null_shell_is_one_orbit`).
* `masslessParticle`: Wigner's construction of `Wigner.lean`, run on the massless momenta
  with the two-state representation. `massless_two_helicities` and `masslessParticle_single`
  say what it does.

## Spin two

* `graviton_states`, `graviton_independent`, `graviton_matches_twoState`, `graviton_shift`:
  the polarization tensor made of two copies of `Gauge.pol`, and its complex conjugate, have
  helicity `+2` and `-2`. The mirror trades them, as in `twoState 2`, and a shift only adds
  terms along the momentum. These are the two states of the graviton.
* `massive_spin_states`, `massive_spin_two`: a particle with mass and spin `s` has the
  `2 s + 1` independent states of the ladder. For spin 2 that is five, so at least five
  dimensions.

## What is not proved here

* `helicity_pair_invariant` and `finrank_eq_two` take as a named assumption that the shifts
  act as nothing. For one state this is proved for the group (`character_kills_shifts`). For
  many states it is proved only for the generators (`Spin.translations_act_trivially`).
* Half-whole helicities, such as those of a neutrino, need the group of complex 2×2 matrices
  of determinant one in place of the changes of frame. That group is not set up here.
* As in `Wigner.lean`, the wave functions are plain functions on the massless momenta. The
  integral over them, which makes the action unitary, is not built.
* That every massless particle arises in this way is the second half of Wigner's theorem.
* `character_eq_helicity` assumes differentiability in the angle, where Wigner assumes only
  continuity. A helicity state in a general representation is assumed, not derived.
* For spin 2 with mass, exactly five states for an indivisible particle is not proved: that
  needs the span of the ladder to be closed under raising.
* That the shift terms of `graviton_shift` drop out of every chance is not proved here.
-/

namespace FromAxioms.Helicity

open Matrix
open Complex (I)

noncomputable section

/-! ## The mirror and the determinant -/

/-- The mirror image that sends `y` to `-y` and leaves `t`, `x` and `z` alone. -/
def mirror : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, -1, 1]

/-- The mirror is a change of frame. -/
theorem mirror_isFrame : Wigner.IsFrame mirror := by
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  fin_cases i <;> fin_cases j <;> simp [mirror, Gauge.metric]

/-- The mirror keeps the direction of time. -/
theorem mirror_time : 0 < mirror 0 0 := by
  simp [mirror]

/-- The mirror leaves the light ray along `z` alone. -/
theorem mirror_fixes_momentum : mirror *ᵥ Gauge.q = Gauge.q := by
  ext i
  fin_cases i <;> simp [mirror, Gauge.q, Matrix.mulVec_diagonal]

/-- The mirror has determinant `-1`. -/
theorem det_mirror : mirror.det = -1 := by
  simp [mirror, Matrix.det_diagonal, Fin.prod_univ_four]

/-- Two mirrors in a row do nothing. -/
theorem mirror_mul_mirror : mirror * mirror = 1 := by
  rw [mirror, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Seen in the mirror, a turn about `z` goes the other way. -/
theorem mirror_rotZ (θ : ℝ) : mirror * Wigner.rotZ θ * mirror = Wigner.rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirror, Wigner.rotZ, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Seen in the mirror, a sideways shift by `a` and `b` is the shift by `a` and `-b`. -/
theorem mirror_shiftFrame (a b : ℝ) :
    mirror * Gauge.shiftFrame a b * mirror = Gauge.shiftFrame a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirror, Gauge.shiftFrame, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The metric has determinant `-1`. -/
theorem det_metric : (Gauge.metric).det = -1 := by
  rw [Wigner.metric_eq_diagonal]
  simp [Matrix.det_diagonal, Fin.prod_univ_four]

/-- A change of frame has determinant `1` or `-1`: its square is `1`. -/
theorem det_sq_of_isFrame {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : Wigner.IsFrame Λ) :
    Λ.det ^ 2 = 1 := by
  have e := congrArg Matrix.det h.eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_metric] at e
  linear_combination -e

/-- A change of frame that is the square of another change of frame has determinant `1`. -/
theorem det_eq_one_of_sq {Λ M : Matrix (Fin 4) (Fin 4) ℝ} (h : Wigner.IsFrame Λ)
    (hM : Λ = M * M) : Λ.det = 1 := by
  have h1 := det_sq_of_isFrame h
  have h2 : 0 ≤ Λ.det := by
    rw [hM, Matrix.det_mul]
    exact mul_self_nonneg _
  nlinarith

/-- The sideways shifts have determinant `1`. -/
theorem det_shiftFrame (a b : ℝ) : (Gauge.shiftFrame a b).det = 1 :=
  det_eq_one_of_sq (M := Gauge.shiftFrame (a / 2) (b / 2)) (Gauge.shiftFrame_lorentz a b)
    (by rw [Gauge.shiftFrame_mul]; congr 1 <;> ring)

/-- The turns about `z` have determinant `1`. -/
theorem det_rotZ (θ : ℝ) : (Wigner.rotZ θ).det = 1 :=
  det_eq_one_of_sq (M := Wigner.rotZ (θ / 2)) (Wigner.rotZ_isFrame θ)
    (by rw [Wigner.rotZ_mul]; congr 1; ring)

/-- The moves of the plane have determinant `1`. -/
theorem det_planeMotion (a b θ : ℝ) : (Wigner.planeMotion a b θ).det = 1 := by
  rw [Wigner.planeMotion, Matrix.det_mul, det_shiftFrame, det_rotZ, one_mul]

/-! ## The little group of a light ray -/

/-- A point of the unit circle is `(cos θ, sin θ)` for some angle `θ`. -/
theorem exists_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hn : ‖(c : ℂ) + (s : ℂ) * I‖ = 1 := by
    rw [Complex.norm_add_mul_I, h, Real.sqrt_one]
  refine ⟨Complex.arg ((c : ℂ) + (s : ℂ) * I), ?_, ?_⟩
  · have h1 := Complex.norm_mul_cos_arg ((c : ℂ) + (s : ℂ) * I)
    rw [hn, one_mul] at h1
    simpa using h1
  · have h1 := Complex.norm_mul_sin_arg ((c : ℂ) + (s : ℂ) * I)
    rw [hn, one_mul] at h1
    simpa using h1

/-- **The changes of frame that keep a light ray.** Let `Λ` be a change of frame that leaves
the momentum `q = (1, 0, 0, 1)` of a light ray moving along `z` alone. Then `Λ` is a move of
the plane: a turn by some angle `θ` about `z` followed by a sideways shift by `a` and `b`.
Perhaps it is also followed by the mirror `y ↦ -y`, which is a mirror of space composed with
a half turn about `y`. This is the group ISO(2) of Wigner (1939), with mirrors allowed. -/
theorem light_ray_little_group {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Wigner.IsFrame Λ)
    (hq : Λ *ᵥ Gauge.q = Gauge.q) :
    ∃ a b θ : ℝ, Λ = Wigner.planeMotion a b θ ∨ Λ = Wigner.planeMotion a b θ * mirror := by
  -- the light ray is left alone: column 0 plus column 3 is `q`
  have hcol : ∀ i : Fin 4, Λ i 0 + Λ i 3 = Gauge.q i := by
    intro i
    have h := congrFun hq i
    rw [Wigner.mulVec_apply4] at h
    rw [← h]
    simp [Gauge.q]
  have k03 : Λ 0 3 = 1 - Λ 0 0 := by have := hcol 0; simp [Gauge.q] at this; linarith
  have k13 : Λ 1 3 = -Λ 1 0 := by have := hcol 1; simp [Gauge.q] at this; linarith
  have k23 : Λ 2 3 = -Λ 2 0 := by have := hcol 2; simp [Gauge.q] at this; linarith
  have k33 : Λ 3 3 = 1 - Λ 3 0 := by have := hcol 3; simp [Gauge.q] at this; linarith
  -- two entries of `Λᵀ η Λ = η`
  have e00 := congrFun (congrFun hΛ.eq 0) 0
  have e03 := congrFun (congrFun hΛ.eq 0) 3
  rw [Wigner.frame_entry] at e00 e03
  have m00 : Gauge.metric 0 0 = -1 := by simp [Gauge.metric]
  have m03 : Gauge.metric 0 3 = 0 := by simp [Gauge.metric]
  rw [m00] at e00
  rw [m03, k03, k13, k23, k33] at e03
  have t0 : Λ 0 0 = 1 + Λ 3 0 := by linear_combination -e00 - e03
  have t3 : Λ 3 0 = (Λ 1 0 ^ 2 + Λ 2 0 ^ 2) / 2 := by
    linear_combination (-1 / 2 : ℝ) * e00 - (1 / 2 : ℝ) * (Λ 0 0 + 1 + Λ 3 0) * t0
  -- undo the shift that the first column shows
  obtain ⟨M, hM⟩ : ∃ M, M = Gauge.shiftFrame (Λ 1 0) (Λ 2 0) * Λ := ⟨_, rfl⟩
  have hMframe : Wigner.IsFrame M := by
    rw [hM]
    exact (show Wigner.IsFrame (Gauge.shiftFrame _ _) from Gauge.shiftFrame_lorentz _ _).mul hΛ
  have hcol0 : Λ *ᵥ ![(1 : ℝ), 0, 0, 0]
      = ![1 + (Λ 1 0 ^ 2 + Λ 2 0 ^ 2) / 2, Λ 1 0, Λ 2 0, (Λ 1 0 ^ 2 + Λ 2 0 ^ 2) / 2] := by
    ext i
    rw [Wigner.mulVec_apply4]
    fin_cases i <;> simp
    · rw [t0, t3]
    · rw [t3]
  have hMrest : M *ᵥ ![(1 : ℝ), 0, 0, 0] = ![1, 0, 0, 0] := by
    rw [hM, ← Matrix.mulVec_mulVec, hcol0]
    ext i
    rw [Wigner.mulVec_apply4]
    fin_cases i <;> simp [Gauge.shiftFrame] <;> ring
  have hMq : M *ᵥ Gauge.q = Gauge.q := by
    rw [hM, ← Matrix.mulVec_mulVec, hq, Gauge.shiftFrame_fixes_momentum]
  obtain ⟨R, hR, hMR⟩ := (Wigner.little_group_iff one_ne_zero M).mp ⟨hMframe, hMrest⟩
  have hΛM : Λ = Gauge.shiftFrame (-(Λ 1 0)) (-(Λ 2 0)) * Wigner.embed R := by
    rw [← hMR, hM, ← Matrix.mul_assoc, Gauge.shiftFrame_inv_left, Matrix.one_mul]
  -- the space block turns the plane and leaves `z` alone
  have hRq : Wigner.embed R *ᵥ Gauge.q = Gauge.q := hMR ▸ hMq
  have r02 : R 0 2 = 0 := by
    have h := congrFun hRq 1
    rw [Wigner.mulVec_apply4] at h
    simpa [Wigner.embed, Gauge.q] using h
  have r12 : R 1 2 = 0 := by
    have h := congrFun hRq 2
    rw [Wigner.mulVec_apply4] at h
    simpa [Wigner.embed, Gauge.q] using h
  have r22 : R 2 2 = 1 := by
    have h := congrFun hRq 3
    rw [Wigner.mulVec_apply4] at h
    simpa [Wigner.embed, Gauge.q] using h
  have o : ∀ i j : Fin 3, (Rᵀ * R) i j = R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j := by
    intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  have o02 := o 0 2
  have o12 := o 1 2
  have o00 := o 0 0
  have o11 := o 1 1
  have o01 := o 0 1
  rw [hR] at o02 o12 o00 o11 o01
  simp only [r02, r12, r22] at o02 o12
  have r20 : R 2 0 = 0 := by simpa using o02.symm
  have r21 : R 2 1 = 0 := by simpa using o12.symm
  simp only [r20, r21] at o00 o11 o01
  have cs : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by simp at o00; linear_combination -o00
  have c11 : R 0 1 ^ 2 + R 1 1 ^ 2 = 1 := by simp at o11; linear_combination -o11
  have c01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 = 0 := by simp at o01; linear_combination -o01
  obtain ⟨θ, hc, hs⟩ := exists_angle cs
  have key : (R 0 0 * R 1 1 - R 1 0 * R 0 1 - 1) * (R 0 0 * R 1 1 - R 1 0 * R 0 1 + 1) = 0 := by
    linear_combination (R 0 1 ^ 2 + R 1 1 ^ 2) * cs + c11
      - (R 0 0 * R 0 1 + R 1 0 * R 1 1) * c01
  refine ⟨-(Λ 1 0), -(Λ 2 0), θ, ?_⟩
  rcases mul_eq_zero.mp key with h1 | h1
  · -- a turn
    left
    have r11 : R 1 1 = R 0 0 := by
      linear_combination (-R 1 1) * cs + (R 0 0) * h1 + (R 1 0) * c01
    have r01 : R 0 1 = -R 1 0 := by
      linear_combination (-R 0 1) * cs - (R 1 0) * h1 + (R 0 0) * c01
    have hRrot : Wigner.embed R = Wigner.rotZ θ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Wigner.embed, Wigner.rotZ, hc, hs, r02, r12, r22, r20, r21, r11, r01]
    rw [hRrot] at hΛM
    exact hΛM
  · -- a turn and a mirror
    right
    have r11 : R 1 1 = -R 0 0 := by
      linear_combination (-R 1 1) * cs + (R 0 0) * h1 + (R 1 0) * c01
    have r01 : R 0 1 = R 1 0 := by
      linear_combination (-R 0 1) * cs - (R 1 0) * h1 + (R 0 0) * c01
    have hRrot : Wigner.embed R = Wigner.rotZ θ * mirror := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Wigner.embed, Wigner.rotZ, mirror, Matrix.mul_diagonal, hc, hs, r02, r12, r22,
          r20, r21, r11, r01]
    rw [hRrot, ← Matrix.mul_assoc] at hΛM
    exact hΛM

/-- With determinant `1` there is no mirror: the change of frame is a move of the plane. -/
theorem light_ray_little_group_proper {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : Wigner.IsFrame Λ) (hq : Λ *ᵥ Gauge.q = Gauge.q) (hdet : Λ.det = 1) :
    ∃ a b θ : ℝ, Λ = Wigner.planeMotion a b θ := by
  obtain ⟨a, b, θ, h | h⟩ := light_ray_little_group hΛ hq
  · exact ⟨a, b, θ, h⟩
  · rw [h, Matrix.det_mul, det_planeMotion, det_mirror] at hdet
    norm_num at hdet

/-- The time-time entry of a move of the plane. -/
theorem planeMotion_00 (a b θ : ℝ) :
    Wigner.planeMotion a b θ 0 0 = 1 + (a ^ 2 + b ^ 2) / 2 := by
  simp [Wigner.planeMotion, Gauge.shiftFrame, Wigner.rotZ, Matrix.mul_apply, Fin.sum_univ_four]

/-- A change of frame that leaves the light ray alone keeps the direction of time. -/
theorem light_ray_keeps_time {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Wigner.IsFrame Λ)
    (hq : Λ *ᵥ Gauge.q = Gauge.q) : 1 ≤ Λ 0 0 := by
  obtain ⟨a, b, θ, h | h⟩ := light_ray_little_group hΛ hq <;> rw [h]
  · rw [planeMotion_00]
    nlinarith [sq_nonneg a, sq_nonneg b]
  · have e : (Wigner.planeMotion a b θ * mirror) 0 0 = Wigner.planeMotion a b θ 0 0 := by
      simp [mirror, Matrix.mul_diagonal]
    rw [e, planeMotion_00]
    nlinarith [sq_nonneg a, sq_nonneg b]

/-! ## The little group as a group -/

/-- The changes of frame with no mirror in them: those that keep the direction of time and
have determinant `1`. -/
def properFrames : Subgroup Wigner.timeKeeping where
  carrier := {Λ | (Wigner.toMatrix Λ).det = 1}
  mul_mem' := by
    intro a b ha hb
    have ha' : (Wigner.toMatrix a).det = 1 := ha
    have hb' : (Wigner.toMatrix b).det = 1 := hb
    show (Wigner.toMatrix (a * b)).det = 1
    rw [Wigner.toMatrix_mul, Matrix.det_mul, ha', hb', one_mul]
  one_mem' := by
    show (Wigner.toMatrix 1).det = 1
    rw [Wigner.toMatrix_one, Matrix.det_one]
  inv_mem' := by
    intro a ha
    have ha' : (Wigner.toMatrix a).det = 1 := ha
    show (Wigner.toMatrix a⁻¹).det = 1
    rw [Wigner.toMatrix_inv, Matrix.det_nonsing_inv, ha', Ring.inverse_one]

/-- **The little group of the light ray.** The changes of frame with no mirror in them that
leave the light ray along `z` alone. -/
abbrev littleGroup : Subgroup properFrames :=
  MulAction.stabilizer properFrames Wigner.lightRay

/-- The little group of the light ray with the mirror images included. -/
abbrev fullLittleGroup : Subgroup Wigner.timeKeeping :=
  MulAction.stabilizer Wigner.timeKeeping Wigner.lightRay

/-- The matrix of an element of the little group. -/
def mat (g : littleGroup) : Matrix (Fin 4) (Fin 4) ℝ :=
  Wigner.toMatrix ((g : properFrames) : Wigner.timeKeeping)

/-- The matrix of an element of the little group with mirrors. -/
def matM (g : fullLittleGroup) : Matrix (Fin 4) (Fin 4) ℝ :=
  Wigner.toMatrix (g : Wigner.timeKeeping)

@[simp]
theorem mat_one : mat 1 = 1 :=
  rfl

@[simp]
theorem mat_mul (g h : littleGroup) : mat (g * h) = mat g * mat h :=
  rfl

@[simp]
theorem matM_one : matM 1 = 1 :=
  rfl

@[simp]
theorem matM_mul (g h : fullLittleGroup) : matM (g * h) = matM g * matM h :=
  rfl

/-- An element of the little group is known by its matrix. -/
theorem mat_injective : Function.Injective mat :=
  fun _ _ e => Subtype.ext (Subtype.ext (Wigner.toMatrix_injective e))

/-- An element of the little group with mirrors is known by its matrix. -/
theorem matM_injective : Function.Injective matM :=
  fun _ _ e => Subtype.ext (Wigner.toMatrix_injective e)

/-- The matrix of an element of the little group leaves the light ray alone. -/
theorem mat_fixes (g : littleGroup) : mat g *ᵥ Gauge.q = Gauge.q := by
  have h := MulAction.mem_stabilizer_iff.mp g.2
  rw [Subgroup.smul_def] at h
  exact congrArg Wigner.Shell.momentum h

/-- The matrix of an element of the little group with mirrors leaves the light ray alone. -/
theorem matM_fixes (g : fullLittleGroup) : matM g *ᵥ Gauge.q = Gauge.q :=
  congrArg Wigner.Shell.momentum (MulAction.mem_stabilizer_iff.mp g.2)

/-- A move of the plane, as an element of the little group. -/
def move (a b θ : ℝ) : littleGroup :=
  ⟨⟨Wigner.mkFrame (Wigner.planeMotion a b θ) (Wigner.planeMotion_isFrame a b θ)
      (Wigner.planeMotion_time a b θ), det_planeMotion a b θ⟩,
    MulAction.mem_stabilizer_iff.mpr
      (MulAction.mem_stabilizer_iff.mp (Wigner.planeMotion_mem_stabilizer a b θ))⟩

/-- A move of the plane, as an element of the little group with mirrors. -/
def moveM (a b θ : ℝ) : fullLittleGroup :=
  ⟨Wigner.mkFrame (Wigner.planeMotion a b θ) (Wigner.planeMotion_isFrame a b θ)
      (Wigner.planeMotion_time a b θ), Wigner.planeMotion_mem_stabilizer a b θ⟩

/-- The mirror, as an element of the little group with mirrors. -/
def mirrorM : fullLittleGroup :=
  ⟨Wigner.mkFrame mirror mirror_isFrame mirror_time,
    MulAction.mem_stabilizer_iff.mpr (Wigner.Shell.ext mirror_fixes_momentum)⟩

@[simp]
theorem mat_move (a b θ : ℝ) : mat (move a b θ) = Wigner.planeMotion a b θ :=
  rfl

@[simp]
theorem matM_moveM (a b θ : ℝ) : matM (moveM a b θ) = Wigner.planeMotion a b θ :=
  rfl

@[simp]
theorem matM_mirrorM : matM mirrorM = mirror :=
  rfl

/-- Two moves of the plane in a row make one move. -/
theorem move_mul (a b θ a' b' θ' : ℝ) :
    move a b θ * move a' b' θ'
      = move (a + (a' * Real.cos θ - b' * Real.sin θ)) (b + (a' * Real.sin θ + b' * Real.cos θ))
          (θ + θ') :=
  mat_injective (Wigner.planeMotion_mul a b θ a' b' θ')

/-- Two moves of the plane in a row make one move, also with mirrors around. -/
theorem moveM_mul (a b θ a' b' θ' : ℝ) :
    moveM a b θ * moveM a' b' θ'
      = moveM (a + (a' * Real.cos θ - b' * Real.sin θ)) (b + (a' * Real.sin θ + b' * Real.cos θ))
          (θ + θ') :=
  matM_injective (Wigner.planeMotion_mul a b θ a' b' θ')

/-- The move that does nothing. -/
theorem move_zero : move 0 0 0 = 1 :=
  mat_injective Wigner.planeMotion_zero

/-- The move that does nothing, with mirrors around. -/
theorem moveM_zero : moveM 0 0 0 = 1 :=
  matM_injective Wigner.planeMotion_zero

/-- **Every element of the little group is a move of the plane.** -/
theorem exists_move (g : littleGroup) : ∃ a b θ : ℝ, g = move a b θ := by
  obtain ⟨a, b, θ, h⟩ := light_ray_little_group_proper (Wigner.isFrame_toMatrix _)
    (mat_fixes g) (g : properFrames).2
  exact ⟨a, b, θ, mat_injective h⟩

/-- **Every element of the little group with mirrors is a move of the plane, perhaps
followed by the mirror.** -/
theorem exists_moveM (g : fullLittleGroup) :
    ∃ a b θ : ℝ, g = moveM a b θ ∨ g = moveM a b θ * mirrorM := by
  obtain ⟨a, b, θ, h | h⟩ := light_ray_little_group (Wigner.isFrame_toMatrix _) (matM_fixes g)
  · exact ⟨a, b, θ, Or.inl (matM_injective h)⟩
  · exact ⟨a, b, θ, Or.inr (matM_injective h)⟩

/-- Two mirrors in a row do nothing. -/
theorem mirrorM_mul_mirrorM : mirrorM * mirrorM = 1 :=
  matM_injective mirror_mul_mirror

/-- Seen in the mirror, a move of the plane is the move with `b` and the angle reversed. -/
theorem mirrorM_conj (a b θ : ℝ) : mirrorM * moveM a b θ * mirrorM = moveM a (-b) (-θ) := by
  apply matM_injective
  show mirror * (Gauge.shiftFrame a b * Wigner.rotZ θ) * mirror
    = Gauge.shiftFrame a (-b) * Wigner.rotZ (-θ)
  rw [← mirror_shiftFrame, ← mirror_rotZ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc mirror mirror, mirror_mul_mirror, Matrix.one_mul]

/-- The mirror can be moved past a move of the plane. -/
theorem mirrorM_mul_moveM (a b θ : ℝ) :
    mirrorM * moveM a b θ = moveM a (-b) (-θ) * mirrorM := by
  rw [← mirrorM_conj, mul_assoc, mirrorM_mul_mirrorM, mul_one]

/-! ## The sideways shifts and the turns -/

/-- The sideways shift by `a` and `b`. -/
def shift (a b : ℝ) : littleGroup :=
  move a b 0

/-- The turn by the angle `θ` about the direction of motion. -/
def rotation (θ : ℝ) : littleGroup :=
  move 0 0 θ

/-- The sideways shift, with mirrors around. -/
def shiftM (a b : ℝ) : fullLittleGroup :=
  moveM a b 0

/-- The turn, with mirrors around. -/
def rotationM (θ : ℝ) : fullLittleGroup :=
  moveM 0 0 θ

/-- A move of the plane is a shift after a turn. -/
theorem shift_mul_rotation (a b θ : ℝ) : shift a b * rotation θ = move a b θ := by
  rw [shift, rotation, move_mul]
  simp

/-- The same, with mirrors around. -/
theorem shiftM_mul_rotationM (a b θ : ℝ) : shiftM a b * rotationM θ = moveM a b θ := by
  rw [shiftM, rotationM, moveM_mul]
  simp

/-- Two shifts in a row are one shift. -/
theorem shift_mul (a b a' b' : ℝ) : shift a b * shift a' b' = shift (a + a') (b + b') := by
  rw [shift, shift, move_mul]
  simp [shift]

/-- Shifting by nothing does nothing. -/
theorem shift_zero : shift 0 0 = 1 :=
  move_zero

/-- Two turns in a row are one turn. -/
theorem rotation_add (θ φ : ℝ) : rotation θ * rotation φ = rotation (θ + φ) := by
  rw [rotation, rotation, move_mul]
  simp [rotation]

/-- Turning by nothing does nothing. -/
theorem rotation_zero : rotation 0 = 1 :=
  move_zero

/-- The turn by a full circle does nothing. -/
theorem rotation_two_pi : rotation (2 * Real.pi) = 1 := by
  apply mat_injective
  show Gauge.shiftFrame 0 0 * Wigner.rotZ (2 * Real.pi) = 1
  rw [Gauge.shiftFrame_zero, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Wigner.rotZ]

/-- Turn, shift, and turn back: a shift by the turned amounts. -/
theorem rotation_conj_shift (θ a b : ℝ) :
    rotation θ * shift a b * rotation (-θ)
      = shift (a * Real.cos θ - b * Real.sin θ) (a * Real.sin θ + b * Real.cos θ) := by
  apply mat_injective
  show Gauge.shiftFrame 0 0 * Wigner.rotZ θ * (Gauge.shiftFrame a b * Wigner.rotZ 0)
      * (Gauge.shiftFrame 0 0 * Wigner.rotZ (-θ))
    = Gauge.shiftFrame _ _ * Wigner.rotZ 0
  rw [Gauge.shiftFrame_zero, Wigner.rotZ_zero, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Wigner.rotZ_conj_shift]

/-- The mirror reverses the turns. -/
theorem rotationM_mul_mirrorM (θ : ℝ) : rotationM θ * mirrorM = mirrorM * rotationM (-θ) := by
  rw [rotationM, rotationM, mirrorM_mul_moveM, neg_zero, neg_neg]

/-! ## The phase of a turn -/

/-- The phase of a change of frame: the complex number `Λ₁₁ + i Λ₂₁`, which says where the
`x` axis goes. -/
def phase (Λ : Matrix (Fin 4) (Fin 4) ℝ) : ℂ :=
  (Λ 1 1 : ℂ) + (Λ 2 1 : ℂ) * I

/-- The phase of a move of the plane is `exp(i θ)`. The shift does not enter. -/
theorem phase_planeMotion (a b θ : ℝ) :
    phase (Wigner.planeMotion a b θ) = Complex.exp (θ * I) := by
  have h11 : Wigner.planeMotion a b θ 1 1 = Real.cos θ := by
    simp [Wigner.planeMotion, Gauge.shiftFrame, Wigner.rotZ, Matrix.mul_apply, Fin.sum_univ_four]
  have h21 : Wigner.planeMotion a b θ 2 1 = Real.sin θ := by
    simp [Wigner.planeMotion, Gauge.shiftFrame, Wigner.rotZ, Matrix.mul_apply, Fin.sum_univ_four]
  rw [phase, h11, h21, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The mirror does not change the phase: it leaves the `x` axis alone. -/
theorem phase_mul_mirror (Λ : Matrix (Fin 4) (Fin 4) ℝ) : phase (Λ * mirror) = phase Λ := by
  simp [phase, mirror, Matrix.mul_diagonal]

/-- Powers of the phase of a move of the plane. -/
theorem phase_zpow (a b θ : ℝ) (k : ℤ) :
    phase (Wigner.planeMotion a b θ) ^ k = Complex.exp (k * θ * I) := by
  rw [phase_planeMotion, ← Complex.exp_int_mul, mul_assoc]

/-- The phase of an element of the little group is not zero. -/
theorem phase_ne_zero (g : littleGroup) : phase (mat g) ≠ 0 := by
  obtain ⟨a, b, θ, rfl⟩ := exists_move g
  rw [mat_move, phase_planeMotion]
  exact Complex.exp_ne_zero _

/-- **The phase is a representation of the little group.** It forgets the shifts and keeps
the angle of the turn. -/
def phaseHom : littleGroup →* ℂˣ where
  toFun g := Units.mk0 (phase (mat g)) (phase_ne_zero g)
  map_one' := by
    ext
    simp [phase]
  map_mul' g h := by
    ext
    obtain ⟨a, b, θ, rfl⟩ := exists_move g
    obtain ⟨a', b', θ', rfl⟩ := exists_move h
    simp only [Units.val_mk0, Units.val_mul]
    rw [move_mul, mat_move, mat_move, mat_move, phase_planeMotion, phase_planeMotion,
      phase_planeMotion, ← Complex.exp_add]
    push_cast
    ring_nf

/-! ## Helicity: the one-state representations -/

/-- **The representation of helicity `n`.** One state, on which the move of the plane with
angle `θ` acts as the number `exp(-i n θ)`. -/
def helicity (n : ℤ) : littleGroup →* ℂˣ :=
  (zpowGroupHom (-n)).comp phaseHom

/-- The value of the helicity representation on a move of the plane. -/
theorem helicity_move (n : ℤ) (a b θ : ℝ) :
    (helicity n (move a b θ) : ℂ) = Complex.exp (-(n * θ) * I) := by
  rw [helicity, MonoidHom.comp_apply, zpowGroupHom_apply, Units.val_zpow_eq_zpow_val]
  show phase (mat (move a b θ)) ^ (-n) = _
  rw [mat_move, phase_zpow]
  push_cast
  ring_nf

/-- **The shifts act as nothing.** -/
theorem helicity_shift (n : ℤ) (a b : ℝ) : helicity n (shift a b) = 1 := by
  ext
  rw [shift, helicity_move]
  simp

/-- **A definite helicity.** The turn by `θ` multiplies the state by `exp(-i n θ)`. -/
theorem helicity_rotation (n : ℤ) (θ : ℝ) :
    (helicity n (rotation θ) : ℂ) = Complex.exp (-(n * θ) * I) :=
  helicity_move n 0 0 θ

/-- The helicity representation keeps probabilities: its value has size one. -/
theorem norm_helicity (n : ℤ) (g : littleGroup) : ‖(helicity n g : ℂ)‖ = 1 := by
  obtain ⟨a, b, θ, rfl⟩ := exists_move g
  rw [helicity_move]
  have e : (-(n * θ) * I : ℂ) = ((-(n * θ) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- **Every representation by numbers forgets the shifts.** Let `χ` send the little group to
any group in which the order of multiplication does not matter, for example the nonzero
complex numbers. Then `χ` sends every sideways shift to `1`. No continuity is needed. The
reason: turning by half a circle reverses a shift, and a shift is two half shifts. -/
theorem character_kills_shifts {M : Type*} [CommGroup M] (χ : littleGroup →* M) (a b : ℝ) :
    χ (shift a b) = 1 := by
  have hflip : ∀ x y : ℝ, χ (shift (-x) (-y)) = χ (shift x y) := by
    intro x y
    have h := rotation_conj_shift Real.pi x y
    rw [Real.cos_pi, Real.sin_pi] at h
    have e : shift (x * -1 - y * 0) (x * 0 + y * -1) = shift (-x) (-y) := by
      congr 1 <;> ring
    rw [e] at h
    rw [← h, map_mul, map_mul, mul_comm (χ (rotation Real.pi)) (χ (shift x y)), mul_assoc,
      ← map_mul, rotation_add, add_neg_cancel, rotation_zero, map_one, mul_one]
  calc χ (shift a b) = χ (shift (a / 2) (b / 2) * shift (a / 2) (b / 2)) := by
        rw [shift_mul]
        congr 2 <;> ring
    _ = χ (shift (a / 2) (b / 2)) * χ (shift (-(a / 2)) (-(b / 2))) := by
        rw [map_mul, hflip]
    _ = 1 := by
        rw [← map_mul, shift_mul, add_neg_cancel, add_neg_cancel, shift_zero, map_one]

/-! ## The mirror pairs helicity `h` with helicity `-h` -/

/-- **The mirror reverses helicity.** Let `U` be any representation of the little group with
mirrors on a space `W`, and let `v` be a state of helicity `h`: the turn by `θ` multiplies it
by `exp(-i h θ)`. Then the mirror image of `v` is a state of helicity `-h`. -/
theorem mirror_flips_helicity {W : Type*} [AddCommGroup W] [Module ℂ W]
    (U : fullLittleGroup →* Module.End ℂ W) (h : ℝ) (v : W)
    (hv : ∀ θ : ℝ, U (rotationM θ) v = Complex.exp (-(h * θ) * I) • v) (θ : ℝ) :
    U (rotationM θ) (U mirrorM v) = Complex.exp (h * θ * I) • U mirrorM v := by
  rw [← Module.End.mul_apply, ← map_mul, rotationM_mul_mirrorM, map_mul, Module.End.mul_apply,
    hv, map_smul]
  congr 2
  push_cast
  ring

/-- `exp(i π / 2) = i`. -/
theorem exp_quarter : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- `exp(-i π / 2) = -i`. -/
theorem exp_neg_quarter : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **Two states.** Let `v` be a nonzero state of helicity `h ≠ 0` in a representation of the
little group with mirrors. Then `v` and its mirror image are linearly independent: they are
two different states. -/
theorem two_states {W : Type*} [AddCommGroup W] [Module ℂ W]
    (U : fullLittleGroup →* Module.End ℂ W) (h : ℝ) (hh : h ≠ 0) (v : W) (hv0 : v ≠ 0)
    (hv : ∀ θ : ℝ, U (rotationM θ) v = Complex.exp (-(h * θ) * I) • v) :
    LinearIndependent ℂ ![v, U mirrorM v] := by
  have hw0 : U mirrorM v ≠ 0 := by
    intro hw
    apply hv0
    have e : U mirrorM (U mirrorM v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mirrorM_mul_mirrorM, map_one, Module.End.one_apply]
    rw [← e, hw, map_zero]
  have hθ : h * (Real.pi / (2 * h)) = Real.pi / 2 := by
    field_simp
  have e1 : Complex.exp (-(h * (Real.pi / (2 * h) : ℝ)) * I) = -I := by
    have : (-(h * (Real.pi / (2 * h) : ℝ)) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) := by
      rw [← hθ]
      push_cast
      ring
    rw [this, exp_neg_quarter]
  have e2 : Complex.exp (h * (Real.pi / (2 * h) : ℝ) * I) = I := by
    have : (h * (Real.pi / (2 * h) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      rw [← hθ]
      push_cast
      ring
    rw [this, exp_quarter]
  have hv' := hv (Real.pi / (2 * h))
  have hw' := mirror_flips_helicity U h v hv (Real.pi / (2 * h))
  rw [e1] at hv'
  rw [e2] at hw'
  have hinj : Function.Injective (![-I, I] : Fin 2 → ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h2 : (2 : ℂ) * I = 0 := by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij
        linear_combination -hij
      simp at h2
    · exfalso
      have h2 : (2 : ℂ) * I = 0 := by
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij
        linear_combination hij
      simp at h2
    · rfl
  refine Module.End.eigenvectors_linearIndependent' (U (rotationM (Real.pi / (2 * h))))
    ![-I, I] hinj ![v, U mirrorM v] ?_
  intro i
  fin_cases i
  · exact ⟨Module.End.mem_eigenspace_iff.mpr hv', hv0⟩
  · exact ⟨Module.End.mem_eigenspace_iff.mpr hw', hw0⟩

/-- The same count as a dimension: a representation of the little group with mirrors that
holds a state of helicity `h ≠ 0` has at least two dimensions. -/
theorem two_le_finrank {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U : fullLittleGroup →* Module.End ℂ W) (h : ℝ) (hh : h ≠ 0) (v : W) (hv0 : v ≠ 0)
    (hv : ∀ θ : ℝ, U (rotationM θ) v = Complex.exp (-(h * θ) * I) • v) :
    2 ≤ Module.finrank ℂ W := by
  simpa using (two_states U h hh v hv0 hv).fintype_card_le_finrank

/-- **At most two states.** Let the shifts act as nothing, as `Spin.translations_act_trivially`
shows they must on finitely many states, and let `v` be a state of helicity `h`. Then every
element of the little group with mirrors carries the span of `v` and its mirror image into
itself. That span has at most two dimensions. -/
theorem helicity_pair_invariant {W : Type*} [AddCommGroup W] [Module ℂ W]
    (U : fullLittleGroup →* Module.End ℂ W) (hshift : ∀ a b : ℝ, U (shiftM a b) = 1)
    (h : ℝ) (v : W) (hv : ∀ θ : ℝ, U (rotationM θ) v = Complex.exp (-(h * θ) * I) • v)
    (g : fullLittleGroup) (x : W)
    (hx : x ∈ Submodule.span ℂ (Set.range ![v, U mirrorM v])) :
    U g x ∈ Submodule.span ℂ (Set.range ![v, U mirrorM v]) := by
  set S := Submodule.span ℂ (Set.range ![v, U mirrorM v]) with hS
  have hvS : v ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hwS : U mirrorM v ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hmove : ∀ a b θ : ℝ, U (moveM a b θ) = U (rotationM θ) := by
    intro a b θ
    rw [← shiftM_mul_rotationM, map_mul, hshift, one_mul]
  have hmm : U mirrorM (U mirrorM v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mirrorM_mul_mirrorM, map_one, Module.End.one_apply]
  have hgen : ∀ y ∈ Set.range ![v, U mirrorM v], y ∈ S.comap (U g) := by
    rintro y ⟨i, rfl⟩
    rw [Submodule.mem_comap]
    obtain ⟨a, b, θ, rfl | rfl⟩ := exists_moveM g <;> fin_cases i
    · show U (moveM a b θ) v ∈ S
      rw [hmove, hv]
      exact S.smul_mem _ hvS
    · show U (moveM a b θ) (U mirrorM v) ∈ S
      rw [hmove, mirror_flips_helicity U h v hv]
      exact S.smul_mem _ hwS
    · show U (moveM a b θ * mirrorM) v ∈ S
      rw [map_mul, Module.End.mul_apply, hmove, mirror_flips_helicity U h v hv]
      exact S.smul_mem _ hwS
    · show U (moveM a b θ * mirrorM) (U mirrorM v) ∈ S
      rw [map_mul, Module.End.mul_apply, hmm, hmove, hv]
      exact S.smul_mem _ hvS
  exact Submodule.span_le.mpr hgen hx

/-- **An indivisible massless particle has exactly two states.** Let the little group with
mirrors act on a space `W` with finitely many dimensions, with the shifts acting as nothing.
Suppose `W` cannot be split: the only subspaces that every element carries into themselves
are zero and all of `W`. If `W` holds a state of helicity `h ≠ 0`, then `W` has exactly two
dimensions. -/
theorem finrank_eq_two {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U : fullLittleGroup →* Module.End ℂ W) (hshift : ∀ a b : ℝ, U (shiftM a b) = 1)
    (hirr : ∀ S : Submodule ℂ W, (∀ g : fullLittleGroup, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (h : ℝ) (hh : h ≠ 0) (v : W) (hv0 : v ≠ 0)
    (hv : ∀ θ : ℝ, U (rotationM θ) v = Complex.exp (-(h * θ) * I) • v) :
    Module.finrank ℂ W = 2 := by
  have hle : Module.finrank ℂ W ≤ 2 := by
    rcases hirr _ (helicity_pair_invariant U hshift h v hv) with hb | ht
    · exfalso
      apply hv0
      have hvS : v ∈ Submodule.span ℂ (Set.range ![v, U mirrorM v]) :=
        Submodule.subset_span ⟨0, rfl⟩
      rw [hb] at hvS
      exact (Submodule.mem_bot ℂ).mp hvS
    · have h2 := finrank_range_le_card (R := ℂ) ![v, U mirrorM v]
      rw [Set.finrank, ht, finrank_top] at h2
      simpa using h2
  exact le_antisymm hle (two_le_finrank U h hh v hv0 hv)

/-! ## Two states are enough -/

/-- The turn by `x` on the two states: helicity `n` gets `exp(-i n x)` and helicity `-n`
gets `exp(i n x)`. -/
def turnPart (n : ℤ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(n * x) * I), 0; 0, Complex.exp (n * x * I)]

/-- The turn by `x` after the mirror: the two states trade places. -/
def swapPart (n : ℤ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.exp (-(n * x) * I); Complex.exp (n * x * I), 0]

/-- Entry-by-entry check of an identity between the 2×2 matrices above. -/
local macro "two_entries" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
      simp [turnPart, swapPart, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;>
      ring_nf))

/-- The turn by nothing is the unit matrix. -/
theorem turnPart_zero (n : ℤ) : turnPart n 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnPart]

/-- Two turns in a row add their angles. -/
theorem turnPart_mul_turnPart (n : ℤ) (x y : ℝ) :
    turnPart n x * turnPart n y = turnPart n (x + y) := by
  two_entries

/-- A turn after a turn with the mirror: the angles add. -/
theorem turnPart_mul_swapPart (n : ℤ) (x y : ℝ) :
    turnPart n x * swapPart n y = swapPart n (x + y) := by
  two_entries

/-- A turn with the mirror after a turn: the mirror reverses the second angle. -/
theorem swapPart_mul_turnPart (n : ℤ) (x y : ℝ) :
    swapPart n x * turnPart n y = swapPart n (x + -y) := by
  two_entries

/-- Two turns with the mirror: the mirrors cancel and the second angle is reversed. -/
theorem swapPart_mul_swapPart (n : ℤ) (x y : ℝ) :
    swapPart n x * swapPart n y = turnPart n (x + -y) := by
  two_entries

/-- The matrix of the two-state representation, read off from a change of frame: diagonal
without the mirror, and with the two states traded when the mirror is there. -/
def twoStateMatrix (n : ℤ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if Λ.det = 1 then !![phase Λ ^ (-n), 0; 0, phase Λ ^ n]
  else !![0, phase Λ ^ (-n); phase Λ ^ n, 0]

/-- On a move of the plane the matrix is the turn part. -/
theorem twoStateMatrix_planeMotion (n : ℤ) (a b θ : ℝ) :
    twoStateMatrix n (Wigner.planeMotion a b θ) = turnPart n θ := by
  rw [twoStateMatrix, if_pos (det_planeMotion a b θ), phase_zpow, phase_zpow]
  simp only [turnPart, Int.cast_neg, neg_mul]

/-- On a move of the plane followed by the mirror the matrix is the swap part. -/
theorem twoStateMatrix_planeMotion_mirror (n : ℤ) (a b θ : ℝ) :
    twoStateMatrix n (Wigner.planeMotion a b θ * mirror) = swapPart n θ := by
  have hdet : (Wigner.planeMotion a b θ * mirror).det ≠ 1 := by
    rw [Matrix.det_mul, det_planeMotion, det_mirror]
    norm_num
  rw [twoStateMatrix, if_neg hdet, phase_mul_mirror, phase_zpow, phase_zpow]
  simp only [swapPart, Int.cast_neg, neg_mul]

/-- The two-state representation as a function on the little group with mirrors. -/
def twoStateFun (n : ℤ) (g : fullLittleGroup) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoStateMatrix n (matM g)

/-- The two-state function on a move of the plane. -/
theorem twoStateFun_moveM (n : ℤ) (a b θ : ℝ) : twoStateFun n (moveM a b θ) = turnPart n θ :=
  twoStateMatrix_planeMotion n a b θ

/-- The two-state function on a move of the plane followed by the mirror. -/
theorem twoStateFun_moveM_mirrorM (n : ℤ) (a b θ : ℝ) :
    twoStateFun n (moveM a b θ * mirrorM) = swapPart n θ :=
  twoStateMatrix_planeMotion_mirror n a b θ

/-- A move, the mirror, a move and the mirror: one move. -/
theorem moveM_mirrorM_moveM_mirrorM (a b θ a' b' θ' : ℝ) :
    moveM a b θ * mirrorM * (moveM a' b' θ' * mirrorM) = moveM a b θ * moveM a' (-b') (-θ') := by
  rw [← mirrorM_conj a' b' θ']
  simp only [mul_assoc]

/-- A move, the mirror and a move: one move and the mirror. -/
theorem moveM_mirrorM_moveM (a b θ a' b' θ' : ℝ) :
    moveM a b θ * mirrorM * moveM a' b' θ' = moveM a b θ * moveM a' (-b') (-θ') * mirrorM := by
  rw [← mirrorM_conj a' b' θ']
  simp only [mul_assoc, mirrorM_mul_mirrorM, mul_one]

/-- **The two-state representation.** On two states, the move of the plane with angle `θ` acts
as `exp(-i n θ)` on the first and `exp(i n θ)` on the second, the shifts act as nothing, and
the mirror trades the two states. These rules respect the group law. -/
def twoState (n : ℤ) : fullLittleGroup →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := twoStateFun n
  map_one' := by
    rw [← moveM_zero, twoStateFun_moveM, turnPart_zero]
  map_mul' g h := by
    obtain ⟨a, b, θ, rfl | rfl⟩ := exists_moveM g <;>
      obtain ⟨a', b', θ', rfl | rfl⟩ := exists_moveM h
    · rw [moveM_mul]
      simp only [twoStateFun_moveM, turnPart_mul_turnPart]
    · rw [← mul_assoc, moveM_mul]
      simp only [twoStateFun_moveM, twoStateFun_moveM_mirrorM, turnPart_mul_swapPart]
    · rw [moveM_mirrorM_moveM, moveM_mul]
      simp only [twoStateFun_moveM, twoStateFun_moveM_mirrorM, swapPart_mul_turnPart]
    · rw [moveM_mirrorM_moveM_mirrorM, moveM_mul]
      simp only [twoStateFun_moveM, twoStateFun_moveM_mirrorM, swapPart_mul_swapPart]

/-- **Two states suffice.** The two-state representation sends every shift to the unit matrix,
the turn by `θ` to the diagonal matrix with `exp(-i n θ)` and `exp(i n θ)`, and the mirror to
the matrix that trades the two states. -/
theorem twoState_spec (n : ℤ) :
    (∀ a b : ℝ, twoState n (shiftM a b) = 1) ∧
      (∀ θ : ℝ, twoState n (rotationM θ)
        = !![Complex.exp (-(n * θ) * I), 0; 0, Complex.exp (n * θ * I)]) ∧
      twoState n mirrorM = !![0, 1; 1, 0] := by
  refine ⟨fun a b => ?_, fun θ => twoStateFun_moveM n 0 0 θ, ?_⟩
  · show twoStateFun n (moveM a b 0) = 1
    rw [twoStateFun_moveM, turnPart_zero]
  · have e : mirrorM = moveM 0 0 0 * mirrorM := by rw [moveM_zero, one_mul]
    show twoStateFun n mirrorM = _
    rw [e, twoStateFun_moveM_mirrorM]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapPart]

/-- A number `exp z` with `z` on the imaginary axis has size one. -/
theorem conj_exp_mul_exp {z : ℂ} (hz : z.re = 0) :
    (starRingEnd ℂ) (Complex.exp z) * Complex.exp z = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, add_comm, Complex.add_conj, hz]
  simp

/-- The two-state representation keeps probabilities: every matrix in it is unitary. -/
theorem twoState_unitary (n : ℤ) (g : fullLittleGroup) :
    star (twoState n g) * twoState n g = 1 := by
  obtain ⟨a, b, θ, rfl | rfl⟩ := exists_moveM g
  · show star (twoStateFun n (moveM a b θ)) * twoStateFun n (moveM a b θ) = 1
    rw [twoStateFun_moveM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnPart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, conj_exp_mul_exp]
  · show star (twoStateFun n (moveM a b θ * mirrorM)) * twoStateFun n (moveM a b θ * mirrorM) = 1
    rw [twoStateFun_moveM_mirrorM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapPart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, conj_exp_mul_exp]

/-! ## Helicity is a whole number -/

/-- If `exp(-2 π i h) = 1` for a real number `h`, then `h` is a whole number. -/
theorem whole_of_exp {h : ℝ} (hh : Complex.exp (-(h * (2 * Real.pi)) * I) = 1) :
    ∃ n : ℤ, h = n := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hh
  refine ⟨-k, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : ((h : ℂ) + k) * (2 * Real.pi * I) = 0 := by linear_combination -hk
  have h3 : (h : ℂ) + k = 0 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact h4
    · exfalso
      simp [hpi, Complex.I_ne_zero] at h4
  have h5 : (h : ℂ) = ((-k : ℤ) : ℝ) := by
    push_cast
    linear_combination h3
  exact_mod_cast h5

/-- **Helicity is a whole number.** In any representation of the little group with mirrors, a
nonzero state of definite helicity `h` has `h` a whole number, because the turn by a full
circle is the change of frame that does nothing. Half-whole helicities need the group of
complex 2×2 matrices of determinant one in place of the changes of frame, which is not set
up here. -/
theorem helicity_is_whole {W : Type*} [AddCommGroup W] [Module ℂ W]
    (U : fullLittleGroup →* Module.End ℂ W) (h : ℝ) (v : W) (hv0 : v ≠ 0)
    (hv : ∀ θ : ℝ, U (rotationM θ) v = Complex.exp (-(h * θ) * I) • v) : ∃ n : ℤ, h = n := by
  have h2 : rotationM (2 * Real.pi) = 1 := by
    apply matM_injective
    show Gauge.shiftFrame 0 0 * Wigner.rotZ (2 * Real.pi) = 1
    rw [Gauge.shiftFrame_zero, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Wigner.rotZ]
  have e := hv (2 * Real.pi)
  rw [h2, map_one, Module.End.one_apply] at e
  apply whole_of_exp
  have e2 : (1 - Complex.exp (-(h * (2 * Real.pi : ℝ)) * I)) • v = 0 := by
    rw [sub_smul, one_smul, ← e, sub_self]
  rcases smul_eq_zero.mp e2 with h3 | h3
  · push_cast at h3
    linear_combination -h3
  · exact absurd h3 hv0

/-- **Every one-state representation is a helicity.** Let `χ` represent the little group by
nonzero complex numbers, and suppose its value on the turn by `θ` is differentiable in `θ`
at `θ = 0`. That is the only extra input: it says that turns have a generator, the
helicity. Then `χ` is the representation `helicity n` for one whole number `n`. Wigner asks
only for continuity; a continuous map with this rule is known to be differentiable, but that
step is not taken here, so differentiability is assumed directly. -/
theorem character_eq_helicity (χ : littleGroup →* ℂˣ)
    (hsmooth : DifferentiableAt ℝ (fun θ : ℝ => (χ (rotation θ) : ℂ)) 0) :
    ∃ n : ℤ, χ = helicity n := by
  set f : ℝ → ℂ := fun θ => (χ (rotation θ) : ℂ) with hfdef
  have hadd : ∀ x y : ℝ, f (x + y) = f x * f y := by
    intro x y
    simp only [hfdef, ← rotation_add, map_mul, Units.val_mul]
  have hf0 : f 0 = 1 := by
    simp only [hfdef, rotation_zero, map_one, Units.val_one]
  set c : ℂ := deriv f 0 with hcdef
  have hc : HasDerivAt f c 0 := hsmooth.hasDerivAt
  have hderiv : ∀ x : ℝ, HasDerivAt f (f x * c) x := by
    intro x
    have h1 : HasDerivAt (fun y => f (y - x)) c x :=
      HasDerivAt.comp_sub_const x x (by rw [sub_self]; exact hc)
    have h2 := h1.const_mul (f x)
    have e : (fun y => f x * f (y - x)) = f := by
      funext y
      rw [← hadd]
      congr 1
      ring
    rw [e] at h2
    exact h2
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -c * (y : ℂ)) (-c) x := by
    intro x
    have := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
    simpa using this
  set g : ℝ → ℂ := fun y => f y * Complex.exp (-c * y) with hgdef
  have hg : ∀ x : ℝ, HasDerivAt g 0 x := by
    intro x
    have h1 := (hderiv x).mul (hlin x).cexp
    have e : f x * c * Complex.exp (-c * x) + f x * (Complex.exp (-c * x) * -c) = 0 := by ring
    rw [e] at h1
    exact h1
  have hconst : ∀ x : ℝ, g x = 1 := by
    intro x
    have h1 := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt)
      (fun y => (hg y).deriv) x 0
    rw [h1]
    simp [hgdef, hf0]
  have hexp : ∀ x : ℝ, f x = Complex.exp (c * x) := by
    intro x
    have h1 := hconst x
    simp only [hgdef] at h1
    have h2 : Complex.exp (c * x) * Complex.exp (-c * x) = 1 := by
      rw [← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    calc f x = f x * (Complex.exp (-c * x) * Complex.exp (c * x)) := by
          rw [mul_comm (Complex.exp (-c * x)), h2, mul_one]
      _ = (f x * Complex.exp (-c * x)) * Complex.exp (c * x) := by ring
      _ = Complex.exp (c * x) := by rw [h1, one_mul]
  -- the turn by a full circle does nothing, so `c` is a whole multiple of `i`
  have h2pi : Complex.exp (c * (2 * Real.pi : ℝ)) = 1 := by
    rw [← hexp, hfdef]
    simp only [rotation_two_pi, map_one, Units.val_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2pi
  have hck : c = k * I := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      have := Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this)
    have h3 : (c - k * I) * (2 * Real.pi) = 0 := by
      push_cast at hk
      linear_combination hk
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linear_combination h4
    · exact absurd h4 hpi
  refine ⟨-k, ?_⟩
  ext g'
  obtain ⟨a, b, θ, rfl⟩ := exists_move g'
  rw [← shift_mul_rotation, map_mul, map_mul, character_kills_shifts χ, helicity_shift, one_mul,
    one_mul, helicity_rotation]
  show f θ = _
  rw [hexp, hck]
  push_cast
  ring_nf

/-! ## A particle with mass: `2 s + 1` states -/

section Massive

/- In Mathlib the commutator bracket on a ring is switched on per file. This line does that.
It adds no assumption. -/
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The lowering operator lowers the spin along `z` by one: `[Jz, Jx - i Jy] = -(Jx - i Jy)`. -/
theorem lower_comm (Jx Jy Jz : Module.End ℂ V)
    (hyz : Jy * Jz - Jz * Jy = I • Jx) (hzx : Jz * Jx - Jx * Jz = I • Jy) :
    Jz * (Jx - I • Jy) - (Jx - I • Jy) * Jz = -(Jx - I • Jy) := by
  have e : Jz * (Jx - I • Jy) - (Jx - I • Jy) * Jz
      = (Jz * Jx - Jx * Jz) + I • (Jy * Jz - Jz * Jy) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [e, hzx, hyz, smul_smul, Complex.I_mul_I]
  module

/-- Lowering `k` times from a state of spin `s` along `z` gives a state of spin `s - k`
along `z`. -/
theorem lower_eigen (Jx Jy Jz : Module.End ℂ V)
    (hyz : Jy * Jz - Jz * Jy = I • Jx) (hzx : Jz * Jx - Jx * Jz = I • Jy)
    (ψ : V) (s : ℂ) (hz : Jz ψ = s • ψ) (k : ℕ) :
    Jz (((Jx - I • Jy) ^ k) ψ) = (s - k) • ((Jx - I • Jy) ^ k) ψ := by
  have hc := lower_comm Jx Jy Jz hyz hzx
  generalize Jx - I • Jy = f at hc ⊢
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    have h1 := congrArg (fun T : Module.End ℂ V => T ((f ^ k) ψ)) hc
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [pow_succ', Module.End.mul_apply, h1, ih, map_smul]
    push_cast
    module

/-- **A particle of spin `s` has `2 s + 1` states.** Let `Jx Jy Jz` obey the rules of
rotations, and let `ψ` be a nonzero state of spin `s` along `z` that cannot be raised, with
`2 s = n`. Then the `n + 1` states reached from `ψ` by lowering `0, 1, ..., n` times are
linearly independent. The `k`-th has spin `s - k` along `z` (`lower_eigen`). With
`Spin.spin_ladder`, which says that one more step down gives zero, the ladder has exactly
`2 s + 1` rungs. -/
theorem massive_spin_states (Jx Jy Jz : Module.End ℂ V)
    (hxy : Jx * Jy - Jy * Jx = I • Jz) (hyz : Jy * Jz - Jz * Jy = I • Jx)
    (hzx : Jz * Jx - Jx * Jz = I • Jy)
    (ψ : V) (hψ : ψ ≠ 0) (s : ℂ) (hz : Jz ψ = s • ψ) (htop : (Jx + I • Jy) ψ = 0)
    (n : ℕ) (hn : 2 * s = n) :
    LinearIndependent ℂ (fun k : Fin (n + 1) => ((Jx - I • Jy) ^ (k : ℕ)) ψ) := by
  have hne : ∀ k : ℕ, k ≤ n → ((Jx - I • Jy) ^ k) ψ ≠ 0 := by
    by_cases hJz : Jz = 0
    · have hs : s = 0 := by
        rw [hJz, LinearMap.zero_apply] at hz
        rcases smul_eq_zero.mp hz.symm with h | h
        · exact h
        · exact absurd h hψ
      have hn0 : n = 0 := by
        rw [hs, mul_zero] at hn
        exact_mod_cast hn.symm
      intro k hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, Module.End.one_apply]
      exact hψ
    · have t := Spin.sl2_of_spin Jx Jy Jz hxy hyz hzx hJz
      have P : t.HasPrimitiveVectorWith ψ (2 * s) :=
        { ne_zero := hψ
          lie_h := by
            rw [Module.End.lie_apply, LinearMap.smul_apply, hz, smul_smul]
          lie_e := by
            rw [Module.End.lie_apply]
            exact htop }
      intro k hk
      have h := P.pow_toEnd_f_ne_zero_of_eq_nat hn hk
      simpa [LieModule.toEnd_module_end] using h
  refine Module.End.eigenvectors_linearIndependent' Jz (fun k : Fin (n + 1) => s - (k : ℕ)) ?_
    (fun k : Fin (n + 1) => ((Jx - I • Jy) ^ (k : ℕ)) ψ) ?_
  · intro i j hij
    have h1 : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by
      have h2 := hij
      simp only at h2
      linear_combination -h2
    exact Fin.ext (by exact_mod_cast h1)
  · intro k
    exact ⟨Module.End.mem_eigenspace_iff.mpr (lower_eigen Jx Jy Jz hyz hzx ψ s hz k),
      hne k (Nat.lt_succ_iff.mp k.2)⟩

/-- **A massive spin-2 particle has five states.** With `s = 2` the ladder holds five states,
of spin `2, 1, 0, -1, -2` along `z`. They are linearly independent, and one more step down
gives zero. So the spin states of the particle at rest fill at least five dimensions. That
an indivisible particle of spin 2 has exactly five states also needs the raising operator to
keep the span of the ladder, which is not proved here. -/
theorem massive_spin_two [FiniteDimensional ℂ V] (Jx Jy Jz : Module.End ℂ V)
    (hxy : Jx * Jy - Jy * Jx = I • Jz) (hyz : Jy * Jz - Jz * Jy = I • Jx)
    (hzx : Jz * Jx - Jx * Jz = I • Jy)
    (ψ : V) (hψ : ψ ≠ 0) (hz : Jz ψ = (2 : ℂ) • ψ) (htop : (Jx + I • Jy) ψ = 0) :
    (∀ k : Fin 5, Jz (((Jx - I • Jy) ^ (k : ℕ)) ψ)
        = ((2 : ℂ) - (k : ℕ)) • ((Jx - I • Jy) ^ (k : ℕ)) ψ) ∧
      LinearIndependent ℂ (fun k : Fin 5 => ((Jx - I • Jy) ^ (k : ℕ)) ψ) ∧
      ((Jx - I • Jy) ^ 5) ψ = 0 ∧ 5 ≤ Module.finrank ℂ V := by
  have hli := massive_spin_states Jx Jy Jz hxy hyz hzx ψ hψ 2 hz htop 4 (by norm_num)
  refine ⟨fun k => lower_eigen Jx Jy Jz hyz hzx ψ 2 hz k, hli,
    Spin.spin_ladder Jx Jy Jz hxy hyz hzx ψ hψ 2 hz htop 4 (by norm_num), ?_⟩
  simpa using hli.fintype_card_le_finrank

end Massive

/-! ## Spin two without mass: the graviton -/

/-- The circular polarization of helicity `-1`: the complex conjugate of `Gauge.pol`. -/
def polBar : Fin 4 → ℂ :=
  ![0, 1, -I, 0]

/-- The polarization of helicity `+2`: the product of two copies of `Gauge.pol`. -/
def gravitonPlus : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec Gauge.pol Gauge.pol

/-- The polarization of helicity `-2`: the product of two copies of `polBar`. -/
def gravitonMinus : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec polBar polBar

/-- A change of frame acting on a tensor with two slots: `ε ↦ Λ ε Λᵀ`. -/
def act2 (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ε : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Λ.map (algebraMap ℝ ℂ) * ε * (Λ.map (algebraMap ℝ ℂ))ᵀ

/-- A change of frame acts on a product of two vectors through each vector. -/
theorem act2_vecMulVec (Λ : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℂ) :
    act2 Λ (Matrix.vecMulVec u v) = Matrix.vecMulVec (Gauge.act Λ u) (Gauge.act Λ v) := by
  ext i j
  simp only [act2, Gauge.act, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

/-- `exp(-i θ) = cos θ - i sin θ`. -/
theorem exp_neg_mul_I_eq (θ : ℝ) :
    Complex.exp (-(θ * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

/-- `exp(i θ) = cos θ + i sin θ`. -/
theorem exp_mul_I_eq (θ : ℝ) :
    Complex.exp (θ * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The turn about `z` multiplies the polarization of helicity `+1` by `exp(-i θ)`. -/
theorem act_rotZ_pol (θ : ℝ) :
    Gauge.act (Wigner.rotZ θ) Gauge.pol = Complex.exp (-(θ * I)) • Gauge.pol := by
  rw [exp_neg_mul_I_eq]
  ext k
  fin_cases k <;>
    simp [Gauge.act, Wigner.rotZ, Gauge.pol, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.ofReal_sin, Complex.ofReal_cos]
  all_goals
    first
    | ring1
    | linear_combination Complex.sin (θ : ℂ) * Complex.I_sq

/-- The turn about `z` multiplies the polarization of helicity `-1` by `exp(i θ)`. -/
theorem act_rotZ_polBar (θ : ℝ) :
    Gauge.act (Wigner.rotZ θ) polBar = Complex.exp (θ * I) • polBar := by
  rw [exp_mul_I_eq]
  ext k
  fin_cases k <;>
    simp [Gauge.act, Wigner.rotZ, polBar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.ofReal_sin, Complex.ofReal_cos]
  all_goals
    first
    | ring1
    | linear_combination Complex.sin (θ : ℂ) * Complex.I_sq

/-- The mirror turns the polarization of helicity `+1` into that of helicity `-1`. -/
theorem act_mirror_pol : Gauge.act mirror Gauge.pol = polBar := by
  ext k
  fin_cases k <;> simp [Gauge.act, mirror, Gauge.pol, polBar, Matrix.mulVec_diagonal]

/-- The mirror turns the polarization of helicity `-1` into that of helicity `+1`. -/
theorem act_mirror_polBar : Gauge.act mirror polBar = Gauge.pol := by
  ext k
  fin_cases k <;> simp [Gauge.act, mirror, Gauge.pol, polBar, Matrix.mulVec_diagonal]

/-- Scaling both vectors of a product scales the product by the product of the factors. -/
theorem vecMulVec_smul_smul (c : ℂ) (u : Fin 4 → ℂ) :
    Matrix.vecMulVec (c • u) (c • u) = (c * c) • Matrix.vecMulVec u u := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The two states of the graviton.** The polarization tensors `gravitonPlus` and
`gravitonMinus` are multiplied by `exp(-2 i θ)` and `exp(2 i θ)` by the turn about the direction
of motion: they have helicity `+2` and `-2`. The mirror trades them. Under turns and the
mirror they change exactly as the two states of `twoState 2` do
(`graviton_matches_twoState`). Under the shifts they do not stay put: see `graviton_shift`. -/
theorem graviton_states (θ : ℝ) :
    act2 (Wigner.rotZ θ) gravitonPlus = Complex.exp (-(2 * θ * I)) • gravitonPlus ∧
      act2 (Wigner.rotZ θ) gravitonMinus = Complex.exp (2 * θ * I) • gravitonMinus ∧
      act2 mirror gravitonPlus = gravitonMinus ∧ act2 mirror gravitonMinus = gravitonPlus := by
  have e1 : Complex.exp (-(θ * I)) * Complex.exp (-(θ * I)) = Complex.exp (-(2 * θ * I)) := by
    rw [← Complex.exp_add]
    ring_nf
  have e2 : Complex.exp (θ * I) * Complex.exp (θ * I) = Complex.exp (2 * θ * I) := by
    rw [← Complex.exp_add]
    ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gravitonPlus, act2_vecMulVec, act_rotZ_pol, vecMulVec_smul_smul, e1]
  · rw [gravitonMinus, act2_vecMulVec, act_rotZ_polBar, vecMulVec_smul_smul, e2]
  · rw [gravitonPlus, act2_vecMulVec, act_mirror_pol]
    rfl
  · rw [gravitonMinus, act2_vecMulVec, act_mirror_polBar]
    rfl

/-- The two graviton polarizations are two different states: they are linearly
independent. -/
theorem graviton_independent : LinearIndependent ℂ ![gravitonPlus, gravitonMinus] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h11 := congrFun (congrFun hst 1) 1
  have h12 := congrFun (congrFun hst 1) 2
  simp [gravitonPlus, gravitonMinus, Gauge.pol, polBar] at h11 h12
  have h3 : (s - t) * I = 0 := by linear_combination h12
  have h4 : s - t = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h Complex.I_ne_zero
  constructor
  · linear_combination (h11 + h4) / 2
  · linear_combination (h11 - h4) / 2

/-- **The graviton tensors carry `twoState 2`.** For the turn by `θ` and for the mirror, as
elements of the little group, the action on `gravitonPlus` and `gravitonMinus` is given by the
entries of the matrices of `twoState 2`: the diagonal entries for the turn, and the entries
off the diagonal for the mirror. -/
theorem graviton_matches_twoState (θ : ℝ) :
    act2 (matM (rotationM θ)) gravitonPlus = twoState 2 (rotationM θ) 0 0 • gravitonPlus ∧
      act2 (matM (rotationM θ)) gravitonMinus
        = twoState 2 (rotationM θ) 1 1 • gravitonMinus ∧
      act2 (matM mirrorM) gravitonPlus = twoState 2 mirrorM 1 0 • gravitonMinus ∧
      act2 (matM mirrorM) gravitonMinus = twoState 2 mirrorM 0 1 • gravitonPlus := by
  obtain ⟨_, hr, hm⟩ := twoState_spec 2
  obtain ⟨g1, g2, g3, g4⟩ := graviton_states θ
  have hR : matM (rotationM θ) = Wigner.rotZ θ := by
    show Gauge.shiftFrame 0 0 * Wigner.rotZ θ = Wigner.rotZ θ
    rw [Gauge.shiftFrame_zero, Matrix.one_mul]
  rw [hR, matM_mirrorM, hr, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g1]
    congr 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    push_cast
    ring_nf
  · rw [g2]
    congr 1
  · rw [g3]
    simp
  · rw [g4]
    simp

/-- **The shifts change the graviton polarization by a term along the momentum.** The
sideways shift by `a` and `b` adds to `gravitonPlus` a sum of products, each with one copy of
the momentum `q`. This is the spin-2 form of the gauge shift of `Gauge.lean`
(`Gauge.product_polarization_shift`). That such terms drop out of every chance is the gauge
principle used in `Gauge.lean` and `HigherSpin.lean`; it is not proved here for these
tensors. -/
theorem graviton_shift (a b : ℝ) :
    ∃ l : Fin 4 → ℂ, act2 (Gauge.shiftFrame a b) gravitonPlus
      = gravitonPlus + Matrix.vecMulVec Gauge.qC l + Matrix.vecMulVec l Gauge.qC := by
  refine ⟨(-((a : ℂ) + (b : ℂ) * I)) • Gauge.pol
    + (((a : ℂ) + (b : ℂ) * I) ^ 2 / 2) • Gauge.qC, ?_⟩
  rw [gravitonPlus, act2_vecMulVec, Gauge.act_shiftFrame_pol]
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-! ## The massless particle -/

/-- The boost along `z` that turns the light ray `(1, 0, 0, 1)` into `(E, 0, 0, E)`. -/
def boostZ (E : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(E + E⁻¹) / 2, 0, 0, (E - E⁻¹) / 2; 0, 1, 0, 0; 0, 0, 1, 0;
     (E - E⁻¹) / 2, 0, 0, (E + E⁻¹) / 2]

/-- The boost along `z` is a change of frame. -/
theorem boostZ_isFrame {E : ℝ} (hE : E ≠ 0) : Wigner.IsFrame (boostZ E) := by
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  fin_cases i <;> fin_cases j <;> simp [boostZ, Gauge.metric] <;> field_simp <;> ring

/-- The boost along `z` keeps the direction of time. -/
theorem boostZ_time {E : ℝ} (hE : 0 < E) : 0 < boostZ E 0 0 := by
  show 0 < (E + E⁻¹) / 2
  positivity

/-- The boost along `z` turns the light ray `(1, 0, 0, 1)` into `(E, 0, 0, E)`. -/
theorem boostZ_q (E : ℝ) : boostZ E *ᵥ Gauge.q = ![E, 0, 0, E] := by
  ext i
  rw [Wigner.mulVec_apply4]
  fin_cases i <;> simp [boostZ, Gauge.q] <;> ring

/-- The boost to the energy `1` does nothing. -/
theorem boostZ_one : boostZ 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [boostZ]

/-- The turn about the `y` axis by the angle `ϑ`. It tips the `z` axis toward the `x` axis. -/
def rotY (ϑ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, Real.cos ϑ, 0, Real.sin ϑ; 0, 0, 1, 0; 0, -Real.sin ϑ, 0, Real.cos ϑ]

/-- The turn about the `y` axis is a change of frame. -/
theorem rotY_isFrame (ϑ : ℝ) : Wigner.IsFrame (rotY ϑ) := by
  unfold Wigner.IsFrame
  ext i j
  rw [Wigner.frame_entry]
  fin_cases i <;> fin_cases j <;> simp [rotY, Gauge.metric] <;>
    first
    | ring1
    | linear_combination Real.cos_sq_add_sin_sq ϑ

/-- Turning about `y` by nothing does nothing. -/
theorem rotY_zero : rotY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotY]

/-- The azimuth of a momentum `p`: the angle of `(p₁, p₂)` in the `x y` plane. -/
def azimuth (p : Fin 4 → ℝ) : ℝ :=
  Complex.arg ((p 1 : ℂ) + (p 2 : ℂ) * I)

/-- The polar angle of a momentum `p`: the angle between `(p₁, p₂, p₃)` and the `z` axis. -/
def polar (p : Fin 4 → ℝ) : ℝ :=
  Complex.arg ((p 3 : ℂ) + (‖(p 1 : ℂ) + (p 2 : ℂ) * I‖ : ℂ) * I)

/-- **The standard boost of a massless particle.** Boost along `z` to the energy `p₀`, tip the
direction of motion away from `z` by the polar angle, and turn it about `z` by the azimuth.
The angles come from `Complex.arg`, which is defined everywhere, so no case is left out. -/
def nullBoost (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Wigner.rotZ (azimuth p) * rotY (polar p) * boostZ (p 0)

/-- The standard boost is a change of frame. -/
theorem nullBoost_isFrame (p : Fin 4 → ℝ) (hp0 : 0 < p 0) : Wigner.IsFrame (nullBoost p) :=
  ((Wigner.rotZ_isFrame _).mul (rotY_isFrame _)).mul (boostZ_isFrame hp0.ne')

/-- The standard boost keeps the direction of time. -/
theorem nullBoost_time (p : Fin 4 → ℝ) (hp0 : 0 < p 0) : 0 < nullBoost p 0 0 := by
  have h : nullBoost p 0 0 = boostZ (p 0) 0 0 := by
    simp [nullBoost, Wigner.rotZ, rotY, boostZ, Matrix.mul_apply, Fin.sum_univ_four]
  rw [h]
  exact boostZ_time hp0

/-- **The standard boost carries the light ray to the momentum `p`.** -/
theorem nullBoost_q {p : Fin 4 → ℝ} (hp : Wigner.interval p = 0) (hp0 : 0 < p 0) :
    nullBoost p *ᵥ Gauge.q = p := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖(p 1 : ℂ) + (p 2 : ℂ) * I‖ := ⟨_, rfl⟩
  have hr2 : r ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
    rw [hr, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  have hw : ‖(p 3 : ℂ) + (r : ℂ) * I‖ = p 0 := by
    rw [Complex.norm_add_mul_I, hr2]
    have h1 : p 3 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) = p 0 ^ 2 := by
      unfold Wigner.interval at hp
      linarith
    rw [h1, Real.sqrt_sq hp0.le]
  have a1 : r * Real.cos (azimuth p) = p 1 := by
    have h1 := Complex.norm_mul_cos_arg ((p 1 : ℂ) + (p 2 : ℂ) * I)
    rw [← hr] at h1
    simpa [azimuth] using h1
  have a2 : r * Real.sin (azimuth p) = p 2 := by
    have h1 := Complex.norm_mul_sin_arg ((p 1 : ℂ) + (p 2 : ℂ) * I)
    rw [← hr] at h1
    simpa [azimuth] using h1
  have b1 : p 0 * Real.cos (polar p) = p 3 := by
    have h1 := Complex.norm_mul_cos_arg ((p 3 : ℂ) + (r : ℂ) * I)
    rw [hw] at h1
    simpa [polar, ← hr] using h1
  have b2 : p 0 * Real.sin (polar p) = r := by
    have h1 := Complex.norm_mul_sin_arg ((p 3 : ℂ) + (r : ℂ) * I)
    rw [hw] at h1
    simpa [polar, ← hr] using h1
  have hY : rotY (polar p) *ᵥ ![p 0, 0, 0, p 0] = ![p 0, r, 0, p 3] := by
    ext i
    rw [Wigner.mulVec_apply4]
    fin_cases i <;> simp [rotY]
    · rw [← b2]
      ring
    · rw [← b1]
      ring
  rw [nullBoost, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, boostZ_q, hY]
  ext i
  rw [Wigner.mulVec_apply4]
  fin_cases i <;> simp [Wigner.rotZ]
  · rw [← a1]
    ring
  · rw [← a2]
    ring

/-- The standard boost of the light ray itself does nothing. -/
theorem nullBoost_lightRay : nullBoost Gauge.q = 1 := by
  have h1 : azimuth Gauge.q = 0 := by
    simp [azimuth, Gauge.q]
  have h2 : polar Gauge.q = 0 := by
    simp [polar, Gauge.q]
  have h3 : Gauge.q 0 = 1 := rfl
  rw [nullBoost, h1, h2, h3, Wigner.rotZ_zero, rotY_zero, boostZ_one, Matrix.one_mul,
    Matrix.one_mul]

/-- The standard boost of a massless momentum, as an element of the group. -/
def nullFrame (p : Wigner.Shell 0) : Wigner.timeKeeping :=
  Wigner.mkFrame (nullBoost p.momentum) (nullBoost_isFrame p.momentum p.energy_pos)
    (nullBoost_time p.momentum p.energy_pos)

/-- The standard boost carries the light ray to every point of the massless shell. -/
theorem nullFrame_smul (p : Wigner.Shell 0) : nullFrame p • Wigner.lightRay = p := by
  have hp : Wigner.interval p.momentum = 0 := by
    rw [p.on_shell]
    norm_num
  exact Wigner.Shell.ext (nullBoost_q hp p.energy_pos)

/-- The standard boost of the light ray is doing nothing. -/
theorem nullFrame_lightRay : nullFrame Wigner.lightRay = 1 :=
  Wigner.toMatrix_injective nullBoost_lightRay

/-- One massless momentum, one family: every two points of the massless shell are turned into
each other by a change of frame. -/
theorem null_shell_is_one_orbit (p p' : Wigner.Shell 0) :
    ∃ Λ : Wigner.timeKeeping, Λ • p = p' := by
  refine ⟨nullFrame p' * (nullFrame p)⁻¹, ?_⟩
  rw [mul_smul, inv_smul_eq_iff.mpr (nullFrame_smul p).symm, nullFrame_smul]

/-- The two-state representation acting on the column of two amplitudes. -/
def twoStateRep (n : ℤ) : fullLittleGroup →* Module.End ℂ (Fin 2 → ℂ) :=
  MonoidHom.comp
    ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ →* Module.End ℂ (Fin 2 → ℂ)) (twoState n)

/-- The two-state representation multiplies the column of amplitudes by its matrix. -/
theorem twoStateRep_apply (n : ℤ) (g : fullLittleGroup) (x : Fin 2 → ℂ) :
    twoStateRep n g x = twoState n g *ᵥ x :=
  rfl

/-- **The two states cannot be split.** For `n ≠ 0`, the only subspaces of the two amplitudes
that every element of the little group with mirrors carries into themselves are zero and
everything. A quarter of a turn, scaled to `n`, tells the two states apart, and the mirror
trades them. -/
theorem twoStateRep_irreducible (n : ℤ) (hn : n ≠ 0) (S : Submodule ℂ (Fin 2 → ℂ))
    (hS : ∀ g : fullLittleGroup, ∀ x ∈ S, twoStateRep n g x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases hb : S = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨_, hrot, hmir⟩ := twoState_spec n
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  set θ : ℝ := Real.pi / (2 * n) with hθ
  have hnθ : (n : ℂ) * (θ : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [hθ]
    push_cast
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have e1 : Complex.exp (-((n : ℂ) * (θ : ℂ)) * I) = -I := by
    rw [hnθ, ← Complex.ofReal_neg, exp_neg_quarter]
  have e2 : Complex.exp ((n : ℂ) * (θ : ℂ) * I) = I := by
    rw [hnθ, exp_quarter]
  have hR : twoStateRep n (rotationM θ) x = ![-I * x 0, I * x 1] := by
    rw [twoStateRep_apply, hrot, e1, e2]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM : ∀ y : Fin 2 → ℂ, twoStateRep n mirrorM y = ![y 1, y 0] := by
    intro y
    rw [twoStateRep_apply, hmir]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hRS : twoStateRep n (rotationM θ) x ∈ S := hS _ x hxS
  have hplus : x + I • twoStateRep n (rotationM θ) x ∈ S := S.add_mem hxS (S.smul_mem I hRS)
  have hminus : x - I • twoStateRep n (rotationM θ) x ∈ S := S.sub_mem hxS (S.smul_mem I hRS)
  have hall : (![1, 0] : Fin 2 → ℂ) ∈ S → S = ⊤ := by
    intro h0
    have h1 : (![0, 1] : Fin 2 → ℂ) ∈ S := by
      have := hS mirrorM _ h0
      rw [hM] at this
      simpa using this
    rw [eq_top_iff]
    intro y _
    have hy : y = y 0 • (![1, 0] : Fin 2 → ℂ) + y 1 • (![0, 1] : Fin 2 → ℂ) := by
      ext i
      fin_cases i <;> simp
    rw [hy]
    exact S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx0
      ext i
      fin_cases i
      · exact h0
      · exact h1
    apply hall
    have := hS mirrorM _ (S.smul_mem ((2 * x 1)⁻¹) hminus)
    convert this using 1
    rw [hM, hR]
    have h2 : (2 * x 1) ≠ 0 := mul_ne_zero two_ne_zero h1
    ext i
    fin_cases i
    · show (1 : ℂ) = (2 * x 1)⁻¹ * (x 1 - I * (I * x 1))
      rw [show x 1 - I * (I * x 1) = 2 * x 1 by linear_combination (-x 1) * Complex.I_sq,
        inv_mul_cancel₀ h2]
    · show (0 : ℂ) = (2 * x 1)⁻¹ * (x 0 - I * (-I * x 0))
      rw [show x 0 - I * (-I * x 0) = 0 by linear_combination x 0 * Complex.I_sq, mul_zero]
  · apply hall
    have := S.smul_mem ((2 * x 0)⁻¹) hplus
    convert this using 1
    rw [hR]
    have h2 : (2 * x 0) ≠ 0 := mul_ne_zero two_ne_zero h0
    ext i
    fin_cases i
    · show (1 : ℂ) = (2 * x 0)⁻¹ * (x 0 + I * (-I * x 0))
      rw [show x 0 + I * (-I * x 0) = 2 * x 0 by linear_combination (-x 0) * Complex.I_sq,
        inv_mul_cancel₀ h2]
    · show (0 : ℂ) = (2 * x 0)⁻¹ * (x 1 + I * (I * x 1))
      rw [show x 1 + I * (I * x 1) = 0 by linear_combination x 1 * Complex.I_sq, mul_zero]

/-- **The premises of `finrank_eq_two` can all hold.** For `n ≠ 0` the two-state
representation sends every shift to the identity, cannot be split, and holds the nonzero
state `(1, 0)` of helicity `n`. So `finrank_eq_two` is not empty. -/
theorem twoStateRep_meets_finrank_eq_two (n : ℤ) (hn : n ≠ 0) :
    (∀ a b : ℝ, twoStateRep n (shiftM a b) = 1) ∧
      (∀ S : Submodule ℂ (Fin 2 → ℂ),
        (∀ g : fullLittleGroup, ∀ x ∈ S, twoStateRep n g x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      (n : ℝ) ≠ 0 ∧ (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 ∧
      ∀ θ : ℝ, twoStateRep n (rotationM θ) (Pi.single 0 1)
        = Complex.exp (-(((n : ℝ) : ℂ) * θ) * I) • (Pi.single 0 1 : Fin 2 → ℂ) := by
  obtain ⟨hs, hrot, _⟩ := twoState_spec n
  refine ⟨fun a b => ?_, twoStateRep_irreducible n hn, by exact_mod_cast hn, ?_, fun θ => ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [twoStateRep_apply, hs, Matrix.one_mulVec, Module.End.one_apply]
  · intro h
    have := congrFun h 0
    simp at this
  · rw [twoStateRep_apply, hrot]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The massless particle with helicities `n` and `-n`.** Wigner's construction of
`Wigner.lean`, run with the light ray in place of the particle at rest, the standard boost
`nullFrame`, and the two-state representation of the little group with mirrors. A wave
function gives two amplitudes at each point of the massless shell, one for each helicity. -/
def masslessParticle (n : ℤ) :
    Wigner.timeKeeping →* Module.End ℂ (Wigner.Shell 0 → (Fin 2 → ℂ)) :=
  Wigner.inducedRep Wigner.lightRay nullFrame nullFrame_smul (twoStateRep n)

/-- At the light ray, the massless particle responds to its little group through the
two-state representation and through nothing else. -/
theorem masslessParticle_at_lightRay (n : ℤ) (g : fullLittleGroup)
    (ψ : Wigner.Shell 0 → (Fin 2 → ℂ)) :
    masslessParticle n (g : Wigner.timeKeeping) ψ Wigner.lightRay
      = twoState n g *ᵥ ψ Wigner.lightRay := by
  have h := Wigner.induced_stabilizer Wigner.lightRay nullFrame nullFrame_smul (twoStateRep n)
    nullFrame_lightRay g ψ
  exact h.trans (twoStateRep_apply n _ _)

/-- **The massless particle has two states of helicity.** At the light ray, the sideways
shifts change nothing, the turn by `θ` multiplies the first amplitude by `exp(-i n θ)` and the
second by `exp(i n θ)`, and the mirror trades the two amplitudes. -/
theorem massless_two_helicities (n : ℤ) (ψ : Wigner.Shell 0 → (Fin 2 → ℂ)) :
    (∀ a b : ℝ, masslessParticle n (shiftM a b : Wigner.timeKeeping) ψ Wigner.lightRay
        = ψ Wigner.lightRay) ∧
      (∀ θ : ℝ, masslessParticle n (rotationM θ : Wigner.timeKeeping) ψ Wigner.lightRay
        = ![Complex.exp (-(n * θ) * I) * ψ Wigner.lightRay 0,
            Complex.exp (n * θ * I) * ψ Wigner.lightRay 1]) ∧
      masslessParticle n (mirrorM : Wigner.timeKeeping) ψ Wigner.lightRay
        = ![ψ Wigner.lightRay 1, ψ Wigner.lightRay 0] := by
  obtain ⟨hs, hr, hm⟩ := twoState_spec n
  refine ⟨fun a b => ?_, fun θ => ?_, ?_⟩
  · rw [masslessParticle_at_lightRay, hs, Matrix.one_mulVec]
  · rw [masslessParticle_at_lightRay, hr]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [masslessParticle_at_lightRay, hm]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **A sharp momentum stays sharp.** In the massless particle, the state with the sharp
momentum `p` and the two amplitudes `w` goes to the state with the sharp momentum `Λ p`, with
`w` turned by the two-state matrix of the left-over piece of `Λ`. -/
theorem masslessParticle_single (n : ℤ) (Λ : Wigner.timeKeeping) (p : Wigner.Shell 0)
    (w : Fin 2 → ℂ) [DecidableEq (Wigner.Shell 0)] :
    masslessParticle n Λ (Pi.single p w)
      = Pi.single (Λ • p) (twoState n
          (Wigner.wignerElement Wigner.lightRay nullFrame nullFrame_smul Λ p) *ᵥ w) := by
  rw [← twoStateRep_apply]
  exact Wigner.induced_single Wigner.lightRay nullFrame nullFrame_smul (twoStateRep n) Λ p w

end

end FromAxioms.Helicity
