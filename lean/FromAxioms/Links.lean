import FromAxioms.AdSKilling
import FromAxioms.AntiDeSitter
import FromAxioms.Connections
import FromAxioms.Continuity
import FromAxioms.Exchange
import FromAxioms.Forces
import FromAxioms.Gauge
import FromAxioms.HigherSpin
import FromAxioms.Holography
import FromAxioms.Horizon
import FromAxioms.Maxwell
import FromAxioms.QED
import FromAxioms.QEDGauge
import FromAxioms.QEDScattering
import FromAxioms.QuantumField
import FromAxioms.Relativity
import FromAxioms.Soft
import FromAxioms.Spin
import FromAxioms.SpinStatistics
import FromAxioms.Wigner

/-!
# Arrows of the proof map

An arrow of the proof map says that one box is used to get the next. Each theorem in this file
makes such an arrow concrete: its proof applies a result proved for an earlier box and uses it
to establish a claim of a later box. The theorems are grouped as they were written; each group
begins with a short list naming its arrows and the theorems that close them. Extra physical
hypotheses, where a theorem needs them, are named and explained in its docstring.
-/

namespace FromAxioms.Links

/-!
## Group 1: arrows into top speed, particle, half steps, polarization shift, soft factor

Each theorem below applies a result of one box of the proof map to get a claim of the next.

* `moving_bodies_of_one_mass_are_one_particle`: the energy and momentum of Step 6 lie on the
  mass shell of Step 7, so two bodies of one mass are one particle seen from two frames.
* `spin_one_ladder_in_spacetime_vectors_has_three_rungs`: the rotations of Step 7, acting on
  the space part of a spacetime vector, have a top state of spin one whose ladder has exactly
  `2 s + 1 = 3` rungs.
* `polarization_shift_drops_out_since_shifts_act_trivially`: since the sideways shifts do
  nothing to the finitely many states of a massless carrier, the same odds in every frame
  make the shift of the polarization drop out.
* `soft_factor_of_particle_in_its_rest_frame`: for a particle of Step 7, the soft factor is
  `-e (p·ε) / (m ω)`, with `ω > 0` the carrier's energy in the particle's rest frame. So the
  factor grows like `1 / ω` as that energy goes to zero.
-/

section Group1

open Matrix

noncomputable section

/-! ### A top speed, then a particle -/

/-- **Bodies of one mass are one particle.** Work in units where the top speed is `1`. A
body of mass `m > 0` that moves along x with a velocity `w` below the top speed has, by
Step 6, energy `γ m` and momentum `γ m w`, with `γ = 1 / √(1 - w²)`. Step 6's relation
`E² = (p c)² + (m c²)²` (`Relativity.energy_momentum`) says exactly that this energy and
momentum lie on the mass shell of mass `m` used in Step 7. So, by `Wigner.shell_is_one_orbit`,
two such bodies moving at velocities `u` and `v` are turned into each other by a change of
frame that keeps the direction of time: they are one particle seen from two frames. -/
theorem moving_bodies_of_one_mass_are_one_particle {m : ℝ} (hm : 0 < m) {u v : ℝ}
    (hu : |u| < 1) (hv : |v| < 1) :
    ∃ (P Q : Wigner.Shell m) (Λ : Wigner.timeKeeping),
      P.momentum = ![Relativity.gam 1 u * m, Relativity.gam 1 u * m * u, 0, 0] ∧
      Q.momentum = ![Relativity.gam 1 v * m, Relativity.gam 1 v * m * v, 0, 0] ∧
      Λ • P = Q := by
  -- Step 6: the energy and momentum of a body moving at `w` lie on the mass shell
  have shell : ∀ w : ℝ, |w| < 1 → ∃ P : Wigner.Shell m,
      P.momentum = ![Relativity.gam 1 w * m, Relativity.gam 1 w * m * w, 0, 0] := by
    intro w hw
    have hw' : w ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hw
    have hv' : -w ∈ (Relativity.lorentz 1).Vel :=
      abs_lt.mp (show |-w| < 1 by rwa [abs_neg])
    obtain ⟨hp, he, hE, -⟩ := Relativity.lorentz_energy_momentum 1 one_pos m hv'
    rw [he, hp, neg_neg] at hE
    have hpos : 0 < Relativity.gam 1 w * m := mul_pos (Relativity.gam_pos one_pos hw') hm
    refine ⟨⟨![Relativity.gam 1 w * m, Relativity.gam 1 w * m * w, 0, 0], ?_, hpos⟩, rfl⟩
    show -(Relativity.gam 1 w * m) ^ 2 + (Relativity.gam 1 w * m * w) ^ 2 + 0 ^ 2 + 0 ^ 2
      = -m ^ 2
    linear_combination -hE
  obtain ⟨P, hP⟩ := shell u hu
  obtain ⟨Q, hQ⟩ := shell v hv
  -- Step 7: any two momenta of one mass are linked by a change of frame
  obtain ⟨Λ, hΛ⟩ := Wigner.shell_is_one_orbit hm P Q
  exact ⟨P, Q, Λ, hP, hQ, hΛ⟩

/-! ### The rotations of a particle at rest, then the spin ladder -/

/-- **The spin-one part of a spacetime vector has a ladder of three rungs.** The rotation
generators `J1`, `J2`, `J3` of special relativity, which generate the changes of frame that
leave a particle at rest alone, obey the rotation rules `[J1, J2] = i J3` and its cyclic
copies (`Spin.lorentz_generators`). Let them act on the four components of a spacetime vector.
The time component is left alone by every rotation: it is a separate state of spin zero. The
three space components form the spin-one part, such as the polarization of a massive
spin-one particle. The circular polarization
`ε₊ = (0, 1, i, 0)` has spin `s = 1` along z and cannot be raised. So `Spin.spin_ladder`
applies: stepping down from `ε₊` with `J1 - i J2` gives zero after `2 s + 1 = 3` steps. The
first two steps do not give zero, so the ladder has exactly three rungs, the three spin states
of a massive spin-one particle. -/
theorem spin_one_ladder_in_spacetime_vectors_has_three_rungs :
    ((Matrix.toLinAlgEquiv' Spin.Vec.J1 - Complex.I • Matrix.toLinAlgEquiv' Spin.Vec.J2) ^ 3)
        Gauge.pol = 0 ∧
      ((Matrix.toLinAlgEquiv' Spin.Vec.J1 - Complex.I • Matrix.toLinAlgEquiv' Spin.Vec.J2) ^ 2)
        Gauge.pol ≠ 0 := by
  have hL := Spin.lorentz_generators
  -- the rotation rules, carried from matrices to the maps they define
  have hxy := congrArg (fun X => Matrix.toLinAlgEquiv' X) hL.J1_J2
  have hyz := congrArg (fun X => Matrix.toLinAlgEquiv' X) hL.J2_J3
  have hzx := congrArg (fun X => Matrix.toLinAlgEquiv' X) hL.J3_J1
  simp only [map_sub, map_mul, map_smul] at hxy hyz hzx
  -- `ε₊` has spin `1` along z
  have hz : Matrix.toLinAlgEquiv' Spin.Vec.J3 Gauge.pol = (1 : ℂ) • Gauge.pol := by
    rw [Matrix.toLinAlgEquiv'_apply, one_smul]
    ext i
    fin_cases i <;> simp [Spin.Vec.J3, Gauge.pol, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  -- and it cannot be raised
  have htop : (Matrix.toLinAlgEquiv' Spin.Vec.J1 + Complex.I • Matrix.toLinAlgEquiv' Spin.Vec.J2)
      Gauge.pol = 0 := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLinAlgEquiv'_apply,
      Matrix.toLinAlgEquiv'_apply]
    ext i
    fin_cases i <;>
      simp [Spin.Vec.J1, Spin.Vec.J2, Gauge.pol]
  have hψ : Gauge.pol ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [Gauge.pol] at h1
  refine ⟨Spin.spin_ladder _ _ _ hxy hyz hzx Gauge.pol hψ 1 hz htop 2 (by norm_num), ?_⟩
  -- two steps down from `ε₊` give `(0, -2, 2 i, 0)`, which is not zero
  intro h0
  have h1 := congrFun h0 1
  rw [pow_two, Module.End.mul_apply] at h1
  simp [Matrix.toLinAlgEquiv'_apply, Spin.Vec.J1, Spin.Vec.J2, Gauge.pol, dotProduct,
    Fin.sum_univ_four] at h1
  norm_num at h1

/-! ### A massless particle, then the shift of the polarization -/

/-- **The shift drops out because the sideways shifts do nothing.** Take a massless carrier
with momentum `q` along z. Its states are vectors `ψ` with finitely many entries. The changes
of frame that leave `q` alone act on these states through three generators: `J` for the
rotation about the direction of motion and `A`, `B` for the two sideways shifts. They obey
the rules found in Step 7: `A` and `B` commute, `[J, A] = i B`, `[J, B] = -i A`, and `B` is
Hermitian because the symmetries keep probabilities. As in `Spin.lean`, a generator `X`
stands for the change `exp(-i X)`, so the shift `Gauge.shiftFrame a b` turns the state `ψ`
into `exp(-i (a A + b B)) ψ`.

Three named assumptions.
* `hM`, the same odds in every frame (S1): the amplitude `M p ψ` for giving off the carrier
  in the state `ψ`, while the other particles have momenta `p`, is the same for an observer
  in a frame shifted sideways, who sees the shifted momenta and the shifted state.
* `hcov`: the formula `amp` that field theory gives for the amplitude, in terms of momenta
  and a polarization vector, is built from pieces that do not depend on the frame.
* `hrep`: with the carrier's momentum `q` and the circular polarization `ε₊`, that formula
  is the amplitude for one fixed state `ψ₀`, the state of helicity `+1`.

`Spin.translations_act_trivially` gives `A = 0` and `B = 0`, so the shift leaves every state
of the carrier as it was. Then `hM` and `hrep` say that the formula gives the same answer in
every frame shifted sideways, and `Gauge.frame_invariance_iff_shift_invariance` turns this
into the claim of Step 9: the formula does not notice the shift `ε₊ → ε₊ + c q` of the
polarization, for any complex number `c`. -/
theorem polarization_shift_drops_out_since_shifts_act_trivially {n ι : Type*} [Fintype n]
    [DecidableEq n] (J A B : Matrix n n ℂ) (hB : B.IsHermitian) (hAB : A * B = B * A)
    (hJA : J * A - A * J = Complex.I • B) (hJB : J * B - B * J = -(Complex.I • A))
    (M : (ι → Fin 4 → ℂ) → (n → ℂ) → ℂ)
    (hM : ∀ (a b : ℝ) (p : ι → Fin 4 → ℂ) (ψ : n → ℂ),
      M (fun i => Gauge.act (Gauge.shiftFrame a b) (p i))
          (NormedSpace.exp (-(Complex.I • ((a : ℂ) • A + (b : ℂ) • B))) *ᵥ ψ) = M p ψ)
    (amp : (ι → Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (hcov : ∀ (a b : ℝ) (p : ι → Fin 4 → ℂ) (k e : Fin 4 → ℂ),
      amp (fun i => Gauge.act (Gauge.shiftFrame a b) (p i)) (Gauge.act (Gauge.shiftFrame a b) k)
        (Gauge.act (Gauge.shiftFrame a b) e) = amp p k e)
    (ψ₀ : n → ℂ) (hrep : ∀ p : ι → Fin 4 → ℂ, amp p Gauge.qC Gauge.pol = M p ψ₀)
    (c : ℂ) (p : ι → Fin 4 → ℂ) :
    amp p Gauge.qC (Gauge.pol + c • Gauge.qC) = amp p Gauge.qC Gauge.pol := by
  -- Step 7: on finitely many levels the sideways shifts act as zero
  obtain ⟨hA0, hB0⟩ := Spin.translations_act_trivially J A B hB hAB hJA hJB
  -- so an observer in a shifted frame assigns the formula the same value
  have hsame : ∀ (a b : ℝ) (p : ι → Fin 4 → ℂ),
      amp (fun i => Gauge.act (Gauge.shiftFrame a b) (p i)) Gauge.qC Gauge.pol
        = amp p Gauge.qC Gauge.pol := by
    intro a b p
    have h := hM a b p ψ₀
    simp only [hA0, hB0, smul_zero, add_zero, neg_zero, NormedSpace.exp_zero,
      Matrix.one_mulVec] at h
    rw [hrep, hrep, h]
  exact (Gauge.frame_invariance_iff_shift_invariance amp hcov).mp hsame c p

/-! ### A particle, then the soft factor -/

/-- The product of two spacetime vectors is the same in every frame. -/
theorem minkowski_kept_by_wigner_frame {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : Wigner.IsFrame Λ) (u w : Fin 4 → ℝ) :
    Forces.minkowski (Λ *ᵥ u) (Λ *ᵥ w) = Forces.minkowski u w := by
  have polar : ∀ x y : Fin 4 → ℝ, Forces.minkowski x y
      = (Wigner.interval (x + y) - Wigner.interval x - Wigner.interval y) / 2 := by
    intro x y
    simp only [Forces.minkowski_apply, Wigner.interval, Pi.add_apply]
    ring
  rw [polar, polar u w, ← Matrix.mulVec_add, hΛ.interval_mulVec, hΛ.interval_mulVec,
    hΛ.interval_mulVec]

/-- **The soft factor of a particle, seen from its rest frame.** Let `p` be a momentum of a
particle of mass `m > 0`, a point of the mass shell of Step 7, and let a massless carrier
with momentum `q`, positive energy and polarization `ε` across `q` be given off. By
`Wigner.shell_is_one_orbit` there is a change of frame `Λ` that keeps the direction of time
and carries the particle at rest to `p`. Seen from the particle's rest frame the carrier has
the energy `ω = (Λ⁻¹ q)₀`, and `ω > 0`. Spacetime products are the same in every frame, so
`p·q = -m ω`. Then `Soft.scalar_soft_factor_outgoing`, vertex over propagator, gives the
soft factor `e (p·ε) / (p·q) = -e (p·ε) / (m ω)`. So the factor grows like `1 / ω`
as the carrier's energy `ω` in the rest frame of the particle goes to zero. -/
theorem soft_factor_of_particle_in_its_rest_frame {m : ℝ} (hm : 0 < m) (p : Wigner.Shell m)
    (q ε : Fin 4 → ℝ) (hq : Wigner.interval q = 0) (hq0 : 0 < q 0)
    (hε : Forces.minkowski q ε = 0) (e : ℝ) :
    ∃ Λ : Wigner.timeKeeping, Λ • Wigner.rest hm = p ∧
      0 < (Wigner.toMatrix Λ⁻¹ *ᵥ q) 0 ∧
      e * Forces.minkowski (p.momentum + (p.momentum + q)) ε /
          (Forces.minkowski (p.momentum + q) (p.momentum + q) + m ^ 2)
        = -(e * Forces.minkowski p.momentum ε / (m * (Wigner.toMatrix Λ⁻¹ *ᵥ q) 0)) := by
  -- Step 7: the momentum `p` is the particle at rest seen from another frame
  obtain ⟨Λ, hΛ⟩ := Wigner.shell_is_one_orbit hm (Wigner.rest hm) p
  have hp : p.momentum = Wigner.toMatrix Λ *ᵥ ![m, 0, 0, 0] := by
    rw [← hΛ]
    rfl
  have hback : Wigner.toMatrix Λ *ᵥ (Wigner.toMatrix Λ⁻¹ *ᵥ q) = q := by
    rw [Matrix.mulVec_mulVec, ← Wigner.toMatrix_mul, mul_inv_cancel, Wigner.toMatrix_one,
      Matrix.one_mulVec]
  -- the carrier's energy in the rest frame is positive
  have hω : 0 < (Wigner.toMatrix Λ⁻¹ *ᵥ q) 0 :=
    (Wigner.isFrame_toMatrix Λ⁻¹).forward (Wigner.toMatrix_time Λ⁻¹) q hq.le hq0
  -- `p·q = -m ω`, computed in the rest frame
  have hpq : Forces.minkowski p.momentum q = -(m * (Wigner.toMatrix Λ⁻¹ *ᵥ q) 0) := by
    calc Forces.minkowski p.momentum q
        = Forces.minkowski (Wigner.toMatrix Λ *ᵥ ![m, 0, 0, 0])
            (Wigner.toMatrix Λ *ᵥ (Wigner.toMatrix Λ⁻¹ *ᵥ q)) := by rw [hback, ← hp]
      _ = Forces.minkowski ![m, 0, 0, 0] (Wigner.toMatrix Λ⁻¹ *ᵥ q) :=
          minkowski_kept_by_wigner_frame (Wigner.isFrame_toMatrix Λ) _ _
      _ = -(m * (Wigner.toMatrix Λ⁻¹ *ᵥ q) 0) := by
          rw [Forces.minkowski_apply]
          simp
  have hpp : Forces.minkowski p.momentum p.momentum = -m ^ 2 := by
    have h := p.on_shell
    rw [Wigner.interval] at h
    rw [Forces.minkowski_apply]
    linear_combination h
  have hqq : Forces.minkowski q q = 0 := by
    rw [Wigner.interval] at hq
    rw [Forces.minkowski_apply]
    linear_combination hq
  refine ⟨Λ, hΛ, hω, ?_⟩
  -- Step 9: vertex over propagator
  rw [Soft.scalar_soft_factor_outgoing Forces.minkowski Forces.minkowski_symm p.momentum q ε m e
    hpp hqq hε, hpq]
  ring

end

end Group1

/-!
## Group 2: arrows into Dirac, spin and statistics, Fock space

Each main theorem below applies a result of the box an arrow starts from, to prove something
that the box the arrow ends at claims. The other theorems are helpers, or show that the
assumptions of a main theorem can be met.

* `dirac_momenta_form_one_orbit` (particle to Dirac): the momenta at which Dirac's equation
  has a solution of positive energy are exactly the momenta that a change of frame reaches
  from the particle at rest. It uses Wigner's `shell_is_one_orbit`.
* `clifford_spin_is_one_half` (half steps to Dirac): in every representation of Clifford's
  rule a top spin state has spin `1/2`, and its ladder has two rungs. It uses
  `Spin.spin_is_half_integer` and `Spin.spin_ladder`.
* `creation_rule_sign` (exchange to Fock space): if the creation operators obey
  `a†(k) a†(l) + ζ a†(l) a†(k) = 0` and some pair `a†(k₀) a†(l₀)` is not zero, then `ζ` is
  `+1` or `-1`, so the rule is a commutator or an anticommutator. It uses
  `Exchange.exchange_sign`.
* `pair_swap_sign_is_spin_sum_parity` (exchange to spin and statistics): the sign that a swap
  of two quanta gives is the parity of the spin sum. It uses `Exchange.exchange_sign`.
* `spin_one_sum_is_even` (particle to spin and statistics): the spin sum of a particle of spin
  one with mass is the even matrix `η + p pᵀ / m²`. It uses Wigner's `shell_is_one_orbit`.
-/

section Group2

open Matrix

noncomputable section

/-! ### A particle is a mass and a spin, and Dirac's mass shell -/

/-- **Dirac's mass shell is one of Wigner's families.** Take the standard Dirac matrices and
a mass `m > 0`. A momentum `q` has positive energy and carries a nonzero solution of Dirac's
equation `(γ·q) u = i m u` exactly when some change of frame that keeps the direction of time
carries the particle at rest, `(m, 0, 0, 0)`, to `q`. So the momenta of a Dirac particle are
one family of the kind that Wigner's construction starts from.

One way round, `QED.dirac_solution_iff` puts `q` on the mass shell, and Wigner's
`shell_is_one_orbit` (any two momenta of one mass are linked by a change of frame) gives the
change of frame. The other way round, a change of frame keeps the mass shell and the sign of
the energy, so `QED.dirac_solution_iff` gives a solution. -/
theorem dirac_momenta_form_one_orbit {m : ℝ} (hm : 0 < m) (q : Fin 4 → ℝ) :
    (0 < q 0 ∧ ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ Soft.slash Soft.gam q *ᵥ u = (Complex.I * m) • u) ↔
      ∃ Λ : Wigner.timeKeeping, Wigner.toMatrix Λ *ᵥ ![m, 0, 0, 0] = q := by
  constructor
  · rintro ⟨hq0, hsol⟩
    have hshell := (QED.dirac_solution_iff q m).mp hsol
    let qs : Wigner.Shell m :=
      { momentum := q
        on_shell := by
          unfold Wigner.interval
          linarith
        energy_pos := hq0 }
    obtain ⟨Λ, hΛ⟩ := Wigner.shell_is_one_orbit hm (Wigner.rest hm) qs
    exact ⟨Λ, congrArg Wigner.Shell.momentum hΛ⟩
  · rintro ⟨Λ, hΛ⟩
    have hmom : (Λ • Wigner.rest hm).momentum = q := hΛ
    have h1 := (Λ • Wigner.rest hm).on_shell
    have h2 := (Λ • Wigner.rest hm).energy_pos
    rw [hmom] at h1 h2
    refine ⟨h2, (QED.dirac_solution_iff q m).mpr ?_⟩
    unfold Wigner.interval at h1
    linarith

/-! ### Spin comes in half steps, and a Dirac spinor has spin one half -/

section HalfSteps

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The generator of rotations in the plane of the space directions `i` and `j`, made from a
family `γ` of Dirac matrices: `-(i/2) γᵢ γⱼ`. For the standard matrices it is `QED.spin i j`. -/
def cliffordSpin (γ : Fin 4 → Matrix n n ℂ) (i j : Fin 4) : Matrix n n ℂ :=
  -(Complex.I / 2) • (γ i * γ j)

/-- A rule for commutators of matrices holds for the linear maps they give. -/
private theorem matrix_commutator_toLin {A B C : Matrix n n ℂ} (h : A * B - B * A = Complex.I • C) :
    toLinAlgEquiv' A * toLinAlgEquiv' B - toLinAlgEquiv' B * toLinAlgEquiv' A
      = Complex.I • toLinAlgEquiv' C := by
  rw [← map_mul, ← map_mul, ← map_sub, h, map_smul]

/-- Raising after lowering differs from lowering after raising by twice the third
generator. -/
private theorem raise_lower_commutator {S : Type*} [Ring S] [Algebra ℂ S] (X Y Z : S)
    (h : X * Y - Y * X = Complex.I • Z) :
    (X + Complex.I • Y) * (X - Complex.I • Y)
      = (X - Complex.I • Y) * (X + Complex.I • Y) + (2 : ℂ) • Z := by
  have key : (X + Complex.I • Y) * (X - Complex.I • Y) - (X - Complex.I • Y) * (X + Complex.I • Y)
      = (-2 * Complex.I) • (X * Y - Y * X) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  have hI : (-2 * Complex.I * Complex.I : ℂ) = 2 := by
    linear_combination (-2 : ℂ) * Complex.I_mul_I
  rw [h, smul_smul, hI] at key
  rw [← key]
  abel

/-- **A Dirac spinor has spin one half.** Take any complex matrices `γ 0, γ 1, γ 2, γ 3` of
any size that obey Clifford's rule. Their rotation generators are `Jx = -(i/2) γ₂γ₃`,
`Jy = -(i/2) γ₃γ₁` and `Jz = -(i/2) γ₁γ₂`. Let `ψ ≠ 0` be a top state: `Jz ψ = s ψ`, and the
raising operator `Jx + i Jy` sends `ψ` to zero. Then `s = 1/2`, and the ladder below `ψ` has
exactly `2 s + 1 = 2` rungs: one step down with `Jx - i Jy` gives a nonzero state, and two
steps down give zero.

The proof applies the box on half steps. Clifford's rule gives `Jz² = 1/4`, so `s` is `1/2`
or `-1/2`. `Spin.spin_is_half_integer` says that `2 s` is one of `0, 1, 2, 3` and so on, which
rules out `-1/2`. With `2 s = 1`, `Spin.spin_ladder` says that two steps down give zero. The
rotation rules that both results need come from `QED.lorentz_algebra_of_clifford`. -/
theorem clifford_spin_is_one_half (γ : Fin 4 → Matrix n n ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * Forces.eta μ ν) • (1 : Matrix n n ℂ))
    (ψ : n → ℂ) (hψ : ψ ≠ 0) (s : ℂ) (hz : cliffordSpin γ 1 2 *ᵥ ψ = s • ψ)
    (htop : (cliffordSpin γ 2 3 + Complex.I • cliffordSpin γ 3 1) *ᵥ ψ = 0) :
    s = 1 / 2 ∧ (cliffordSpin γ 2 3 - Complex.I • cliffordSpin γ 3 1) *ᵥ ψ ≠ 0 ∧
      (cliffordSpin γ 2 3 - Complex.I • cliffordSpin γ 3 1) ^ 2 *ᵥ ψ = 0 := by
  -- Clifford's rule, written out for the four matrices
  have sq : ∀ μ, γ μ * γ μ = Forces.eta μ μ • (1 : Matrix n n ℂ) := QED.gamma_square γ hγ
  have anti : ∀ μ ν, μ ≠ ν → γ μ * γ ν + γ ν * γ μ = 0 := by
    intro μ ν h
    rw [hγ, Forces.eta_of_ne h, mul_zero, zero_smul]
  have hL := QED.lorentz_algebra_of_clifford (γ 0) (γ 1) (γ 2) (γ 3)
    (by rw [sq, Forces.eta_00, neg_one_smul]) (by rw [sq, Forces.eta_11, one_smul])
    (by rw [sq, Forces.eta_22, one_smul]) (by rw [sq, Forces.eta_33, one_smul])
    (anti 0 1 (by decide)) (anti 0 2 (by decide)) (anti 0 3 (by decide))
    (anti 1 2 (by decide)) (anti 1 3 (by decide)) (anti 2 3 (by decide))
  have cxy : cliffordSpin γ 2 3 * cliffordSpin γ 3 1 - cliffordSpin γ 3 1 * cliffordSpin γ 2 3
      = Complex.I • cliffordSpin γ 1 2 := hL.J1_J2
  have cyz : cliffordSpin γ 3 1 * cliffordSpin γ 1 2 - cliffordSpin γ 1 2 * cliffordSpin γ 3 1
      = Complex.I • cliffordSpin γ 2 3 := hL.J2_J3
  have czx : cliffordSpin γ 1 2 * cliffordSpin γ 2 3 - cliffordSpin γ 2 3 * cliffordSpin γ 1 2
      = Complex.I • cliffordSpin γ 3 1 := hL.J3_J1
  -- the same rules for the linear maps, where the half-steps box applies
  have hz' : toLinAlgEquiv' (cliffordSpin γ 1 2) ψ = s • ψ := by
    rw [toLinAlgEquiv'_apply]
    exact hz
  have hraise : toLinAlgEquiv' (cliffordSpin γ 2 3)
      + Complex.I • toLinAlgEquiv' (cliffordSpin γ 3 1)
      = toLinAlgEquiv' (cliffordSpin γ 2 3 + Complex.I • cliffordSpin γ 3 1) := by
    rw [map_add, map_smul]
  have hlower : toLinAlgEquiv' (cliffordSpin γ 2 3)
      - Complex.I • toLinAlgEquiv' (cliffordSpin γ 3 1)
      = toLinAlgEquiv' (cliffordSpin γ 2 3 - Complex.I • cliffordSpin γ 3 1) := by
    rw [map_sub, map_smul]
  have htop' : (toLinAlgEquiv' (cliffordSpin γ 2 3)
      + Complex.I • toLinAlgEquiv' (cliffordSpin γ 3 1)) ψ = 0 := by
    rw [hraise, toLinAlgEquiv'_apply]
    exact htop
  -- `2 s` is a whole number
  obtain ⟨k, hk⟩ := Spin.spin_is_half_integer _ _ _ (matrix_commutator_toLin cxy)
    (matrix_commutator_toLin cyz) (matrix_commutator_toLin czx) ψ hψ s hz' htop'
  -- `Jz² = 1/4`, so `s² = 1/4`
  have hsq : cliffordSpin γ 1 2 * cliffordSpin γ 1 2 = (1 / 4 : ℂ) • (1 : Matrix n n ℂ) := by
    have h := QED.plane_square γ hγ (μ := 1) (ν := 2) (by decide) Forces.eta_22
    rw [Forces.eta_11, one_smul] at h
    rw [cliffordSpin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, smul_neg, ← neg_smul]
    congr 1
    linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  have hs2 : s * s = 1 / 4 := by
    have h1 : (cliffordSpin γ 1 2 * cliffordSpin γ 1 2) *ᵥ ψ = (s * s) • ψ := by
      rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, hz, smul_smul]
    rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have h2 : (s * s - 1 / 4) • ψ = 0 := by rw [sub_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hψ
  -- `s = -1/2` would make `2 s = -1`, which is not a whole number
  have hs : s = 1 / 2 := by
    have hfac : (s - 1 / 2) * (s + 1 / 2) = 0 := by linear_combination hs2
    rcases mul_eq_zero.mp hfac with h | h
    · linear_combination h
    · exfalso
      have h2 : (k : ℂ) = -1 := by
        rw [← hk]
        linear_combination 2 * h
      have h3 := congrArg Complex.re h2
      rw [Complex.natCast_re, Complex.neg_re, Complex.one_re] at h3
      have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  -- two steps down give zero
  have hlad := Spin.spin_ladder _ _ _ (matrix_commutator_toLin cxy) (matrix_commutator_toLin cyz)
    (matrix_commutator_toLin czx) ψ hψ s hz' htop' 1 (by rw [hs]; norm_num)
  rw [hlower, ← map_pow, toLinAlgEquiv'_apply] at hlad
  -- one step down does not give zero
  have hne : (cliffordSpin γ 2 3 - Complex.I • cliffordSpin γ 3 1) *ᵥ ψ ≠ 0 := by
    intro h0
    have hc :=
      raise_lower_commutator (cliffordSpin γ 2 3) (cliffordSpin γ 3 1) (cliffordSpin γ 1 2) cxy
    have hl : ((cliffordSpin γ 2 3 + Complex.I • cliffordSpin γ 3 1)
        * (cliffordSpin γ 2 3 - Complex.I • cliffordSpin γ 3 1)) *ᵥ ψ = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hr : ((cliffordSpin γ 2 3 - Complex.I • cliffordSpin γ 3 1)
        * (cliffordSpin γ 2 3 + Complex.I • cliffordSpin γ 3 1)
        + (2 : ℂ) • cliffordSpin γ 1 2) *ᵥ ψ = ψ := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, htop, Matrix.mulVec_zero, zero_add,
        Matrix.smul_mulVec, hz, smul_smul, hs]
      norm_num
    rw [hc, hr] at hl
    exact hψ hl
  exact ⟨hs, hne, hlad⟩

/-- The assumption is not empty. For the standard Dirac matrices `Soft.gam`, the first basis
spinor is a top state, with `s = 1/2`. -/
theorem dirac_top_spin_state :
    cliffordSpin Soft.gam 1 2 *ᵥ ![1, 0, 0, 0] = (1 / 2 : ℂ) • ![1, 0, 0, 0] ∧
      (cliffordSpin Soft.gam 2 3 + Complex.I • cliffordSpin Soft.gam 3 1) *ᵥ ![1, 0, 0, 0]
        = 0 := by
  refine ⟨?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp [cliffordSpin, Soft.gam, Soft.g1, Soft.g2, Soft.g3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
    all_goals first
      | ring1
      | linear_combination (-1 / 2 : ℂ) * Complex.I_sq

end HalfSteps

/-! ### The exchange sign is decided by the spin -/

section Exchange

variable {K R : Type*} [Ring R] [Algebra ℂ R]

/-- Swapping the two labels of a table indexed by pairs. For a table of pair states this is
the swap of the two particles. -/
def pairLabelSwap : (K → K → R) →ₗ[ℂ] (K → K → R) where
  toFun f k l := f l k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The exchange rule of creation operators has the sign `+1` or `-1`.** Suppose that the
operators `a†(k)` that create the quanta of a field obey `a†(k) a†(l) + ζ a†(l) a†(k) = 0` for
one number `ζ` and all labels `k` and `l`, and that some pair `a†(k₀) a†(l₀)` is not zero.
Then swapping the two quanta of the pair states `a†(k) a†(l)` multiplies them by `-ζ`. Two
swaps change nothing, so `Exchange.exchange_sign` says that `-ζ` is `+1` or `-1`. -/
theorem creation_rule_sign (ad : K → R) (ζ : ℂ)
    (hrule : ∀ k l, ad k * ad l + ζ • (ad l * ad k) = 0) (k₀ l₀ : K)
    (hpair : ad k₀ * ad l₀ ≠ 0) : ζ = 1 ∨ ζ = -1 := by
  have hP : (pairLabelSwap (K := K) (R := R)) ∘ₗ pairLabelSwap = LinearMap.id := rfl
  have hΨ : (fun k l => ad k * ad l) ≠ 0 := fun h => hpair (congrFun (congrFun h k₀) l₀)
  have hswap : pairLabelSwap (fun k l => ad k * ad l) = (-ζ) • (fun k l => ad k * ad l) := by
    funext k l
    show ad l * ad k = (-ζ) • (ad k * ad l)
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact hrule l k
  rcases Exchange.exchange_sign pairLabelSwap hP _ hΨ (-ζ) hswap with h | h
  · right
    linear_combination -h
  · left
    linear_combination -h

/-- **Spin decides the exchange sign.** Let the quanta of a field be created by operators
`a†(k)` that obey `a†(k) a†(l) + ζ a†(l) a†(k) = 0` for one number `ζ`, with some pair
`a†(k₀) a†(l₀)` not zero. Let the field obey causality in the form used by
`SpinStatistics.causality_forces_statistics_and_antimatter`: `D` is the two-point function,
even at spacelike separation and not zero at the spacelike `x`, `κ` and `lam` are the weights
of the particle and antiparticle parts, and `ε` is the parity of the spin sum (`+1` if even,
`-1` if odd).

The physical assumption that links the two is the usual one of quantum field theory: the
field at two points obeys the same rule as its creation operators. So the same `ζ` appears in
the causality condition, where `ζ = -1` is a commutator and `ζ = +1` an anticommutator.

Conclusion: swapping two quanta multiplies the pair by `ε`, and the antiparticle part has the
same weight as the particle part. For spin 0 (`ε = +1`) the pair is unchanged, for spin 1/2
(`ε = -1`) it changes sign.

The proof applies the exchange box: `Exchange.exchange_sign`, as in `creation_rule_sign`,
shows that `ζ` is `+1` or `-1`, which is the hypothesis on `ζ` that the causality argument
needs. That argument then gives `ζ ε = -1`. -/
theorem pair_swap_sign_is_spin_sum_parity (ad : K → R) (ζ : ℂ)
    (hrule : ∀ k l, ad k * ad l + ζ • (ad l * ad k) = 0) (k₀ l₀ : K)
    (hpair : ad k₀ * ad l₀ ≠ 0)
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < SpinStatistics.interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < SpinStatistics.interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ζ * ((ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    (∀ k l, ad l * ad k = (ε : ℂ) • (ad k * ad l)) ∧ ‖κ‖ = ‖lam‖ := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ (z : ℂ) = ζ := by
    have hΨ : (fun k l => ad k * ad l) ≠ 0 := fun h => hpair (congrFun (congrFun h k₀) l₀)
    have hswap : pairLabelSwap (fun k l => ad k * ad l) = (-ζ) • fun k l => ad k * ad l := by
      funext k l
      show ad l * ad k = (-ζ) • (ad k * ad l)
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact hrule l k
    rcases Exchange.exchange_sign pairLabelSwap rfl _ hΨ (-ζ) hswap with h | h
    · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination h⟩
    · exact ⟨1, Or.inl rfl, by push_cast; linear_combination h⟩
  have hc : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((z * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0 := by
    rw [← hcausal]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := SpinStatistics.causality_forces_statistics_and_antimatter D hD x hx hDx
    κ lam hfield ε z hε hz hc
  have hεz : (ε : ℂ) = -(z : ℂ) := by
    rcases hz with rfl | rfl
    · have : ε = -1 := by linarith
      rw [this]
      push_cast
      ring
    · have : ε = 1 := by linarith
      rw [this]
      push_cast
      ring
  refine ⟨fun k l => ?_, h2⟩
  rw [hεz, neg_smul, eq_neg_iff_add_eq_zero]
  exact hrule l k

/-- **Two quanta of a field of spin one half change sign when swapped.** The case of
`pair_swap_sign_is_spin_sum_parity` for spin 1/2. Here `ε` is whatever number makes the spin
sum `SpinStatistics.weylSum` obey `weylSum (-p) = ε weylSum p`. Then the creation operators
anticommute, so the pair states are antisymmetric, and the antiparticle part has the same
weight as the particle part.

The proof applies `Exchange.exchange_sign`, as in `creation_rule_sign`, to get `ζ = ±1`,
which `SpinStatistics.spin_half_needs_anticommutator` needs, and that theorem gives
`ζ = +1`. -/
theorem spin_half_quanta_anticommute (ad : K → R) (ζ : ℂ)
    (hrule : ∀ k l, ad k * ad l + ζ • (ad l * ad k) = 0) (k₀ l₀ : K)
    (hpair : ad k₀ * ad l₀ ≠ 0)
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < SpinStatistics.interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < SpinStatistics.interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0) (ε : ℝ)
    (hparity : ∀ p, SpinStatistics.weylSum (-p) = (ε : ℂ) • SpinStatistics.weylSum p)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ζ * ((ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    (∀ k l, ad l * ad k = -(ad k * ad l)) ∧ ‖κ‖ = ‖lam‖ := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ (z : ℂ) = ζ := by
    have hΨ : (fun k l => ad k * ad l) ≠ 0 := fun h => hpair (congrFun (congrFun h k₀) l₀)
    have hswap : pairLabelSwap (fun k l => ad k * ad l) = (-ζ) • fun k l => ad k * ad l := by
      funext k l
      show ad l * ad k = (-ζ) • (ad k * ad l)
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact hrule l k
    rcases Exchange.exchange_sign pairLabelSwap rfl _ hΨ (-ζ) hswap with h | h
    · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination h⟩
    · exact ⟨1, Or.inl rfl, by push_cast; linear_combination h⟩
  have hc : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((z * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0 := by
    rw [← hcausal]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := SpinStatistics.spin_half_needs_anticommutator D hD x hx hDx κ lam hfield
    ε z hparity hz hc
  refine ⟨fun k l => ?_, h2⟩
  rw [eq_neg_iff_add_eq_zero]
  have h := hrule l k
  rw [h1, Complex.ofReal_one, one_smul] at h
  exact h

/-- The assumptions on the creation operators can be met by a pair that changes sign, with a
nonzero product. On the basis `1, e₁, e₂, e₁e₂` of the algebra of two anticommuting letters,
multiplying from the left by `e₁` and by `e₂` gives two 4×4 matrices. Each squares to zero,
the two anticommute, and their product is not zero. -/
theorem anticommuting_creation_pair_exists :
    ∃ ad : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ k l, ad k * ad l + (1 : ℂ) • (ad l * ad k) = 0) ∧ ad 0 * ad 1 ≠ 0 := by
  refine ⟨![!![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]], ?_, ?_⟩
  · intro k l
    fin_cases k <;> fin_cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h30 := congrFun (congrFun h 3) 0
    simp at h30

end Exchange

/-! ### A particle of spin one: its spin sum is even -/

/-- The spin-one sum at rest, `diag(0, 1, 1, 1)`, is the metric plus the square of the time
direction. -/
private theorem spin_one_rest_sum_eq :
    (Matrix.diagonal ![0, 1, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ)
      = Gauge.metric + vecMulVec ![1, 0, 0, 0] ![1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.metric]

/-- **The spin sum of a particle of spin one with mass is even.** Let `m > 0` and let
`spinSum p` be the spin sum of a particle of spin one at the momentum `p` of the mass shell.
Two physical facts fix it.

* At rest the spin states are the three directions of space, so the sum there is
  `diag(0, 1, 1, 1)`.
* A change of frame `Λ` moves the spin states with it (Wigner's construction turns them by a
  rotation), so `spinSum (Λ p) = Λ (spinSum p) Λᵀ`.

Then at every momentum `q` of the shell the sum is `SpinStatistics.vectorSum m q`, that is
`η + q qᵀ / m²`, and it takes the same value at the reversed momentum `-q`. So the spin-one
sum is even, as the spin-statistics box uses.

The proof applies Wigner's `shell_is_one_orbit`: every `q` on the shell is `Λ` applied to the
particle at rest, so the two facts determine the sum at `q`. Evenness is then
`SpinStatistics.vectorSum_even`. -/
theorem spin_one_sum_is_even {m : ℝ} (hm : 0 < m)
    (spinSum : Wigner.Shell m → Matrix (Fin 4) (Fin 4) ℝ)
    (hcov : ∀ (Λ : Wigner.timeKeeping) (p : Wigner.Shell m),
      spinSum (Λ • p) = Wigner.toMatrix Λ * spinSum p * (Wigner.toMatrix Λ)ᵀ)
    (hrest : spinSum (Wigner.rest hm) = Matrix.diagonal ![0, 1, 1, 1]) (q : Wigner.Shell m) :
    spinSum q = SpinStatistics.vectorSum m q.momentum ∧
      spinSum q = SpinStatistics.vectorSum m (-q.momentum) := by
  obtain ⟨Λ, hΛ⟩ := Wigner.shell_is_one_orbit hm (Wigner.rest hm) q
  have hA : Wigner.IsFrame (Wigner.toMatrix Λ) := Wigner.isFrame_toMatrix Λ
  have hq : Wigner.toMatrix Λ *ᵥ ![m, 0, 0, 0] = q.momentum := by
    rw [← hΛ]
    rfl
  have he : Wigner.toMatrix Λ *ᵥ ![1, 0, 0, 0] = m⁻¹ • q.momentum := by
    have hv : (![m, 0, 0, 0] : Fin 4 → ℝ) = m • ![1, 0, 0, 0] := by
      ext i
      fin_cases i <;> simp
    rw [← hq, hv, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
  have key : spinSum q = SpinStatistics.vectorSum m q.momentum := by
    calc spinSum q = spinSum (Λ • Wigner.rest hm) := by rw [hΛ]
      _ = Wigner.toMatrix Λ * Matrix.diagonal ![0, 1, 1, 1] * (Wigner.toMatrix Λ)ᵀ := by
          rw [hcov, hrest]
      _ = Gauge.metric + (m⁻¹ * m⁻¹) • vecMulVec q.momentum q.momentum := by
          rw [spin_one_rest_sum_eq, Matrix.mul_add, Matrix.add_mul, hA.row, Matrix.mul_vecMulVec,
            Matrix.vecMulVec_mul, Matrix.vecMul_transpose, he, smul_vecMulVec, vecMulVec_smul,
            smul_smul]
      _ = SpinStatistics.vectorSum m q.momentum := by
          unfold SpinStatistics.vectorSum
          congr 2
          field_simp
  exact ⟨key, key.trans (SpinStatistics.vectorSum_even m q.momentum).symm⟩

/-- The assumptions of `spin_one_sum_is_even` can be met: the matrix `η + p pᵀ / m²` itself
moves with every change of frame and is `diag(0, 1, 1, 1)` at rest. -/
theorem vectorSum_is_a_spin_one_sum {m : ℝ} (hm : 0 < m) :
    (∀ (Λ : Wigner.timeKeeping) (p : Wigner.Shell m),
      SpinStatistics.vectorSum m (Λ • p).momentum
        = Wigner.toMatrix Λ * SpinStatistics.vectorSum m p.momentum * (Wigner.toMatrix Λ)ᵀ) ∧
      SpinStatistics.vectorSum m (Wigner.rest hm).momentum = Matrix.diagonal ![0, 1, 1, 1] := by
  refine ⟨fun Λ p => ?_, ?_⟩
  · have hA : Wigner.IsFrame (Wigner.toMatrix Λ) := Wigner.isFrame_toMatrix Λ
    have hη : (Horizon.eta : Matrix (Fin 4) (Fin 4) ℝ) = Gauge.metric := rfl
    rw [Wigner.smul_momentum]
    unfold SpinStatistics.vectorSum
    rw [hη, Matrix.mul_add, Matrix.add_mul, hA.row, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  · have hm0 : m ≠ 0 := hm.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpinStatistics.vectorSum, Wigner.rest, Horizon.eta]
    field_simp
    ring

end

end Group2

/-!
## Group 3: arrows into free field, wave equation, push and pull

Each theorem below applies a result of one box of the proof map to get a claim of the next.

* `heisenberg_rule_from_schrodinger` (Schrödinger's equation, then the free field): the
  Hermitian `H` that Schrödinger's equation gives makes every observable change at the rate
  `i (H O - O H)`. That is the rule the free field uses to get its wave equation.
* `field_wave_iff_moving_particle` (a particle is a mass and a spin, then the free field):
  a plane wave of positive energy solves the field's equation exactly when its energy and
  momentum are those of the particle at rest, seen from a moving frame.
* `wave_equation_fixes_free_hamiltonian` (Schrödinger's equation, then the slow particle):
  if packets of plane waves obey Schrödinger's wave equation, the `H` that Schrödinger's
  equation leaves open is `k² / 2m` on each plane wave.
* `like_charges_repel_and_masses_attract` (forces from exchanged quanta, then push and pull):
  the potential energy of two sources is minus their exchange times a positive number, so a
  spin-1 carrier pushes like charges apart and a spin-2 carrier pulls masses together.
-/

section Group3

open Matrix

noncomputable section

/-! ### Schrödinger's equation gives the free field its rule of change -/

/-- **The free field's rule of change comes from Schrödinger's equation.** Take any family
`U t` of reversible changes that composes like time, keeps probabilities and is continuous.
The Schrödinger box (`Continuity.schrodinger_from_continuity`) gives a Hermitian `H` with
`dU/dt = -(i H) U`. Seen at time `t`, an observable `O` is `U(t)⋆ O U(t)`. It changes at the
rate `U(t)⋆ (rate H O) U(t)`, where `rate H O = i (H O - O H)`, and its second derivative is
`U(t)⋆ (rate H (rate H O)) U(t)`. At time zero these are `rate H O` and
`rate H (rate H O)`: the rule `dO/dt = i (H O - O H)` that the free field box starts from,
and the quantity that `QuantumField.lattice_klein_gordon` computes to be `-K q` for the
field `q`. So the rates in the field's wave equation are real time derivatives of the
observables under the evolution that Schrödinger's equation describes.

The setting is a complete normed algebra, for example the `N × N` complex matrices. The
field operators of the free field are unbounded, so this checks the rule, not its use there. -/
theorem heisenberg_rule_from_schrodinger {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    (U : ℝ → A) (hgroup : ∀ s t, U (s + t) = U s * U t)
    (hunit : ∀ t, star (U t) * U t = 1) (hcont : Continuous U) :
    ∃ H : A, star H = H ∧ ∀ (O : A) (t : ℝ),
      HasDerivAt (fun s => star (U s) * O * U s)
        (star (U t) * QuantumField.rate H O * U t) t ∧
      HasDerivAt (deriv fun s => star (U s) * O * U s)
        (star (U t) * QuantumField.rate H (QuantumField.rate H O) * U t) t := by
  obtain ⟨H, hH, hd⟩ := Continuity.schrodinger_from_continuity U hgroup hunit hcont
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have first : ∀ (O : A) (t : ℝ), HasDerivAt (fun s => star (U s) * O * U s)
      (star (U t) * QuantumField.rate H O * U t) t := by
    intro O t
    have h : HasDerivAt (fun s => star (U s) * O * U s)
        (star (-(Complex.I • H) * U t) * O * U t
          + star (U t) * O * (-(Complex.I • H) * U t)) t :=
      ((hd t).star.mul_const O).mul (hd t)
    have hs : star (-(Complex.I • H) * U t) = star (U t) * (Complex.I • H) := by
      rw [star_mul, star_neg, star_smul, hH, hI, neg_smul, neg_neg]
    rw [hs] at h
    convert h using 1
    simp only [QuantumField.rate, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul,
      mul_neg, mul_assoc, smul_sub]
    abel
  refine ⟨H, hH, fun O t => ⟨first O t, ?_⟩⟩
  have e : (deriv fun s => star (U s) * O * U s)
      = fun s => star (U s) * QuantumField.rate H O * U s :=
    funext fun s => (first O s).deriv
  rw [e]
  exact first (QuantumField.rate H O) t

/-- **The field's wave equation holds in real time.** Take a family `U t` as in the
Schrödinger box, and the Hermitian `H` it gives (through `heisenberg_rule_from_schrodinger`).
Suppose field operators `q x`, one per site `x`, and a coupling matrix `K` satisfy the
conclusion of `QuantumField.lattice_klein_gordon` for this `H`: the double rate of `q x` is
`-∑ y, K x y • q y`. Then the field seen at time `t`, `q_t x = U(t)⋆ (q x) U(t)`, obeys the
box's wave equation as an equation in time: the second time derivative of `q_t x` is
`-∑ y, K x y • q_t y`, at every time `t`, not only at time zero.

The hypothesis is the free field box's computed result. It cannot be fed in from
`lattice_klein_gordon` itself here, because the canonical rule `q p - p q = i` has no
solution in a complete normed algebra; it can be met by finite matrices when `H` is
diagonal and each `q x` links levels whose energies differ by the right frequencies. -/
theorem field_wave_equation_holds_in_time {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    (U : ℝ → A) (hgroup : ∀ s t, U (s + t) = U s * U t)
    (hunit : ∀ t, star (U t) * U t = 1) (hcont : Continuous U) :
    ∃ H : A, star H = H ∧ ∀ {X : Type*} [Fintype X] (K : Matrix X X ℝ) (q : X → A),
      (∀ x, QuantumField.rate H (QuantumField.rate H (q x)) = -∑ y, (K x y : ℂ) • q y) →
      ∀ (x : X) (t : ℝ), HasDerivAt (deriv fun s => star (U s) * q x * U s)
        (-∑ y, (K x y : ℂ) • (star (U t) * q y * U t)) t := by
  obtain ⟨H, hH, hrule⟩ := heisenberg_rule_from_schrodinger U hgroup hunit hcont
  refine ⟨H, hH, fun K q hkg x t => ?_⟩
  have h := (hrule (q x) t).2
  rw [hkg x] at h
  convert h using 1
  rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc]

/-! ### The waves of the free field are the particle -/

/-- **A wave of the free field is the particle at rest, seen from a moving frame.** Take a
mass `m > 0` and a plane wave `exp(i (p 1 x + p 2 y + p 3 z - p 0 t))` of positive energy
`p 0`. It solves the field's Klein-Gordon equation of mass `m` (at one event, and then at
every event) exactly when a change of frame that keeps the direction of time carries the
energy and momentum `(m, 0, 0, 0)` of a particle at rest to `p`.

One way uses the particle box: the momenta of mass `m` are one family, any two linked by a
change of frame (`Wigner.shell_is_one_orbit`). The other way is `QuantumField.mass_shell_wave`.
So the waves of the field are the momentum states of one particle of mass `m`. -/
theorem field_wave_iff_moving_particle {m : ℝ} (hm : 0 < m) (p : Fin 4 → ℝ) (hp0 : 0 < p 0)
    (t x y z : ℝ) :
    QuantumField.KleinGordon m (QuantumField.shellWave p) t x y z ↔
      ∃ Λ : Wigner.timeKeeping, Wigner.toMatrix Λ *ᵥ ![m, 0, 0, 0] = p := by
  constructor
  · intro h
    let P : Wigner.Shell m :=
      ⟨p, (QuantumField.shell_wave_solves_klein_gordon m p t x y z).mp h, hp0⟩
    obtain ⟨Λ, hΛ⟩ := Wigner.shell_is_one_orbit hm (Wigner.rest hm) P
    exact ⟨Λ, congrArg Wigner.Shell.momentum hΛ⟩
  · rintro ⟨Λ, hΛ⟩
    have h := QuantumField.mass_shell_wave (Λ • Wigner.rest hm) t x y z
    rwa [Wigner.smul_momentum, show (Wigner.rest hm).momentum = ![m, 0, 0, 0] from rfl,
      hΛ] at h

/-! ### The wave equation fixes the `H` that Schrödinger's equation leaves open -/

/-- **Plane waves with different wave numbers are independent.** If a finite sum of the
waves `exp(i k x)`, with different wave numbers `k`, vanishes at every `x`, then every
coefficient is zero. This is Dedekind's independence of characters. -/
theorem plane_waves_linearly_independent {n : ℕ} (k : Fin n → ℝ) (hk : Function.Injective k)
    (c : Fin n → ℂ) (h : ∀ x : ℝ, ∑ i, c i * QuantumField.phase (k i * x) = 0) (i : Fin n) :
    c i = 0 := by
  let χ : Fin n → (Multiplicative ℝ →* ℂ) := fun i =>
    { toFun := fun x => QuantumField.phase (k i * Multiplicative.toAdd x)
      map_one' := by simp [QuantumField.phase]
      map_mul' := fun x y => by
        simp only [toAdd_mul, mul_add, QuantumField.phase_add] }
  have hχ : Function.Injective χ := by
    intro i j hij
    have hfun : (fun x : ℝ => QuantumField.phase (k i * x))
        = fun x => QuantumField.phase (k j * x) := by
      funext x
      exact DFunLike.congr_fun hij (Multiplicative.ofAdd x)
    have hd : ∀ l, HasDerivAt (fun x : ℝ => QuantumField.phase (k l * x))
        ((k l : ℂ) * Complex.I * QuantumField.phase (k l * 0)) 0 := fun l =>
      QuantumField.phase_derivative (f := fun x => k l * x) (u := k l)
        (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (k l))
    have hdi := hd i
    rw [hfun] at hdi
    have he := hdi.unique (hd j)
    simp [QuantumField.phase] at he
    exact hk he
  have hli := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp χ hχ
  rw [Fintype.linearIndependent_iff] at hli
  refine hli c ?_ i
  funext x
  simpa [χ, Finset.sum_apply] using h (Multiplicative.toAdd x)

/-- **The wave equation fixes the `H` of a free particle.** Take `n` plane waves
`exp(i k x)` with different wave numbers `k`, and an `n × n` matrix `U t` for each time:
column `j` holds the amplitudes, at time `t`, of the packet that starts as the plane wave
number `j`. Suppose `U` composes like time, is unitary and is continuous. The Schrödinger
box (`Continuity.schrodinger_for_matrices`) then gives a Hermitian `H` with
`dU/dt = -(i H) U`, but it does not say which `H`. Suppose also that each packet obeys the
wave equation `i ∂ψ/∂t = -(1/2m) ∂²ψ/∂x²` of the slow particle box at the start (time zero
is enough). Then `U` obeys Schrödinger's equation with `H` the diagonal matrix of the
energies `k² / 2m`, the energy of a free particle. This `H` is the only one, since it is
`i dU/dt` at time zero. `free_packet_meets_wave_assumptions` shows the assumptions can be
met. The proof compares the two sides wave by wave, using
`plane_waves_linearly_independent`. -/
theorem wave_equation_fixes_free_hamiltonian {n : ℕ} (m : ℝ) (k : Fin n → ℝ)
    (hk : Function.Injective k) (U : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hgroup : ∀ s t, U (s + t) = U s * U t) (hunit : ∀ t, (U t)ᴴ * U t = 1)
    (hcont : ∀ i j, Continuous fun t => U t i j)
    (hwave : ∀ j x, QuantumField.schrodingerResidual m
      (fun u y => ∑ i, U u i j * QuantumField.phase (k i * y)) 0 x = 0) :
    ∀ t i j, HasDerivAt (fun s => U s i j)
      ((-(Complex.I • Matrix.diagonal fun l => ((k l ^ 2 / (2 * m) : ℝ) : ℂ)) * U t) i j) t := by
  obtain ⟨H, -, hd⟩ := Continuity.schrodinger_for_matrices U hgroup hunit hcont
  have hU0 : U 0 = 1 := by
    have h1 : U 0 = U 0 * U 0 := by simpa using hgroup 0 0
    calc U 0 = ((U 0)ᴴ * U 0) * U 0 := by rw [hunit 0, Matrix.one_mul]
      _ = (U 0)ᴴ * (U 0 * U 0) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [← h1, hunit 0]
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun l => ((k l ^ 2 / (2 * m) : ℝ) : ℂ)
    with hD
  suffices hH : H = D by
    rw [← hH]
    exact hd
  -- at the start, the packet of the plane wave `j` has the residual `Σ (H l j - D l j) e^{ikx}`
  have key : ∀ j x, ∑ l, (H l j - D l j) * QuantumField.phase (k l * x) = 0 := by
    intro j x
    have ht : HasDerivAt (fun u => ∑ l, U u l j * QuantumField.phase (k l * x))
        (∑ l, (-(Complex.I • H) * U 0) l j * QuantumField.phase (k l * x)) 0 :=
      HasDerivAt.fun_sum fun l _ => (hd 0 l j).mul_const _
    have hs : QuantumField.second (fun y => ∑ l, U 0 l j * QuantumField.phase (k l * y)) x
        = -((k j : ℂ) ^ 2) * QuantumField.phase (k j * x) := by
      have e : (fun y => ∑ l, U 0 l j * QuantumField.phase (k l * y))
          = fun y => QuantumField.phase (k j * y) := by
        funext y
        simp [hU0, Matrix.one_apply]
      rw [e]
      exact QuantumField.phase_second (f := fun y => k j * y) (u := k j)
        (fun y => by simpa using (hasDerivAt_id' y).const_mul (k j)) x
    have h := hwave j x
    simp only [QuantumField.schrodingerResidual] at h
    rw [ht.deriv, hs, hU0] at h
    have e1 : Complex.I * ∑ l, (-(Complex.I • H) * 1 : Matrix (Fin n) (Fin n) ℂ) l j
          * QuantumField.phase (k l * x)
        = ∑ l, H l j * QuantumField.phase (k l * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.mul_one, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (-(H l j * QuantumField.phase (k l * x))) * Complex.I_mul_I
    have e2 : ∑ l, (H l j - D l j) * QuantumField.phase (k l * x)
        = ∑ l, H l j * QuantumField.phase (k l * x)
          - ((k j ^ 2 / (2 * m) : ℝ) : ℂ) * QuantumField.phase (k j * x) := by
      simp only [hD, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e1] at h
    rw [e2]
    push_cast
    linear_combination h
  ext i j
  exact sub_eq_zero.mp (plane_waves_linearly_independent k hk (fun l => H l j - D l j) (key j) i)

/-- **The assumptions of `wave_equation_fixes_free_hamiltonian` can be met.** Let the
plane wave of wave number `k` turn its phase at the rate `k² / 2m`. Then `U` composes like
time, is unitary and continuous, and every packet obeys the wave equation at the start. -/
theorem free_packet_meets_wave_assumptions {n : ℕ} (m : ℝ) (k : Fin n → ℝ) :
    let U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      Matrix.diagonal fun l => QuantumField.phase (-(k l ^ 2 / (2 * m) * t))
    (∀ s t, U (s + t) = U s * U t) ∧ (∀ t, (U t)ᴴ * U t = 1) ∧
      (∀ i j, Continuous fun t => U t i j) ∧
      ∀ j x, QuantumField.schrodingerResidual m
        (fun u y => ∑ i, U u i j * QuantumField.phase (k i * y)) 0 x = 0 := by
  intro U
  refine ⟨fun s t => ?_, fun t => ?_, fun i j => ?_, fun j x => ?_⟩
  · simp only [U, Matrix.diagonal_mul_diagonal, ← QuantumField.phase_add]
    congr 1
    funext l
    ring_nf
  · simp only [U, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    simp only [Pi.star_apply]
    rw [Complex.star_def, Complex.conj_mul', QuantumField.norm_phase]
    simp
  · simp only [U, Matrix.diagonal_apply]
    split_ifs
    · unfold QuantumField.phase
      fun_prop
    · exact continuous_const
  · have e : (fun u y => ∑ i, U u i j * QuantumField.phase (k i * y))
        = QuantumField.wave (k j) (k j ^ 2 / (2 * m)) := by
      funext u y
      simp only [U, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, QuantumField.wave, ← QuantumField.phase_add]
      congr 1
      ring
    rw [e, QuantumField.wave_residual, sub_self]
    simp

/-! ### The sign of an exchange decides push or pull -/

/-- **The potential energy of two sources that exchange a carrier.** The carrier is made of
independent copies `c` of the lattice field of the exchange box. Copy `c` enters the exchange
with the weight `w c`: its coupling is `K / w c`, so the inverse of its coupling is
`w c • G`. The first source sits at the site `x` and feeds copy `c` with the strength `a c`.
The second sits at `y` and feeds it with `b c`. The potential energy is the part of the
energy that needs both sources. -/
def pairPotential {C X : Type*} [Fintype C] [Fintype X] [DecidableEq X] (G : Matrix X X ℝ)
    (w : C → ℝ) (x y : X) (a b : C → ℝ) : ℝ :=
  ∑ c, (QuantumField.sourceEnergy (w c • G) (QuantumField.twoSources x y (a c) (b c))
    - QuantumField.sourceEnergy (w c • G) (QuantumField.twoSources x y (a c) 0)
    - QuantumField.sourceEnergy (w c • G) (QuantumField.twoSources x y 0 (b c)))

/-- **The potential energy is minus the exchange.** For each copy, the energy of two sources
is the energy of each alone minus the part `a b (w G) x y` that needs both
(`QuantumField.two_source_energy`). Adding up the copies, the potential energy is
`-(Σ w a b) G x y`: minus the exchange of the two sources, times the field's response
`G x y` at one site to a source at the other. -/
theorem pairPotential_eq_neg_exchange {C X : Type*} [Fintype C] [Fintype X] [DecidableEq X]
    (K G : Matrix X X ℝ) (hK : ∀ x y, K x y = K y x) (hG : K * G = 1) (w : C → ℝ)
    (hw : ∀ c, w c ≠ 0) (x y : X) (a b : C → ℝ) :
    pairPotential G w x y a b = -(∑ c, w c * a c * b c) * G x y := by
  unfold pairPotential
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hKc : ∀ x y, ((w c)⁻¹ • K) x y = ((w c)⁻¹ • K) y x := fun x y => by
    simp only [Matrix.smul_apply, hK x y]
  have hGc : ((w c)⁻¹ • K) * (w c • G) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul, inv_mul_cancel₀ (hw c), one_smul]
  rw [QuantumField.two_source_energy ((w c)⁻¹ • K) (w c • G) hKc hGc x y (a c) (b c),
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The signs `-1, 1, 1, 1` of the metric are not zero. -/
theorem metric_signs_ne_zero (μ : Fin 4) : Forces.sgn μ ≠ 0 := by
  fin_cases μ <;> simp [Forces.sgn]

/-- **A spin-1 carrier is four copies of the field.** In the gauge of `Forces`, the exchange
rule `η` of a spin-1 carrier is that of four independent copies, one for each component,
with the weights `-1, 1, 1, 1` of the metric. -/
theorem spin_one_rule_from_four_copies (J₁ J₂ : Fin 4 → ℝ) :
    ∑ μ, Forces.sgn μ * J₁ μ * J₂ μ = ∑ μ, ∑ ν, Forces.eta μ ν * J₁ μ * J₂ ν := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp [Forces.eta, ite_mul]

/-- The weights of the copies that make up a spin-2 carrier: the sixteen components
`h μ ν`, with the signs `η μ μ η ν ν`, and one more copy, fed by the trace of the source,
with the weight `-1/2`. -/
def spinTwoCopyWeight : Option (Fin 4 × Fin 4) → ℝ
  | some (μ, ν) => Forces.sgn μ * Forces.sgn ν
  | none => -(1 / 2)

/-- How a source `T` feeds the copies of `spinTwoCopyWeight`: component `μ ν` gets `T μ ν`, and
the extra copy gets the trace of `T`. -/
def spinTwoCopySource (T : Fin 4 → Fin 4 → ℝ) : Option (Fin 4 × Fin 4) → ℝ
  | some (μ, ν) => T μ ν
  | none => Forces.tr T

/-- The weights of a spin-2 carrier are not zero. -/
theorem spinTwoCopyWeight_ne_zero (c : Option (Fin 4 × Fin 4)) : spinTwoCopyWeight c ≠ 0 := by
  rcases c with _ | ⟨μ, ν⟩
  · norm_num [spinTwoCopyWeight]
  · exact mul_ne_zero (metric_signs_ne_zero μ) (metric_signs_ne_zero ν)

/-- **A spin-2 carrier is seventeen copies of the field.** For symmetric sources, the
exchange rule `(η η + η η - η η) / 2` of a spin-2 carrier (`Forces.static_spin_two`) is that
of the copies of `spinTwoCopyWeight`. -/
theorem spin_two_rule_from_seventeen_copies (T₁ T₂ : Fin 4 → Fin 4 → ℝ)
    (h₂ : ∀ μ ν, T₂ μ ν = T₂ ν μ) :
    ∑ c, spinTwoCopyWeight c * spinTwoCopySource T₁ c * spinTwoCopySource T₂ c
      = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, 1 / 2 * (Forces.eta μ ρ * Forces.eta ν σ
          + Forces.eta μ σ * Forces.eta ν ρ - Forces.eta μ ν * Forces.eta ρ σ)
          * T₁ μ ν * T₂ ρ σ := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, spinTwoCopyWeight, spinTwoCopySource,
    Forces.tr, Fin.sum_univ_four, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2, Forces.sgn_3,
    Forces.eta_00, Forces.eta_11, Forces.eta_22, Forces.eta_33, Forces.eta_01, Forces.eta_02,
    Forces.eta_03, Forces.eta_10, Forces.eta_12, Forces.eta_13, Forces.eta_20, Forces.eta_21,
    Forces.eta_23, Forces.eta_30, Forces.eta_31, Forces.eta_32]
  simp only [h₂ 1 0, h₂ 2 0, h₂ 3 0, h₂ 2 1, h₂ 3 1, h₂ 3 2]
  ring

/-- A source at rest for a spin-2 carrier is symmetric. -/
theorem static_stress_symmetric (m : ℝ) (μ ν : Fin 4) :
    Forces.staticStress m μ ν = Forces.staticStress m ν μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

/-- **Like charges repel, and masses attract.** Hold two sources at the two sites of the
smallest lattice, with mass `mass ≠ 0`, as the exchange box does. The physical assumption
is how a carrier is built from that lattice field: one copy for each of its components,
entering with the weight that its exchange rule gives it. In the gauge of `Forces`, a
spin-1 carrier is four copies with the weights `-1, 1, 1, 1` of the metric
(`spin_one_rule_from_four_copies`). The weight `-1` of the time component is the sign
that the time component of a spin-1 field has in this gauge. A spin-2 carrier is the
seventeen copies of `spinTwoCopyWeight` (`spin_two_rule_from_seventeen_copies`). In both
cases the copies give back exactly the exchange rule that `Forces` uses.

By the exchange box (`QuantumField.two_source_energy`, through
`pairPotential_eq_neg_exchange`), the potential energy is minus the exchange of the two
sources times `G 0 1`, and `G 0 1 > 0`. For two charges at rest the spin-1 exchange is
`-(e₁ e₂)` (`Forces.static_spin_one`). So like charges have positive potential energy:
they push apart. For two masses at rest the spin-2 exchange is `m₁ m₂ / 2`
(`Forces.static_spin_two`). So masses have negative potential energy: they pull together.
This is the link from the sign of an exchange to push or pull. -/
theorem like_charges_repel_and_masses_attract (mass : ℝ) (hmass : mass ≠ 0)
    {e₁ e₂ m₁ m₂ : ℝ} (he : 0 < e₁ * e₂) (hm : 0 < m₁ * m₂) :
    0 < pairPotential (QuantumField.twoSiteG mass) Forces.sgn 0 1
        (Forces.staticCurrent e₁) (Forces.staticCurrent e₂) ∧
      pairPotential (QuantumField.twoSiteG mass) spinTwoCopyWeight 0 1
        (spinTwoCopySource (Forces.staticStress m₁))
        (spinTwoCopySource (Forces.staticStress m₂)) < 0 := by
  have hG := QuantumField.twoSite_green_pos mass hmass
  have hK := QuantumField.twoSiteK_symm mass
  have hinv := QuantumField.twoSite_inverse mass hmass
  constructor
  · rw [pairPotential_eq_neg_exchange _ _ hK hinv Forces.sgn metric_signs_ne_zero,
      spin_one_rule_from_four_copies, Forces.static_spin_one, neg_neg]
    exact mul_pos he hG
  · rw [pairPotential_eq_neg_exchange _ _ hK hinv spinTwoCopyWeight spinTwoCopyWeight_ne_zero,
      spin_two_rule_from_seventeen_copies _ _ (static_stress_symmetric m₂), Forces.static_spin_two,
      neg_mul]
    exact neg_neg_of_pos (mul_pos (div_pos hm two_pos) hG)

end

end Group3

/-!
## Group 4: arrows into no spin three, equivalence, symmetry group, Maxwell

Four arrows of the proof map. Each is closed by a theorem whose proof applies a result of the
box the arrow starts from.

* `soft-factor > no-spin-three`: `no_long_range_force_from_poles`. The poles of `Soft.lean`
  turn vertex over propagator into the soft factor that `HigherSpin.lean` takes as given.
  `HigherSpin.no_force_of_spin_three_or_more` then leaves no coupling for spin 3 and up.
* `soft-factor > equivalence`: `equivalence_principle_from_poles`. The same for spin 2, with
  `Soft.graviton_soft_factor_outgoing` and `Forces.equivalence_principle_iff`.
* `charge > symmetry-group`: `definite_charge_commutator`. Charge conservation
  (`Forces.charge_conservation`) wherever a particle absorbs a carrier makes the commutator of
  a definite charge with the charge of any carrier a multiple of that carrier's charge.
* `charge > maxwell`: `only_maxwell_forces_charge_conservation`. Among the equations
  `a (k·k) A + b k (k·A) = J`, only Maxwell's lets the current of a collision be its source
  only when that collision conserves charge in the sense of `Forces.charge_conservation`.
-/

section Group4

noncomputable section

/-! ### The collision of `Forces.lean`, with masses -/

/-- The signs of the four lines of the collision in `Forces.lean`: `-1` for the two particles
that enter and `+1` for the two that leave. -/
def scatterSigns : Fin 4 → ℝ := ![-1, -1, 1, 1]

/-- The couplings of the four lines: `ga` for both lines of particle `a`, `gb` for `b`. -/
def scatterCouplings {R : Type*} (ga gb : R) : Fin 4 → R := ![ga, gb, ga, gb]

/-- The masses of the four lines: `ma` for particle `a`, `mb` for particle `b`. -/
def scatterMasses (ma mb : ℝ) : Fin 4 → ℝ := ![ma, mb, ma, mb]

/-- The momenta of the four lines, as in `Forces.lean`: `a` and `b` collide head on with
energies `Ea` and `Eb` and momentum `k`, and leave deflected by the angle `θ`. -/
def scatterMomenta (Ea Eb k θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![Forces.pA Ea k, Forces.pB Eb k, Forces.pA' Ea k θ, Forces.pB' Eb k θ]

/-- Every line of the collision either enters or leaves. -/
theorem scatterSigns_pm : ∀ n, scatterSigns n = 1 ∨ scatterSigns n = -1 := by
  refine Forces.forall_fin4 ?_ ?_ ?_ ?_
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- **The four particles are real particles.** If the energy of each particle fits its mass,
`E² = m² + k²`, then each of the four momenta `p` has `p·p = -m²`, before the deflection and
after it. -/
theorem scatter_on_mass_shell (Ea Eb k θ ma mb : ℝ) (hma : Ea ^ 2 = ma ^ 2 + k ^ 2)
    (hmb : Eb ^ 2 = mb ^ 2 + k ^ 2) :
    ∀ n, Forces.minkowski (scatterMomenta Ea Eb k θ n) (scatterMomenta Ea Eb k θ n)
      = -scatterMasses ma mb n ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq θ
  refine Forces.forall_fin4 ?_ ?_ ?_ ?_
  · show Forces.minkowski ![Ea, k, 0, 0] ![Ea, k, 0, 0] = -ma ^ 2
    rw [Forces.minkowski_vec]
    linear_combination (-1 : ℝ) * hma
  · show Forces.minkowski ![Eb, -k, 0, 0] ![Eb, -k, 0, 0] = -mb ^ 2
    rw [Forces.minkowski_vec]
    linear_combination (-1 : ℝ) * hmb
  · show Forces.minkowski ![Ea, k * Real.cos θ, k * Real.sin θ, 0]
        ![Ea, k * Real.cos θ, k * Real.sin θ, 0] = -ma ^ 2
    rw [Forces.minkowski_vec]
    linear_combination (-1 : ℝ) * hma + k ^ 2 * hs
  · show Forces.minkowski ![Eb, -(k * Real.cos θ), -(k * Real.sin θ), 0]
        ![Eb, -(k * Real.cos θ), -(k * Real.sin θ), 0] = -mb ^ 2
    rw [Forces.minkowski_vec]
    linear_combination (-1 : ℝ) * hmb + k ^ 2 * hs

/-! ### Soft factor to "no spin 3": the soft factor of every spin, from the poles -/

/-- A real spacetime vector, read as a vector with complex entries. -/
def complexVec (v : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => (v i : ℂ)

/-- The spacetime product of two real vectors does not change when their entries are read as
complex numbers. -/
theorem mink_complexVec (a b : Fin 4 → ℝ) :
    HigherSpin.mink (complexVec a) (complexVec b) = ((Forces.minkowski a b : ℝ) : ℂ) := by
  simp only [HigherSpin.mink, complexVec, Forces.minkowski_apply]
  push_cast
  ring

/-- **Vertex over propagator, for a carrier of spin `j`.** A particle without spin, of mass
`m`, has momentum `p` at the outer end of its line and gives off a carrier of momentum `q`. If
the particle leaves the collision (`s = 1`), the stretch of line next to the collision carries
`p + q`. If it enters (`s = -1`), that stretch carries `p - q`. The carrier has the
polarization `e ⊗ ... ⊗ e` with `j` copies of the vector `e`. The vertex is twice the coupling
`g` times the `j`th power of `e·(p + p')/2`, the polarization dotted with the average of the
momenta `p` and `p'` on the two sides of the vertex. For spin 1 this is the vertex
`g e·(p + p')` of `Soft.scalar_soft_factor_outgoing`. The propagator is one over
`p'·p' + m²`. -/
def spinPoleTerm (j : ℕ) (s : ℝ) (g : ℂ) (m : ℝ) (p q : Fin 4 → ℝ) (e : Fin 4 → ℂ) : ℂ :=
  2 * g * (HigherSpin.mink (complexVec (p + (p + s • q))) e / 2) ^ j /
    ((Forces.minkowski (p + s • q) (p + s • q) + m ^ 2 : ℝ) : ℂ)

/-- **Each line gives one term of the soft factor.** The pole of the soft-factor box
(`Soft.pole_outgoing`, and `Soft.pole_incoming` for a particle that enters) turns the bottom of
the propagator into `± 2 p·q`. Since the polarization is across the carrier's momentum,
`e·q = 0`, the vertex is `2 g (e·p) ^ j`. Vertex over propagator is `± g (e·p) ^ j / (p·q)`:
the term of the soft factor that `HigherSpin.lean` takes as given. -/
theorem spinPoleTerm_eq (j : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) (g : ℂ) (m : ℝ)
    (p q : Fin 4 → ℝ) (e : Fin 4 → ℂ) (hp : Forces.minkowski p p = -m ^ 2)
    (hq : Forces.minkowski q q = 0) (he : HigherSpin.mink (complexVec q) e = 0) :
    spinPoleTerm j s g m p q e
      = (s : ℂ) * g * HigherSpin.mink (complexVec p) e ^ j /
          HigherSpin.mink (complexVec p) (complexVec q) := by
  have hnum : HigherSpin.mink (complexVec (p + (p + s • q))) e / 2
      = HigherSpin.mink (complexVec p) e := by
    have h : HigherSpin.mink (complexVec (p + (p + s • q))) e
        = 2 * HigherSpin.mink (complexVec p) e
          + (s : ℂ) * HigherSpin.mink (complexVec q) e := by
      simp only [HigherSpin.mink, complexVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [h, he, mul_zero, add_zero]
    ring
  have hden : Forces.minkowski (p + s • q) (p + s • q) + m ^ 2
      = 2 * s * Forces.minkowski p q := by
    rcases hs with rfl | rfl
    · rw [one_smul, Soft.pole_outgoing Forces.minkowski Forces.minkowski_symm p q m hp hq]
      ring
    · rw [neg_one_smul, ← sub_eq_add_neg,
        Soft.pole_incoming Forces.minkowski Forces.minkowski_symm p q m hp hq]
      ring
  rw [spinPoleTerm, hnum, hden, mink_complexVec]
  rcases hs with rfl | rfl
  · push_cast
    ring
  · push_cast
    ring

/-- **The soft factor of every spin, derived from the poles.** Add vertex over propagator over
all the lines of a collision. The sum is exactly the soft factor `HigherSpin.soft` with the
coupling of each line counted with a plus sign if the particle leaves and a minus sign if it
enters. -/
theorem spin_soft_factor_from_poles {ι : Type*} [Fintype ι] (j : ℕ) (s : ι → ℝ) (g : ι → ℂ)
    (m : ι → ℝ) (p : ι → Fin 4 → ℝ) (q : Fin 4 → ℝ) (e : Fin 4 → ℂ)
    (hs : ∀ n, s n = 1 ∨ s n = -1) (hp : ∀ n, Forces.minkowski (p n) (p n) = -m n ^ 2)
    (hq : Forces.minkowski q q = 0) (he : HigherSpin.mink (complexVec q) e = 0) :
    ∑ n, spinPoleTerm j (s n) (g n) (m n) (p n) q e
      = HigherSpin.soft j (fun n => (s n : ℂ) * g n) (fun n => complexVec (p n))
          (complexVec q) e := by
  simp only [HigherSpin.soft]
  exact Finset.sum_congr rfl fun n _ =>
    spinPoleTerm_eq j (s n) (hs n) (g n) (m n) (p n) q e (hp n) hq he

/-- **No long-range force of spin 3 or more, starting from the poles.** Two particles of
masses `ma` and `mb` collide head on and are deflected (the collision of `Forces.lean`). A
massless carrier of spin `j` is given off, moving up the z axis with the circular polarization
of `HigherSpin.lean`. The amplitude for this is the sum, over the four lines, of vertex over
propagator (`spinPoleTerm`), not a soft factor taken as given. Ask that this sum does not
change when a change of frame shifts the polarization by `c q`. For every spin from 3 up this
holds exactly when the carrier couples to neither particle.

The proof applies the poles of the soft-factor box (`Soft.pole_outgoing`, through
`spin_soft_factor_from_poles`) to turn the sum into the soft factor of `HigherSpin.lean`, and
then `HigherSpin.no_force_of_spin_three_or_more`. The extra hypotheses `hma` and `hmb` say that
the particles are real particles: their energies fit their masses, `E² = m² + k²`. -/
theorem no_long_range_force_from_poles (Ea Eb k θ ma mb : ℝ) (ga gb : ℂ) (hEa : 0 < Ea)
    (hEb : 0 < Eb) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) (hma : Ea ^ 2 = ma ^ 2 + k ^ 2)
    (hmb : Eb ^ 2 = mb ^ 2 + k ^ 2) (j : ℕ) (hj : 3 ≤ j) :
    (∀ c : ℂ,
      ∑ n, spinPoleTerm j (scatterSigns n) (scatterCouplings ga gb n) (scatterMasses ma mb n)
          (scatterMomenta Ea Eb k θ n) Forces.qUp (HigherSpin.pol + c • HigherSpin.qUp)
        = ∑ n, spinPoleTerm j (scatterSigns n) (scatterCouplings ga gb n)
          (scatterMasses ma mb n) (scatterMomenta Ea Eb k θ n) Forces.qUp HigherSpin.pol) ↔
      (ga = 0 ∧ gb = 0) := by
  have hp := scatter_on_mass_shell Ea Eb k θ ma mb hma hmb
  have hq : Forces.minkowski Forces.qUp Forces.qUp = 0 := by
    rw [Forces.qUp, Forces.minkowski_vec]
    ring
  have hqC : complexVec Forces.qUp = HigherSpin.qUp := by
    funext i
    fin_cases i <;> simp [complexVec, Forces.qUp, HigherSpin.qUp]
  have he : ∀ c : ℂ,
      HigherSpin.mink (complexVec Forces.qUp) (HigherSpin.pol + c • HigherSpin.qUp) = 0 := by
    intro c
    rw [hqC, HigherSpin.mink_add_smul]
    simp only [HigherSpin.qUp, HigherSpin.pol, HigherSpin.mink_vec]
    ring
  have hw : (fun n => ((scatterSigns n : ℝ) : ℂ) * scatterCouplings ga gb n)
      = HigherSpin.weights ga gb := by
    funext n
    fin_cases n <;> simp [scatterSigns, scatterCouplings, HigherSpin.weights]
  have hmom : (fun n => complexVec (scatterMomenta Ea Eb k θ n))
      = HigherSpin.momenta Ea Eb k θ := by
    funext n i
    fin_cases n <;> fin_cases i <;>
      simp [complexVec, scatterMomenta, HigherSpin.momenta, Forces.pA, Forces.pB, Forces.pA',
        Forces.pB', HigherSpin.pA, HigherSpin.pB, HigherSpin.pA', HigherSpin.pB']
  have key : ∀ c : ℂ,
      ∑ n, spinPoleTerm j (scatterSigns n) (scatterCouplings ga gb n) (scatterMasses ma mb n)
          (scatterMomenta Ea Eb k θ n) Forces.qUp (HigherSpin.pol + c • HigherSpin.qUp)
        = HigherSpin.soft j (HigherSpin.weights ga gb) (HigherSpin.momenta Ea Eb k θ)
          HigherSpin.qUp (HigherSpin.pol + c • HigherSpin.qUp) := by
    intro c
    rw [spin_soft_factor_from_poles j scatterSigns (scatterCouplings ga gb)
      (scatterMasses ma mb) (scatterMomenta Ea Eb k θ) Forces.qUp _ scatterSigns_pm hp hq
      (he c), ← hw, ← hmom, ← hqC]
  have key0 := key 0
  rw [zero_smul, add_zero] at key0
  rw [← HigherSpin.no_force_of_spin_three_or_more Ea Eb k θ ga gb hEa hEb hk hθ j hj]
  constructor
  · intro h c
    rw [← key c, ← key0]
    exact h c
  · intro h c
    rw [key c, key0]
    exact h c

/-! ### Soft factor to the equivalence principle: spin 2 from the poles -/

section Graviton

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- **Vertex over propagator for a carrier of spin 2, summed over the lines.** Line `n` has the
sign `s n` (`+1` if the particle leaves, `-1` if it enters), the coupling `g n`, the mass
`m n` and the momentum `p n` at its outer end. The vertex is the one of
`Soft.graviton_soft_factor_outgoing` without its trace part. That part is zero for a physical
polarization, which has no trace, and over the propagator it has no pole in any case. -/
def gravitonPoleSum (B : LinearMap.BilinForm ℝ V) (s g m : ι → ℝ) (p : ι → V) (q : V)
    (ε : LinearMap.BilinForm ℝ V) : ℝ :=
  ∑ n, g n * (ε (p n) (p n + s n • q) + ε (p n + s n • q) (p n)) /
    (B (p n + s n • q) (p n + s n • q) + m n ^ 2)

/-- **The soft factor of gravity, derived from the poles.** For a polarization that is
symmetric and across the carrier's momentum, the summed pole terms are the spin-2 soft factor
`Forces.soft2`. Each line is `Soft.graviton_soft_factor_outgoing`. A particle that enters is
the same computation with the carrier's momentum reversed. -/
theorem gravitonPoleSum_eq (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (s g m : ι → ℝ) (p : ι → V) (q : V) (ε : LinearMap.BilinForm ℝ V)
    (hεs : ∀ a b, ε a b = ε b a) (hs : ∀ n, s n = 1 ∨ s n = -1)
    (hp : ∀ n, B (p n) (p n) = -m n ^ 2) (hq : B q q = 0) (hεq : ∀ v, ε q v = 0) :
    gravitonPoleSum B s g m p q ε = Forces.soft2 B s g p q (fun a b => ε a b) := by
  unfold gravitonPoleSum Forces.soft2
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases hs n with h | h
  · have key := Soft.graviton_soft_factor_outgoing B hB ε hεs (p n) q (m n) (g n) 0 (hp n) hq
      hεq rfl
    rw [zero_mul, sub_zero] at key
    rw [h, one_smul, key]
    ring
  · have hεq' : ∀ v, ε (-q) v = 0 := fun v => by
      rw [map_neg, LinearMap.neg_apply, hεq, neg_zero]
    have hq' : B (-q) (-q) = 0 := by
      simp only [map_neg, LinearMap.neg_apply, neg_neg, hq]
    have key := Soft.graviton_soft_factor_outgoing B hB ε hεs (p n) (-q) (m n) (g n) 0 (hp n)
      hq' hεq' rfl
    rw [zero_mul, sub_zero] at key
    rw [h, neg_one_smul, key, map_neg, div_neg]
    ring

/-- The polarization `ε` after the shift `Forces.shift2` by `λ`, as a bilinear form:
`ε(a, b) + (q·a)(λ·b) + (λ·a)(q·b)`. -/
def gravitonShift (B : LinearMap.BilinForm ℝ V) (q lam : V) (ε : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm ℝ V :=
  ε + LinearMap.mk₂ ℝ (fun a b => B q a * B lam b + B lam a * B q b)
    (fun a a' b => by simp only [map_add]; ring)
    (fun c a b => by simp only [map_smul, smul_eq_mul]; ring)
    (fun a b b' => by simp only [map_add]; ring)
    (fun c a b => by simp only [map_smul, smul_eq_mul]; ring)

theorem gravitonShift_apply (B : LinearMap.BilinForm ℝ V) (q lam : V)
    (ε : LinearMap.BilinForm ℝ V) (a b : V) :
    gravitonShift B q lam ε a b = Forces.shift2 B q lam (fun x y => ε x y) a b := by
  simp only [gravitonShift, Forces.shift2, LinearMap.add_apply, LinearMap.mk₂_apply]
  ring

/-- **The demand of relativity on the pole terms of a spin-2 carrier.** For every allowed
polarization `ε` (symmetric, and across the carrier's momentum `q`) and every allowed shift `λ`
(`λ·q = 0`), the summed pole terms are the same before and after a change of frame shifts the
polarization. -/
def GravitonPolesInvariant (B : LinearMap.BilinForm ℝ V) (s g m : ι → ℝ) (p : ι → V) (q : V) :
    Prop :=
  ∀ (ε : LinearMap.BilinForm ℝ V) (lam : V), (∀ a b, ε a b = ε b a) → (∀ v, ε q v = 0) →
    B lam q = 0 →
      gravitonPoleSum B s g m p q (gravitonShift B q lam ε) = gravitonPoleSum B s g m p q ε

/-- For real particles and a massless carrier, the demand on the pole terms is the demand
`Forces.Invariant2` on the soft factor. -/
theorem gravitonPolesInvariant_iff (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (s g m : ι → ℝ) (p : ι → V) (q : V) (hs : ∀ n, s n = 1 ∨ s n = -1)
    (hp : ∀ n, B (p n) (p n) = -m n ^ 2) (hq : B q q = 0) (hne : ∀ n, B (p n) q ≠ 0) :
    GravitonPolesInvariant B s g m p q ↔ Forces.Invariant2 B s g p q := by
  have hshift_symm : ∀ (ε : LinearMap.BilinForm ℝ V) (lam : V), (∀ a b, ε a b = ε b a) →
      ∀ a b, gravitonShift B q lam ε a b = gravitonShift B q lam ε b a := by
    intro ε lam hε a b
    rw [gravitonShift_apply, gravitonShift_apply]
    simp only [Forces.shift2]
    rw [hε a b]
    ring
  have hshift_q : ∀ (ε : LinearMap.BilinForm ℝ V) (lam : V), (∀ v, ε q v = 0) →
      B lam q = 0 → ∀ v, gravitonShift B q lam ε q v = 0 := by
    intro ε lam hε hlam v
    rw [gravitonShift_apply]
    simp only [Forces.shift2]
    rw [hε v, hq, hlam]
    ring
  have hdiff : ∀ (ε : LinearMap.BilinForm ℝ V) (lam : V), (∀ a b, ε a b = ε b a) →
      (∀ v, ε q v = 0) → B lam q = 0 →
      gravitonPoleSum B s g m p q (gravitonShift B q lam ε) - gravitonPoleSum B s g m p q ε
        = 2 * B lam (∑ n, (s n * g n) • p n) := by
    intro ε lam hε hεq hlam
    rw [gravitonPoleSum_eq B hB s g m p q _ (hshift_symm ε lam hε) hs hp hq
        (hshift_q ε lam hεq hlam),
      gravitonPoleSum_eq B hB s g m p q ε hε hs hp hq hεq]
    have hfun : (fun a b => gravitonShift B q lam ε a b)
        = Forces.shift2 B q lam (fun a b => ε a b) := by
      funext a b
      exact gravitonShift_apply B q lam ε a b
    rw [hfun, Forces.soft2_shift B hB s g p q hne]
    ring
  constructor
  · intro h ε0 lam hlam
    rw [Forces.soft2_shift B hB s g p q hne]
    have h0 := hdiff 0 lam (fun _ _ => by simp) (fun _ => by simp) hlam
    rw [h 0 lam (fun _ _ => by simp) (fun _ => by simp) hlam, sub_self] at h0
    linarith
  · intro h ε lam hε hεq hlam
    have h1 := hdiff ε lam hε hεq hlam
    have h2 := h (fun _ _ => 0) lam hlam
    rw [Forces.soft2_shift B hB s g p q hne] at h2
    have h3 : B lam (∑ n, (s n * g n) • p n) = 0 := by linarith
    rw [h3, mul_zero, sub_eq_zero] at h1
    exact h1

end Graviton

/-- **All things fall alike, starting from the poles.** Two particles of masses `ma` and `mb`
collide head on and are deflected (the collision of `Forces.lean`). A massless spin-2 carrier
is given off up or down the z axis. Its amplitude is the sum, over the four lines, of vertex
over propagator (`gravitonPoleSum`), not a soft factor taken as given. This sum does not notice
a change of frame, for carriers sent up and down, exactly when the carrier couples to both
particles with one strength.

The proof applies the soft factor of gravity from the soft-factor box
(`Soft.graviton_soft_factor_outgoing`, through `gravitonPoleSum_eq`) to turn the sum into the
soft factor of `Forces.lean`, and then `Forces.equivalence_principle_iff`. The extra hypotheses
`hma` and `hmb` say that the particles are real particles: `E² = m² + k²`. -/
theorem equivalence_principle_from_poles (Ea Eb k θ ma mb ga gb : ℝ) (hEa : 0 < Ea)
    (hEb : 0 < Eb) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) (hma : Ea ^ 2 = ma ^ 2 + k ^ 2)
    (hmb : Eb ^ 2 = mb ^ 2 + k ^ 2) :
    (GravitonPolesInvariant Forces.minkowski scatterSigns (scatterCouplings ga gb)
        (scatterMasses ma mb) (scatterMomenta Ea Eb k θ) Forces.qUp ∧
      GravitonPolesInvariant Forces.minkowski scatterSigns (scatterCouplings ga gb)
        (scatterMasses ma mb) (scatterMomenta Ea Eb k θ) Forces.qDown) ↔ ga = gb := by
  have hp := scatter_on_mass_shell Ea Eb k θ ma mb hma hmb
  have hqU : Forces.minkowski Forces.qUp Forces.qUp = 0 := by
    rw [Forces.qUp, Forces.minkowski_vec]
    ring
  have hqD : Forces.minkowski Forces.qDown Forces.qDown = 0 := by
    rw [Forces.qDown, Forces.minkowski_vec]
    ring
  rw [gravitonPolesInvariant_iff Forces.minkowski Forces.minkowski_symm _ _ _ _ _
      scatterSigns_pm hp hqU (Forces.hq_up Ea Eb k θ hEa hEb),
    gravitonPolesInvariant_iff Forces.minkowski Forces.minkowski_symm _ _ _ _ _
      scatterSigns_pm hp hqD (Forces.hq_down Ea Eb k θ hEa hEb)]
  exact Forces.equivalence_principle_iff Ea Eb k θ ga gb hEa hEb hk hθ

/-! ### Charge to the symmetry group: commutators with a definite charge -/

/-- **A definite charge closes under commutators with every carrier.** One carrier `h` gives
the states `i` of a particle definite charges `λ i`, so its charge acts on the particle as the
diagonal matrix `T h`. Another carrier `a` has the charge `e a` under `h`. When the particle in
state `j` absorbs the carrier `a` it ends in state `i`, with amplitude `T a i j`. Suppose that
emitting a soft `h` from every such absorption is the same in every frame.

The charge box (`Forces.charge_conservation`) turns this into conservation of the charge of
`h` at each absorption: `λ j + e a = λ i` whenever `T a i j ≠ 0`. That gives the commutator
`T h T a - T a T h = (e a) T a`. It is the closing rule `[T h, T a] = Σ f h a c T c` of the
symmetry-group box, with the numbers `f h a c` equal to `e a` for `c = a` and zero otherwise.
Only commutators with a charge of this definite kind are obtained. Those between two carriers
that both change the charges would need two soft carriers at once, which is not formalized. -/
theorem definite_charge_commutator {V N K : Type*} [AddCommGroup V] [Module ℝ V] [Fintype K]
    [DecidableEq K] (B : LinearMap.BilinForm ℝ V) (p : Fin 3 → V) (q : V)
    (hq : ∀ n, B (p n) q ≠ 0) (T : N → Matrix K K ℂ) (h : N) (lam : K → ℝ)
    (hT : T h = Matrix.diagonal fun i => (lam i : ℂ)) (e : N → ℝ)
    (frames : ∀ (a : N) (i j : K) (ε : V) (c : ℝ),
      T a i j * (Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q (ε + c • q) : ℂ)
        = T a i j * (Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q ε : ℂ))
    (a : N) :
    T h * T a - T a * T h = (e a : ℂ) • T a := by
  ext i j
  rw [hT, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hij : T a i j = 0
  · rw [hij]
    ring
  · have hinv : ∀ (ε : V) (c : ℝ),
        Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q (ε + c • q)
          = Forces.soft1 B ![-1, -1, 1] ![lam j, e a, lam i] p q ε := by
      intro ε c
      exact_mod_cast mul_left_cancel₀ hij (frames a i j ε c)
    have hcons := (Forces.charge_conservation B _ _ p q hq).mp hinv
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcons
    have hdiff : (lam i : ℂ) - lam j = e a := by
      have hr : lam i - lam j = e a := by linarith
      exact_mod_cast hr
    linear_combination T a i j * hdiff

/-! ### Charge to Maxwell: only Maxwell's equation insists on a conserved charge -/

/-- **The current of a collision**, for one wave with wave vector `k`:
`J = Σ s n e n p n / (p n · k)`, with `s n = +1` for a particle that leaves and `-1` for one
that enters. The soft factor `Forces.soft1` at the carrier's momentum `q` is this current at
`q`, dotted with the polarization. -/
def collisionCurrent {ι : Type*} [Fintype ι] (s e : ι → ℝ) (p : ι → Fin 4 → ℝ)
    (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ n, s n * e n * p n μ / Forces.minkowski (p n) k

/-- The divergence `k·J` of the current of a collision is the charge that leaves minus the
charge that enters. -/
theorem collisionCurrent_divergence {ι : Type*} [Fintype ι] (s e : ι → ℝ)
    (p : ι → Fin 4 → ℝ) (k : Fin 4 → ℝ) (hk : ∀ n, Forces.minkowski (p n) k ≠ 0) :
    ∑ μ, Forces.sgn μ * k μ * collisionCurrent s e p k μ = ∑ n, s n * e n := by
  simp only [collisionCurrent, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsum : ∑ μ, Forces.sgn μ * k μ * p n μ = Forces.minkowski (p n) k := by
    rw [Forces.minkowski_apply, Fin.sum_univ_four, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2,
      Forces.sgn_3]
    ring
  have hk' := hk n
  calc ∑ μ, Forces.sgn μ * k μ * (s n * e n * p n μ / Forces.minkowski (p n) k)
      = s n * e n / Forces.minkowski (p n) k * ∑ μ, Forces.sgn μ * k μ * p n μ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
    _ = s n * e n := by
        rw [hsum]
        field_simp

/-- The field equation `candidate1 a b` (`a (k·k) A + b k (k·A) = J`, for one wave) insists on
a conserved charge: whenever it can be solved with the current of a collision as its source,
emitting a real soft carrier (`q·q = 0`) from that collision is the same in every frame. -/
def OnlyConservedSources (ι : Type*) [Fintype ι] (a b : ℝ) : Prop :=
  ∀ (s e : ι → ℝ) (p : ι → Fin 4 → ℝ) (k q : Fin 4 → ℝ),
    (∀ n, Forces.minkowski (p n) k ≠ 0) → Forces.minkowski q q = 0 →
    (∀ n, Forces.minkowski (p n) q ≠ 0) →
    (∃ A : Fin 4 → ℝ, ∀ μ, Forces.candidate1 a b k A μ = collisionCurrent s e p k μ) →
    ∀ (ε : Fin 4 → ℝ) (c : ℝ),
      Forces.soft1 Forces.minkowski s e p q (ε + c • q) = Forces.soft1 Forces.minkowski s e p q ε

/-- **Only Maxwell's equation insists on a conserved charge.** Take any equation with two
derivatives for a spin-1 field, `a (k·k) A + b k (k·A) = J` for one wave with wave vector `k`,
with the current `J` of a collision as its source. The equation can be solved only for
collisions from which emitting a soft carrier is the same in every frame (the demand of the
charge box) exactly when `b = -a`. That is Maxwell's equation.

The proof applies the charge box (`Forces.charge_conservation`) in both directions. With
`b = -a` the left side has no divergence (`Forces.maxwell_unique`), the divergence of the
current is the net charge (`collisionCurrent_divergence`), so the charge is conserved and the
emission is the same in every frame. With `b ≠ -a` the equation can be solved with the current
of a single charged particle at rest, whose charge is not balanced, and the charge box says that
emission from it depends on the frame. The collision may have any nonempty set of lines. -/
theorem only_maxwell_forces_charge_conservation (ι : Type*) [Fintype ι] [Nonempty ι]
    (a b : ℝ) : OnlyConservedSources ι a b ↔ b = -a := by
  constructor
  · intro H
    by_contra hb
    have hab : a + b ≠ 0 := fun h => hb (by linarith)
    obtain ⟨i0⟩ := ‹Nonempty ι›
    classical
    have hPP : Forces.minkowski ![1, 0, 0, 0] ![1, 0, 0, 0] = -1 := by
      rw [Forces.minkowski_vec]
      ring
    have hPq : Forces.minkowski ![1, 0, 0, 0] Forces.qUp = -1 := by
      rw [Forces.qUp, Forces.minkowski_vec]
      ring
    have hqq : Forces.minkowski Forces.qUp Forces.qUp = 0 := by
      rw [Forces.qUp, Forces.minkowski_vec]
      ring
    have hJ : ∀ μ, collisionCurrent (fun _ => (1 : ℝ)) (fun n => if n = i0 then (1 : ℝ) else 0)
        (fun _ => ![1, 0, 0, 0]) ![1, 0, 0, 0] μ = -((![1, 0, 0, 0] : Fin 4 → ℝ) μ) := by
      intro μ
      simp [collisionCurrent, hPP, div_neg, Finset.sum_neg_distrib]
    have hk2 : Forces.ksq ![1, 0, 0, 0] = -1 := by
      simp only [Forces.ksq, Fin.sum_univ_four, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2,
        Forces.sgn_3, Forces.vec4_0, Forces.vec4_1, Forces.vec4_2, Forces.vec4_3]
      ring
    have hkA : Forces.kdot ![1, 0, 0, 0] ![1 / (a + b), 0, 0, 0] = -(1 / (a + b)) := by
      simp only [Forces.kdot, Fin.sum_univ_four, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2,
        Forces.sgn_3, Forces.vec4_0, Forces.vec4_1, Forces.vec4_2, Forces.vec4_3]
      ring
    have hsol : ∀ μ, Forces.candidate1 a b ![1, 0, 0, 0] ![1 / (a + b), 0, 0, 0] μ
        = -((![1, 0, 0, 0] : Fin 4 → ℝ) μ) := by
      refine Forces.forall_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [Forces.candidate1, hk2, hkA, Forces.vec4_0, Forces.vec4_1, Forces.vec4_2,
          Forces.vec4_3]
        field_simp
        ring
    have hinv := H (fun _ => 1) (fun n => if n = i0 then 1 else 0) (fun _ => ![1, 0, 0, 0])
      ![1, 0, 0, 0] Forces.qUp (fun _ => by rw [hPP]; norm_num) hqq
      (fun _ => by rw [hPq]; norm_num)
      ⟨![1 / (a + b), 0, 0, 0], fun μ => (hsol μ).trans (hJ μ).symm⟩
    have hzero := (Forces.charge_conservation Forces.minkowski (fun _ => (1 : ℝ))
      (fun n => if n = i0 then (1 : ℝ) else 0) (fun _ => ![1, 0, 0, 0]) Forces.qUp
      (fun _ => by rw [hPq]; norm_num)).mp hinv
    simp at hzero
  · rintro rfl s e p k q hk _ hq ⟨A, hA⟩
    apply (Forces.charge_conservation Forces.minkowski s e p q hq).mpr
    rw [← collisionCurrent_divergence s e p k hk]
    simp only [← hA]
    exact (Forces.maxwell_unique a (-a)).mpr rfl k A

end

end Group4

/-!
## Group 5: arrows into weak Einstein, push and pull, curved Maxwell

Four arrows of the proof map, each closed by a theorem that applies a result of the box the
arrow starts from.

* `equivalence > weak-einstein`: `weak_einstein_carries_collision_iff_same_in_every_frame`.
  Einstein's weak-field equation can carry the field of a collision exactly when the soft
  spin-2 factor of that collision is the same in every frame. The equivalence principle
  (`Forces.equivalence_principle_iff`) turns that demand into one coupling for both kinds of
  particle, which makes the source conserved.
* `maxwell > push-pull`: `coulomb_weight_from_maxwell_equation`, through
  `spin_one_exchange_from_maxwell_equation`. The field that Maxwell's equation gives a charge
  at rest acts on a second charge at rest with the spin-1 weight `-(e₁ e₂)` of
  `Forces.static_spin_one`.
* `weak-einstein > push-pull`: `newton_weight_from_weak_field_equation`. The field that the
  weak-field equation gives a mass at rest acts on a second mass at rest with the spin-2
  weight `m₁ m₂ / 2` of `Forces.static_spin_two`.
* `equivalence > maxwell-curved`: `light_falls_so_curved_maxwell_is_unique`. Light couples to
  the spin-2 carrier as matter does, so light can find itself in every geometry, and blindness
  to a change of gauge in all of them fixes Maxwell's equation (`Maxwell.curved_maxwell_unique`).
  A second link, `one_geometry_conserves_charge_of_matter`: light and matter see one metric, so
  Maxwell's equation conserves the current of matter in the geometry of matter. Both rest on
  one named assumption, `SeenWithSpinTwoCoupling`: a kind of particle that couples to the
  spin-2 field `H` with strength `g` moves in the metric `background + g H`.
-/

section Group5

/-! ### The equivalence principle makes the source of Einstein's weak-field equation conserved -/

section SpinTwoSource

open Forces

/-- The source of the spin-2 field that a set of particles makes, at the wave vector `q`.
Particle `n` has momentum `p n`, sign `s n` (plus one if it leaves, minus one if it enters) and
coupling `g n` to the spin-2 carrier. Entry `μ ν` is the soft factor `soft2` of the box on the
equivalence principle, taken for the polarization that reads off entry `μ ν`. Written out, it is
the sum of `s g p^μ p^ν / (p·q)` over the particles. -/
noncomputable def softSpinTwoSource {ι : Type*} [Fintype ι] (s g : ι → ℝ) (p : ι → Fin 4 → ℝ)
    (q : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  soft2 minkowski s g p q (fun a b => a μ * b ν)

/-- The source is symmetric in its two indices. -/
theorem softSpinTwoSource_symm {ι : Type*} [Fintype ι] (s g : ι → ℝ) (p : ι → Fin 4 → ℝ)
    (q : Fin 4 → ℝ) (μ ν : Fin 4) :
    softSpinTwoSource s g p q μ ν = softSpinTwoSource s g p q ν μ := by
  simp only [softSpinTwoSource, soft2]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- **The divergence of the source is the coupling-weighted flow of momentum.** Contracting
the source with its wave vector cancels every denominator `p·q`. What is left is the sum of
`s g p` over the particles: what leaves minus what enters, each weighted by its coupling. -/
theorem divergence_softSpinTwoSource {ι : Type*} [Fintype ι] (s g : ι → ℝ)
    (p : ι → Fin 4 → ℝ) (q : Fin 4 → ℝ) (hq : ∀ n, minkowski (p n) q ≠ 0) (ν : Fin 4) :
    divergence q (softSpinTwoSource s g p q) ν = ∑ n, s n * g n * p n ν := by
  have hB : ∀ n, ∑ μ, sgn μ * q μ * p n μ = minkowski (p n) q := by
    intro n
    rw [minkowski_apply, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3]
    ring
  simp only [divergence, softSpinTwoSource, soft2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  calc ∑ μ, sgn μ * q μ * (s n * g n * (p n μ * p n ν / minkowski (p n) q))
      = s n * g n * p n ν / minkowski (p n) q * ∑ μ, sgn μ * q μ * p n μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        ring
    _ = s n * g n * p n ν := by rw [hB n, div_mul_cancel₀ _ (hq n)]

/-- The double contraction of a two-index object with `k` is `k` contracted with its single
contraction. -/
theorem contract2_eq_sum_contract (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) :
    contract2 k T = ∑ j, sgn j * k j * contract k T j := by
  simp only [contract2, contract, Fin.sum_univ_four]
  ring

/-- Einstein's operator applied to the trace-reversed source `α (T - η tr T / 2)`. The answer
is `α (k·k) T` plus terms that carry the divergence of `T`. -/
theorem candidate_einstein_trace_reversed (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) (α : ℝ)
    (μ ν : Fin 4) :
    candidate 1 (-1) 1 (-1) 1 k (fun μ ν => α * (T μ ν - 1 / 2 * (eta μ ν * tr T))) μ ν
      = α * ksq k * T μ ν - α * (k μ * contract k T ν + k ν * contract k T μ)
        + α * eta μ ν * contract2 k T := by
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [candidate, ksq, contract, contract2, tr, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2,
      sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01, eta_02, eta_03, eta_10, eta_12, eta_13,
      eta_20, eta_21, eta_23, eta_30, eta_31, eta_32]
    ring

/-- The coupling-weighted flow of momentum in the head-on collision of `Forces`, written as one
vector: minus the couplings times the momenta that enter, plus those that leave. -/
theorem head_on_coupled_flow (Ea Eb k θ ga gb : ℝ) (ν : Fin 4) :
    ∑ n, (![-1, -1, 1, 1] : Fin 4 → ℝ) n * (![ga, gb, ga, gb] : Fin 4 → ℝ) n *
        (![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] : Fin 4 → Fin 4 → ℝ) n ν
      = ((-ga) • pA Ea k + (-gb) • pB Eb k + ga • pA' Ea k θ + gb • pB' Eb k θ) ν := by
  rw [Fin.sum_univ_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Einstein's weak-field equation can carry the field of a collision exactly when gravity
pulls on everything equally.** Two kinds of particle collide head on and are deflected, as in
`equivalence_principle_iff`. Their spin-2 source at a wave vector `q` is `softSpinTwoSource`:
the soft factor read as a stress tensor, which is the classical field source that the collision
radiates (each line carries `g p^μ p^ν / (p·q)`).
Take any `q` off the light cone (`q·q ≠ 0`) that is not at right angles to any of the four
momenta (`head_on_wave_vector_exists` gives one). Then Einstein's weak-field equation
`G[h] = T` has a symmetric solution `h` exactly when the soft spin-2 factor of the collision is
the same in every frame, for carriers sent up and down the z axis.

How the proof goes. The equivalence principle (`equivalence_principle_iff`) turns the demand of
every frame into one coupling for both kinds. With one coupling, conservation of momentum in the
collision makes the divergence of the source zero, and the trace-reversed source
`(2 / q·q) (T - η tr T / 2)` then solves the equation (`einstein_eq_candidate`). The other way:
Einstein's tensor has zero divergence for every field (`einstein_passes`), so a solution forces
the source to be conserved. That forces one coupling, and so the demand of every frame. -/
theorem weak_einstein_carries_collision_iff_same_in_every_frame (Ea Eb k θ ga gb : ℝ)
    (hEa : 0 < Ea) (hEb : 0 < Eb) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) (q : Fin 4 → ℝ)
    (hq : ∀ n, minkowski
      ((![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] : Fin 4 → Fin 4 → ℝ) n) q ≠ 0)
    (hq2 : ksq q ≠ 0) :
    (Invariant2 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
        ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qUp ∧
      Invariant2 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
        ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qDown) ↔
      ∃ h : Fin 4 → Fin 4 → ℝ, (∀ μ ν, h μ ν = h ν μ) ∧
        ∀ μ ν, einstein q h μ ν = softSpinTwoSource ![-1, -1, 1, 1] ![ga, gb, ga, gb]
          ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] q μ ν := by
  rw [equivalence_principle_iff Ea Eb k θ ga gb hEa hEb hk hθ]
  set T := softSpinTwoSource (![-1, -1, 1, 1] : Fin 4 → ℝ) ![ga, gb, ga, gb]
    ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] q with hT
  have hdivT : ∀ ν, divergence q T ν
      = ((-ga) • pA Ea k + (-gb) • pB Eb k + ga • pA' Ea k θ + gb • pB' Eb k θ) ν := by
    intro ν
    rw [hT, divergence_softSpinTwoSource _ _ _ q hq ν, head_on_coupled_flow]
  constructor
  · intro hg
    have hflow : (-ga) • pA Ea k + (-gb) • pB Eb k + ga • pA' Ea k θ + gb • pB' Eb k θ = 0 := by
      rw [hg]
      calc (-gb) • pA Ea k + (-gb) • pB Eb k + gb • pA' Ea k θ + gb • pB' Eb k θ
          = gb • ((pA' Ea k θ + pB' Eb k θ) - (pA Ea k + pB Eb k)) := by module
        _ = 0 := by rw [← scattering_conserves Ea Eb k θ, sub_self, smul_zero]
    have hc : ∀ ν, contract q T ν = 0 := by
      intro ν
      have h1 := hdivT ν
      rw [hflow, Pi.zero_apply] at h1
      exact h1
    have hTsym : ∀ μ ν, T μ ν = T ν μ := fun μ ν => by
      rw [hT]
      exact softSpinTwoSource_symm _ _ _ q μ ν
    have hsym : ∀ μ ν, (fun μ ν => 2 / ksq q * (T μ ν - 1 / 2 * (eta μ ν * tr T))) μ ν
        = (fun μ ν => 2 / ksq q * (T μ ν - 1 / 2 * (eta μ ν * tr T))) ν μ := by
      intro μ ν
      show 2 / ksq q * (T μ ν - 1 / 2 * (eta μ ν * tr T))
        = 2 / ksq q * (T ν μ - 1 / 2 * (eta ν μ * tr T))
      rw [hTsym μ ν, Curvature.eta_comm μ ν]
    refine ⟨_, hsym, fun μ ν => ?_⟩
    rw [einstein_eq_candidate q _ hsym μ ν, candidate_einstein_trace_reversed,
      contract2_eq_sum_contract]
    simp only [hc, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
    field_simp
  · rintro ⟨h, hsym, hEq⟩
    have hcons : ∀ ν, divergence q T ν = 0 := by
      intro ν
      have e1 : divergence q T ν
          = 1 / 2 * divergence q (candidate 1 (-1) 1 (-1) 1 q h) ν := by
        simp only [divergence, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← hEq μ ν, einstein_eq_candidate q h hsym μ ν]
        ring
      rw [e1, einstein_passes.1 q h hsym ν, mul_zero]
    have hflow : (-ga) • pA Ea k + (-gb) • pB Eb k + ga • pA' Ea k θ + gb • pB' Eb k θ = 0 := by
      funext ν
      rw [← hdivT ν, hcons ν, Pi.zero_apply]
    exact equal_coupling_of_scattering ga gb _ _ _ _ (scattering_conserves Ea Eb k θ)
      (scattering_deflects Ea k θ hk hθ) hflow

/-- The demands on the wave vector in `weak_einstein_carries_collision_iff_same_in_every_frame`
can be met. `q = (1, 0, 0, 2)` is off the light cone and is not at right angles to any of the
four momenta, whatever the energies, the momentum and the angle. -/
theorem head_on_wave_vector_exists (Ea Eb k θ : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb) :
    ∃ q : Fin 4 → ℝ, (∀ n, minkowski
      ((![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] : Fin 4 → Fin 4 → ℝ) n) q ≠ 0) ∧
      ksq q ≠ 0 := by
  refine ⟨![1, 0, 0, 2], forall_fin4 ?_ ?_ ?_ ?_, ?_⟩
  · show minkowski (pA Ea k) ![1, 0, 0, 2] ≠ 0
    rw [show minkowski (pA Ea k) ![1, 0, 0, 2] = -Ea by simp only [pA, minkowski_vec]; ring]
    exact neg_ne_zero.mpr hEa.ne'
  · show minkowski (pB Eb k) ![1, 0, 0, 2] ≠ 0
    rw [show minkowski (pB Eb k) ![1, 0, 0, 2] = -Eb by simp only [pB, minkowski_vec]; ring]
    exact neg_ne_zero.mpr hEb.ne'
  · show minkowski (pA' Ea k θ) ![1, 0, 0, 2] ≠ 0
    rw [show minkowski (pA' Ea k θ) ![1, 0, 0, 2] = -Ea by
      simp only [pA', minkowski_vec]; ring]
    exact neg_ne_zero.mpr hEa.ne'
  · show minkowski (pB' Eb k θ) ![1, 0, 0, 2] ≠ 0
    rw [show minkowski (pB' Eb k θ) ![1, 0, 0, 2] = -Eb by
      simp only [pB', minkowski_vec]; ring]
    exact neg_ne_zero.mpr hEb.ne'
  · rw [show ksq ![1, 0, 0, 2] = 3 by
      simp only [ksq, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1, vec4_2,
        vec4_3]
      norm_num]
    norm_num

end SpinTwoSource

/-! ### The weights of the push and the pull come out of the two flat field equations -/

section Exchange

open Forces

/-- **Maxwell's equation gives the spin-1 exchange.** Let `A` solve Maxwell's equation of the
Maxwell box with source `J₁`, for one wave vector `k`: the divergence of the field strength
`k_ν A_μ - k_μ A_ν` is `J₁`. `maxwell_field_strength` writes this as
`(k·k) A - k (k·A) = J₁`. Let `J₂` be a conserved current (`k·J₂ = 0`) that feels the field
through `J₂·A`. Then `k·k` times `J₂·A` is `η(J₁, J₂)`, the product of the two currents. The
term `k (k·A)` of Maxwell's equation drops out because `J₂` is conserved, so the answer does
not depend on the gauge of `A`. -/
theorem spin_one_exchange_from_maxwell_equation (k A J₁ J₂ : Fin 4 → ℝ)
    (field : ∀ μ, ∑ ν, sgn ν * k ν * (k ν * A μ - k μ * A ν) = J₁ μ)
    (conserved : kdot k J₂ = 0) :
    ksq k * ∑ μ, sgn μ * J₂ μ * A μ = ∑ μ, ∑ ν, eta μ ν * J₁ μ * J₂ ν := by
  have hf : ∀ μ, ksq k * A μ - k μ * kdot k A = J₁ μ := fun μ => by
    rw [← field μ, maxwell_field_strength]
    simp only [candidate1]
    ring
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  simp only [kdot, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3] at conserved
  simp only [Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33,
    eta_01, eta_02, eta_03, eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31,
    eta_32]
  linear_combination (-1 : ℝ) * J₂ 0 * h0 + J₂ 1 * h1 + J₂ 2 * h2 + J₂ 3 * h3
    + kdot k A * conserved

/-- **The spin-1 weight comes out of Maxwell's equation.** A charge `e₁` at rest is the
current `staticCurrent e₁`. Its field does not change in time, so its wave vector `k` has no
time part. Let `A` be its potential, so that Maxwell's equation of the Maxwell box holds: the
divergence of the field strength `k_ν A_μ - k_μ A_ν` is the current. A second charge `e₂` at
rest feels the potential through `J₂·A`. By `spin_one_exchange_from_maxwell_equation`, `k·k`
times what it feels is the product of the two currents, and `static_spin_one` says that this is
the spin-1 weight `-(e₁ e₂)`. Since `k·k > 0` for a wave vector with no time part, like charges
feel the field of each other with a negative sign. The overall scale 1 comes from writing the
equation as `div F = J`, the normalization of the Maxwell box. -/
theorem coulomb_weight_from_maxwell_equation (e₁ e₂ : ℝ) (k A : Fin 4 → ℝ) (hk0 : k 0 = 0)
    (field : ∀ μ, ∑ ν, sgn ν * k ν * (k ν * A μ - k μ * A ν) = staticCurrent e₁ μ) :
    ksq k * ∑ μ, sgn μ * staticCurrent e₂ μ * A μ = -(e₁ * e₂) := by
  have hcons : kdot k (staticCurrent e₂) = 0 := by
    simp only [kdot, Fin.sum_univ_four, staticCurrent, vec4_0, vec4_1, vec4_2, vec4_3, hk0]
    ring
  rw [spin_one_exchange_from_maxwell_equation k A _ _ field hcons, static_spin_one]

/-- **The spin-2 weight comes out of the weak-field equation.** Take any spin-2 equation of
the weak-field box that can be attached to a conserved source and ignores changes of
coordinates. By `spin_two_equation_unique` it is `a` times Einstein's. A mass `m₁` at rest is
the source `staticStress m₁`, and its field `h` has a wave vector `k` with no time part. A
second mass `m₂` at rest feels the field through `T₂^{μν} h_{μν}`. Then `a (k·k)` times what it
feels is the spin-2 exchange weight of `static_spin_two` (the two sources joined through
`(η η + η η - η η) / 2`), which is `m₁ m₂ / 2`. The factor one half comes from the trace terms
that only Einstein's choice of coefficients has. The sign of `a` is not fixed by the box: it is
a choice of normalization (physically, positive field energy). With `a = 1`, the same
normalization as Maxwell's equation, like masses feel each other with a positive sign,
opposite to like charges in `coulomb_weight_from_maxwell_equation`. -/
theorem newton_weight_from_weak_field_equation (a b c d e : ℝ)
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0)
    (hgauge : ∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0)
    (m₁ m₂ : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (hk0 : k 0 = 0)
    (field : ∀ μ ν, candidate a b c d e k h μ ν = staticStress m₁ μ ν) :
    a * ksq k * ∑ μ, ∑ ν, sgn μ * sgn ν * staticStress m₂ μ ν * h μ ν
      = ∑ μ, ∑ ν, ∑ ρ, ∑ σ,
          1 / 2 * (eta μ ρ * eta ν σ + eta μ σ * eta ν ρ - eta μ ν * eta ρ σ)
            * staticStress m₁ μ ν * staticStress m₂ ρ σ := by
  rw [static_spin_two]
  obtain ⟨hb, hc, hd, he⟩ := (spin_two_equation_unique a b c d e).mp ⟨hcons, hgauge⟩
  subst hb hc hd he
  have f0 := field 0 0
  have f1 := field 1 1
  have f2 := field 2 2
  have f3 := field 3 3
  simp only [candidate, ksq, contract, contract2, tr, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2,
    sgn_3, eta_00, eta_11, eta_22, eta_33, hk0, staticStress, vec4_0, vec4_1, vec4_2,
    vec4_3] at f0 f1 f2 f3
  simp only [ksq, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, hk0, staticStress, vec4_0,
    vec4_1, vec4_2, vec4_3]
  linear_combination (m₂ / 2) * (f0 + f1 + f2 + f3)

end Exchange

/-! ### Light falls as matter does, so its equation must hold in every geometry -/

section CurvedLight

open Matrix Curvature Maxwell

/-- **The geometries a kind of particle can be in.** In the picture of Step 9 gravity is a
spin-2 field `H` on a background. A kind of particle that couples to that field with strength
`gc` moves in the metric `1 + gc H`. This is the named physical assumption of the link below.
The field `H` is not assumed small, so a kind with `gc ≠ 0` can be in every geometry
(`seen_with_spin_two_coupling_of_ne_zero`), while a kind with `gc = 0` only ever sees the
background. Here `1` is just the coordinate background; which background is used does not
matter, since for `gc ≠ 0` every metric qualifies. -/
def SeenWithSpinTwoCoupling {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ} (gc : ℝ)
    (g : Matrix (Fin n) (Fin n) A) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) A, g = 1 + gc • H

/-- A kind of particle that couples to the spin-2 field at all can be in every geometry: any
metric `g` is `1 + gc H` for the field `H = (g - 1) / gc`. -/
theorem seen_with_spin_two_coupling_of_ne_zero {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
    {gc : ℝ} (hgc : gc ≠ 0) (g : Matrix (Fin n) (Fin n) A) : SeenWithSpinTwoCoupling gc g := by
  refine ⟨gc⁻¹ • (g - 1), ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hgc, one_smul]
  abel

/-- **Light falls as matter does, so Maxwell's equation is fixed in every geometry.** A photon
of energy `k` (so its momentum `k` equals its energy) collides head on with a particle of
matter of energy `Eb` and is deflected. Light couples to the spin-2 carrier with strength `gγ`
and matter with strength `gm`. If the soft spin-2 factor of this collision is the same in every
frame, the equivalence principle (`equivalence_principle_iff`) gives `gγ = gm`. Matter does
couple (`gm ≠ 0`: it is the source of gravity), so light couples too. Under the assumption
`SeenWithSpinTwoCoupling`, light can then be in every geometry. Now take the family of
equations of the box on curved spacetime, with four numbers `a, b, c, s`. If the equation for
light is blind to a change of gauge in every geometry that light can be in, then
`curved_maxwell_unique` applies and gives `b = -a`, `c = -a` and `s = 0`: Maxwell's equation
in curved spacetime, up to scale. Without the equivalence principle light might not couple at
all, and blindness in the flat background alone would not fix the two curvature terms. -/
theorem light_falls_so_curved_maxwell_is_unique (k Eb θ gγ gm : ℝ) (hk : 0 < k)
    (hEb : 0 < Eb) (hθ : Real.sin θ ≠ 0)
    (frames : Forces.Invariant2 Forces.minkowski ![-1, -1, 1, 1] ![gγ, gm, gγ, gm]
        ![Forces.pA k k, Forces.pB Eb k, Forces.pA' k k θ, Forces.pB' Eb k θ] Forces.qUp ∧
      Forces.Invariant2 Forces.minkowski ![-1, -1, 1, 1] ![gγ, gm, gγ, gm]
        ![Forces.pA k k, Forces.pB Eb k, Forces.pA' k k θ, Forces.pB' Eb k θ] Forces.qDown)
    (gravitates : gm ≠ 0) (a b c s : ℝ)
    (blind : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (n : ℕ) (δ : Fin n → Derivation ℝ A A)
        (Γ : Fin n → Matrix (Fin n) (Fin n) A) (g ginv : Matrix (Fin n) (Fin n) A),
        Commuting δ → TorsionFree Γ → gᵀ = g → g * ginv = 1 → Compatible δ Γ g →
        SeenWithSpinTwoCoupling gγ g →
        ∀ (P : Fin n → A) (χ : A) (d : Fin n),
          curvedCandidate δ Γ ginv a b c s (P + grad δ χ) d
            = curvedCandidate δ Γ ginv a b c s P d) :
    b = -a ∧ c = -a ∧ s = 0 := by
  have hγ : gγ = gm :=
    (Forces.equivalence_principle_iff k Eb k θ gγ gm hk hEb hk.ne' hθ).mp frames
  have hne : gγ ≠ 0 := by
    rw [hγ]
    exact gravitates
  refine (curved_maxwell_unique a b c s).mp ?_
  intro A _ _ n δ Γ g ginv hδ htf hg hinv hc
  exact blind A n δ Γ g ginv hδ htf hg hinv hc (seen_with_spin_two_coupling_of_ne_zero hne g)

/-- The flat metric of special relativity is symmetric. -/
theorem flat_transpose_eq_flat {A : Type*} [CommRing A] [Algebra ℝ A] :
    (flat : Matrix (Fin 4) (Fin 4) A)ᵀ = flat := by
  ext a b
  rw [transpose_apply, flat_apply, flat_apply, eta_comm]

/-- **Light and matter see one geometry, so Maxwell's equation conserves the charge of
matter.** The statement writes the two metrics directly, in the picture of
`SeenWithSpinTwoCoupling` with the flat metric of special relativity as the background: in the
spin-2 field `H`, light moves in the metric `flat + gγ H` and matter in `flat + gm H`.
A photon of energy `k` collides head on with a particle of matter
and is deflected. If the soft spin-2 factor of this collision is the same in every frame, the
equivalence principle (`equivalence_principle_iff`) gives `gγ = gm`: light and matter see one
metric. Now let the field `F` of light obey Maxwell's equation in the geometry of light, with
the electric current `J` of matter as its source. Then `J` is conserved in the geometry of
matter (`source_must_be_conserved`). If the two couplings differed, Maxwell's equation would
instead demand conservation in a geometry that matter does not see. -/
theorem one_geometry_conserves_charge_of_matter (k Eb θ gγ gm : ℝ) (hk : 0 < k)
    (hEb : 0 < Eb) (hθ : Real.sin θ ≠ 0)
    (frames : Forces.Invariant2 Forces.minkowski ![-1, -1, 1, 1] ![gγ, gm, gγ, gm]
        ![Forces.pA k k, Forces.pB Eb k, Forces.pA' k k θ, Forces.pB' Eb k θ] Forces.qUp ∧
      Forces.Invariant2 Forces.minkowski ![-1, -1, 1, 1] ![gγ, gm, gγ, gm]
        ![Forces.pA k k, Forces.pB Eb k, Forces.pA' k k θ, Forces.pB' Eb k θ] Forces.qDown)
    {A : Type*} [CommRing A] [Algebra ℝ A] (δ : Fin 4 → Derivation ℝ A A) (hδ : Commuting δ)
    (H : Matrix (Fin 4) (Fin 4) A) (hH : Hᵀ = H) (ginvγ ginvm : Matrix (Fin 4) (Fin 4) A)
    (hinvγ : (flat + gγ • H) * ginvγ = 1) (hinvm : (flat + gm • H) * ginvm = 1)
    (F : Matrix (Fin 4) (Fin 4) A) (hF : Fᵀ = -F) (J : Fin 4 → A)
    (maxwell : ∀ d, current δ (leviCivita δ (flat + gγ • H) ginvγ) ginvγ F d = J d) :
    covDiv δ (leviCivita δ (flat + gm • H) ginvm) ginvm J = 0 := by
  have hγ : gγ = gm :=
    (Forces.equivalence_principle_iff k Eb k θ gγ gm hk hEb hk.ne' hθ).mp frames
  subst hγ
  have hsymm : (flat + gγ • H)ᵀ = flat + gγ • H := by
    rw [transpose_add, transpose_smul, flat_transpose_eq_flat, hH]
  have hsame : ginvm = ginvγ := by
    have hl : ginvm * (flat + gγ • H) = 1 := mul_eq_one_comm.mp hinvm
    calc ginvm = ginvm * ((flat + gγ • H) * ginvγ) := by rw [hinvγ, mul_one]
      _ = ginvm * (flat + gγ • H) * ginvγ := by rw [mul_assoc]
      _ = ginvγ := by rw [hl, one_mul]
  rw [hsame]
  exact source_must_be_conserved δ (leviCivita δ (flat + gγ • H) ginvγ) (flat + gγ • H) ginvγ
    hδ (leviCivita_torsion_free δ _ ginvγ hsymm) hsymm hinvγ
    (leviCivita_compatible δ _ ginvγ hsymm hinvγ) F hF J maxwell

end CurvedLight

end Group5

/-!
## Group 6: arrows into gauge principle, QED, warm horizons, area entanglement, AdS Killing

Each main theorem applies a theorem of one box of the map to prove a claim of a box that
depends on it.

* `gauge_principle_selects_maxwell`: from Maxwell's equations to the gauge principle.
  `gauge_principle_selects_maxwell_smooth` shows that its two conditions can hold.
* `maxwell_source_iff_conserved`: from Maxwell's equations to quantum electrodynamics.
* `horizon_in_every_frame`: from the top speed to the horizon of an accelerated observer.
* `interval_entropy_from_cosmological_constant`: from the exact anti-de Sitter solution to
  the entropy of an interval.
* `vacuum_displacements` and `only_vacuum_keeps_displacements`: from the boundary description
  of gravity to the displacements that preserve the vacuum.
-/

section Group6

open Matrix

/-! ### Maxwell's equation is the one that the gauge principle allows -/

section GaugeMaxwell

variable {A : Type*} [CommRing A] [Algebra ℝ A] (δ : Fin 4 → Derivation ℝ A A)

/-- The family `Forces.candidate1` of field equations with two derivatives, written for a
potential `P` that is any field and not only one plane wave: `a □P_μ + b ∂_μ (∂·P)`. -/
def potentialOperator (a b : ℝ) (P : Fin 4 → A) (μ : Fin 4) : A :=
  a • ∑ ν, Forces.sgn ν • δ ν (δ ν (P μ)) + b • δ μ (∑ ν, Forces.sgn ν • δ ν (P ν))

/-- On a plane wave `w` with `∂_μ w = k_μ w` the operator is `Forces.candidate1` times the
wave. -/
theorem potentialOperator_plane_wave (a b : ℝ) (k : Fin 4 → ℝ) (w : A)
    (hw : ∀ μ, δ μ w = k μ • w) (E : Fin 4 → ℝ) (μ : Fin 4) :
    potentialOperator δ a b (fun ν => E ν • w) μ = Forces.candidate1 a b k E μ • w := by
  have d : ∀ (r : ℝ) (ν : Fin 4), δ ν (r • w) = (r * k ν) • w := fun r ν => by
    rw [Derivation.map_smul, hw, smul_smul]
  simp only [potentialOperator, d, smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  simp only [Forces.candidate1, Forces.ksq, Forces.kdot, Fin.sum_univ_four]
  ring

/-- For `b = -a` the operator is `a` times the divergence of the field strength of
`Maxwell`. This is the form of `Forces.maxwell_field_strength` for fields. -/
theorem potentialOperator_maxwell (hδ : Curvature.Commuting δ) (a : ℝ) (P : Fin 4 → A)
    (μ : Fin 4) :
    potentialOperator δ a (-a) P μ
      = a • ∑ ν, Forces.sgn ν • δ ν (Maxwell.fieldStrength δ P ν μ) := by
  have hc : ∀ ν, δ ν (δ μ (P ν)) = δ μ (δ ν (P ν)) := fun ν => hδ ν μ (P ν)
  simp only [potentialOperator, Maxwell.fieldStrength_apply, map_sub, hc, smul_sub,
    Finset.sum_sub_distrib, map_sum, Derivation.map_smul, neg_smul]
  abel

/-- **The gauge principle selects Maxwell's equation.** Let the phase of a charged wave vary
from place to place, and let the potential change as the gauge principle demands, so that
the covariant derivative keeps its form. Among the field equations with two derivatives,
`a □A_μ + b ∂_μ (∂·A)`, exactly Maxwell's, `b = -a`, stay unchanged under every such change.

If `b = -a`: by `QEDGauge.gauge_principle` the potential shifts by the gradient of the phase.
Maxwell's operator is the divergence of the field strength, which `QEDGauge.field_unchanged`
leaves fixed. Conversely, apply the equation to a plane wave `w` and the phase `exp(c ξ w)`.
The gauge principle shifts the potential by `ξ k w`, so the equation is blind to the shift
`A → A + ξ k` of every plane wave. `Forces.maxwell_gauge`, from the box on Maxwell's
equations, then gives `b = -a`.

Two conditions say that there are enough fields. `phases`: every field `χ` is the exponent
of some local phase `u = exp(c χ)`. This is the starting point of the gauge principle, that
the phase may vary freely. `waves`: for every wave vector `k` there is a plane wave
`w = exp(k·x)`. Both hold for smooth complex functions on spacetime with `c = i e`, and
`gauge_principle_selects_maxwell_smooth` checks them for smooth real functions. -/
theorem gauge_principle_selects_maxwell (hδ : Curvature.Commuting δ) {c : A} (hc : IsUnit c)
    (phases : ∀ χ : A, ∃ u : A, IsUnit u ∧ QEDGauge.PhaseLaw δ c χ u)
    (waves : ∀ k : Fin 4 → ℝ, ∃ w : A, (∀ μ, δ μ w = k μ • w) ∧ ∀ r : ℝ, r • w = 0 → r = 0)
    (a b : ℝ) :
    (∀ χ u : A, IsUnit u → QEDGauge.PhaseLaw δ c χ u → ∀ P Q : Fin 4 → A,
        (∀ μ ψ, QEDGauge.cov δ c Q μ (u * ψ) = u * QEDGauge.cov δ c P μ ψ) →
          potentialOperator δ a b Q = potentialOperator δ a b P) ↔ b = -a := by
  constructor
  · intro H
    refine (Forces.maxwell_gauge a b).mp fun k ξ μ => ?_
    obtain ⟨w, hw, hfaith⟩ := waves k
    obtain ⟨u, hu, hlaw⟩ := phases (ξ • w)
    have hshift :=
      (QEDGauge.gauge_principle δ hc hu hlaw 0 (0 + Maxwell.grad δ (ξ • w))).mpr rfl
    have hE := congrFun (H (ξ • w) u hu hlaw 0 _ hshift) μ
    have hgrad : (0 + Maxwell.grad δ (ξ • w) : Fin 4 → A) = fun ν => (ξ * k ν) • w := by
      funext ν
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Maxwell.grad, Derivation.map_smul,
        hw, smul_smul]
    have h0 : potentialOperator δ a b 0 μ = 0 := by
      simp [potentialOperator]
    have hpw := potentialOperator_plane_wave δ a b k w hw (fun ν => ξ * k ν) μ
    rw [hgrad, h0, hpw] at hE
    exact hfaith _ hE
  · rintro rfl χ u hu hlaw P Q hQ
    rw [(QEDGauge.gauge_principle δ hc hu hlaw P Q).mp hQ]
    funext μ
    rw [potentialOperator_maxwell δ hδ, potentialOperator_maxwell δ hδ,
      QEDGauge.field_unchanged δ hδ]

end GaugeMaxwell

/-! #### The two conditions hold for smooth functions -/

section Model

open Curvature
open scoped ContDiff

/-- The exponential of a smooth function on spacetime. -/
noncomputable def expOfSmooth (χ : SmoothFn 4) : SmoothFn 4 :=
  ⟨fun x => Real.exp ((χ : (Fin 4 → ℝ) → ℝ) x), by
    change ContDiff ℝ ∞ (fun x => Real.exp ((χ : (Fin 4 → ℝ) → ℝ) x))
    exact Real.contDiff_exp.comp (smooth_contDiff χ)⟩

/-- The chain rule for the exponential of a smooth function. -/
theorem expOfSmooth_deriv (χ : SmoothFn 4) (μ : Fin 4) :
    smoothD 4 μ (expOfSmooth χ) = smoothD 4 μ χ * expOfSmooth χ := by
  apply Subtype.ext
  funext x
  rw [smoothD_apply]
  change fderiv ℝ (fun y => Real.exp ((χ : (Fin 4 → ℝ) → ℝ) y)) x (Pi.single μ 1) = _
  rw [((smooth_differentiable χ x).hasFDerivAt.exp).fderiv]
  simp [expOfSmooth, smoothD_apply, mul_comm]

/-- The exponential of a smooth function has an inverse, the exponential of its negative. -/
theorem expOfSmooth_isUnit (χ : SmoothFn 4) : IsUnit (expOfSmooth χ) := by
  refine IsUnit.of_mul_eq_one (expOfSmooth (-χ)) ?_
  apply Subtype.ext
  funext x
  simp [expOfSmooth, ← Real.exp_add]

/-- The plane wave `exp(k·x)`. -/
noncomputable def expPlaneWave (k : Fin 4 → ℝ) : SmoothFn 4 :=
  expOfSmooth (∑ i, k i • AntiDeSitter.coord i)

/-- The plane wave `exp(k·x)` is an eigenfunction of each derivative: `∂_μ exp(k·x)` equals
`k_μ exp(k·x)`. -/
theorem expPlaneWave_deriv (k : Fin 4 → ℝ) (μ : Fin 4) :
    smoothD 4 μ (expPlaneWave k) = k μ • expPlaneWave k := by
  have hl : smoothD 4 μ (∑ i, k i • AntiDeSitter.coord i) = k μ • (1 : SmoothFn 4) := by
    simp [map_sum, AntiDeSitter.coord_deriv]
  rw [expPlaneWave, expOfSmooth_deriv, hl, smul_one_mul]

/-- The plane wave is not zero anywhere, so a real multiple `r exp(k·x)` vanishes only when
`r = 0`. The proof evaluates at the origin, where the wave equals `1`. -/
theorem expPlaneWave_faithful (k : Fin 4 → ℝ) (r : ℝ) (h : r • expPlaneWave k = 0) :
    r = 0 := by
  have hv := congrArg (fun f : SmoothFn 4 => (f : (Fin 4 → ℝ) → ℝ) 0) h
  simpa [expPlaneWave, expOfSmooth] using hv

/-- **The conditions of `gauge_principle_selects_maxwell` can hold.** For smooth real functions
on spacetime and the coupling `1`, the exponential of any function is a local phase in the
sense of `QEDGauge.PhaseLaw`, and `exp(k·x)` is a plane wave for every `k`. So the theorem
applies with no further condition. Here the phase is a real exponential. For complex fields
with `c = i e` it is the usual phase. -/
theorem gauge_principle_selects_maxwell_smooth (a b : ℝ) :
    (∀ χ u : SmoothFn 4, IsUnit u → QEDGauge.PhaseLaw (smoothD 4) 1 χ u →
      ∀ P Q : Fin 4 → SmoothFn 4,
        (∀ μ ψ, QEDGauge.cov (smoothD 4) 1 Q μ (u * ψ) = u * QEDGauge.cov (smoothD 4) 1 P μ ψ) →
          potentialOperator (smoothD 4) a b Q = potentialOperator (smoothD 4) a b P) ↔
      b = -a :=
  gauge_principle_selects_maxwell (smoothD 4) (smoothD_commuting 4) isUnit_one
    (fun χ => ⟨expOfSmooth χ, expOfSmooth_isUnit χ,
      fun μ => by rw [expOfSmooth_deriv, one_mul]⟩)
    (fun k => ⟨expPlaneWave k, expPlaneWave_deriv k, expPlaneWave_faithful k⟩) a b

end Model

/-! ### Maxwell's equation accepts exactly the conserved sources -/

/-- **Maxwell's equation can be solved for a source exactly when the source is conserved.**
Take one wave vector `k` off the light cone. If some field solves Maxwell's equation with the
source `J`, then `J` is conserved: by `Forces.maxwell_unique`, from the box on Maxwell's
equations, the divergence of Maxwell's operator vanishes for every field. Conversely the
photon propagator solves the equation for every conserved source, by
`QEDScattering.photon_maxwell`. The theorem is about any source in momentum space. Reading:
the electron current is conserved (`QEDGauge.current_conserved`), so it is a source of this
kind, and in that sense the two equations of quantum electrodynamics fit together. This
theorem does not itself mention the electron current. -/
theorem maxwell_source_iff_conserved (k J : Fin 4 → ℝ) (hk : Forces.ksq k ≠ 0) :
    (∃ E : Fin 4 → ℝ, Forces.candidate1 1 (-1) k E = J) ↔ Forces.kdot k J = 0 := by
  constructor
  · rintro ⟨E, rfl⟩
    exact (Forces.maxwell_unique 1 (-1)).mpr rfl k E
  · intro hJ
    exact ⟨QEDScattering.photon 1 k J, (QEDScattering.photon_maxwell 1 k J hk hJ).1⟩

/-! ### The horizon is the same in every frame -/

/-- **Every frame agrees that an accelerated observer has a horizon.** Take a family of
changes of frame that obeys the relativity principle, never turns the space axis around
(`hpos`), and has bounded speeds of frames. By `Connections.bounded_frames`, from the box on
the top speed, there is then a top speed `c`: every frame moves slower than `c`, which the
statement records, and the changes of frame are Einstein's. Take an
observer with steady acceleration `a` and an event on or behind the light ray `x = c t`.
Describe, in any frame of the family, the separation between that event and the observer at
any moment. It is never within reach of a signal at the speed `c` or slower.

The proof turns such a signal in the new frame into one in the old frame. The interval is
the same in both frames by `Relativity.interval_invariant_of_relativity`, and the order in
time is kept because frames move slower than `c`. Then
`Horizon.accelerating_observer_has_a_horizon` rules the signal out. -/
theorem horizon_in_every_frame (F : Relativity.Frames) (h : F.Relativity)
    (hpos : ∀ v ∈ F.Vel, 0 < F.A v) (bounded : BddAbove F.Vel) :
    ∃ c : ℝ, 0 < c ∧ (∀ v ∈ F.Vel, |v| < c) ∧
      ∀ a : ℝ, 0 < a → ∀ v ∈ F.Vel, ∀ t₀ x₀ τ x' t' : ℝ, x₀ ≤ c * t₀ →
      F.mat v *ᵥ ![Horizon.obsX c a τ - x₀, Horizon.obsT c a τ - t₀] = ![x', t'] →
        ¬ |x'| ≤ c * t' := by
  obtain ⟨c, hc, hF⟩ := Connections.bounded_frames F h hpos bounded
  refine ⟨c, hc, fun v hv => (hF v hv).1, fun a ha v hv t₀ x₀ τ x' t' hbehind hxt hsig => ?_⟩
  apply Horizon.accelerating_observer_has_a_horizon c a t₀ x₀ τ hc ha hbehind
  generalize Horizon.obsX c a τ - x₀ = x at hxt ⊢
  generalize Horizon.obsT c a τ - t₀ = t at hxt ⊢
  have hK : ∀ u ∈ F.Vel, F.C u = -(1 / c ^ 2) * u * F.A u := fun u hu => by
    rw [(hF u hu).2.1]
    ring
  have hI := Relativity.interval_invariant_of_relativity F h (1 / c ^ 2) hK hv x t x' t' hxt
  have hA := hpos v hv
  have hA2 := Relativity.A_sq F h (1 / c ^ 2) hK hv
  have hvc := (hF v hv).1
  have hm : F.mat v = !![F.A v, -v * F.A v; -(1 / c ^ 2) * v * F.A v, F.A v] := by
    rw [Relativity.Frames.mat, hK v hv, Relativity.D_eq_A F h v hv]
  rw [hm] at hxt
  have h0 := congrFun hxt 0
  have h1 := congrFun hxt 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  -- the old time is a positive multiple of `t' + v x' / c²`
  have key : t = F.A v * (t' + v * x' / c ^ 2) := by
    linear_combination (F.A v * v / c ^ 2) * h0 + F.A v * h1 + (-t) * hA2
  have hvx : |v * x'| ≤ c * (c * t') := by
    rw [abs_mul]
    exact mul_le_mul hvc.le hsig (abs_nonneg _) hc.le
  have hnum : 0 ≤ t' + v * x' / c ^ 2 := by
    have hlow : -(c * (c * t')) ≤ v * x' := (neg_le_neg hvx).trans (neg_abs_le _)
    have he : t' + v * x' / c ^ 2 = (c * (c * t') + v * x') / c ^ 2 := by
      field_simp
    rw [he]
    exact div_nonneg (by linarith) (by positivity)
  have ht : 0 ≤ t := key ▸ mul_nonneg hA.le hnum
  -- the interval of the old separation is that of the new one
  have hcc : c ^ 2 * (1 / c ^ 2) = 1 := by field_simp
  have he : (c * t) ^ 2 - x ^ 2 = (c * t') ^ 2 - x' ^ 2 := by
    linear_combination (-c ^ 2) * hI + (x ^ 2 - x' ^ 2) * hcc
  have hx' : x' ^ 2 ≤ (c * t') ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le x']) (by linarith [le_abs_self x'])
  exact abs_le_of_sq_le_sq (by linarith) (mul_nonneg hc.le ht)

/-! ### The cosmological constant fixes the entropy of an interval -/

open Filter Topology in
/-- **The entropy of an interval from the cosmological constant.** Suppose the anti-de Sitter
metric of radius `L` in three dimensions solves Einstein's vacuum equation with cosmological
constant `Λ`. By `AntiDeSitter.ads_three`, from the box on anti-de Sitter space, it also
solves it with `-1 / L²`. The (0,0) entry (radial) `L²` of the metric is not zero, so `Λ = -1 / L²`.
The regulated length of the shortest arc over an interval of width `ℓ`, divided by `4 G`,
then grows like `log (ℓ / ε) / (2 G √(-Λ))` as the cutoff `ε` goes to zero, by
`Holography.interval_entropy_limit`. In other words the central charge `3 L / (2 G)` of the
interval formula is `3 / (2 G √(-Λ))`, fixed by the cosmological constant. -/
theorem interval_entropy_from_cosmological_constant (Λ G L ℓ : ℝ) (hL : 0 < L) (hG : G ≠ 0)
    (hℓ : 0 < ℓ)
    (vacuum : Curvature.einstein (Curvature.smoothD 3)
        (Curvature.leviCivita (Curvature.smoothD 3) (AntiDeSitter.ads 2 L)
          (AntiDeSitter.adsInv 2 L))
        (AntiDeSitter.ads 2 L) (AntiDeSitter.adsInv 2 L) + Λ • AntiDeSitter.ads 2 L = 0) :
    Tendsto (fun ε => Holography.surfaceLength L ℓ ε / (4 * G)
        - 1 / (2 * G * Real.sqrt (-Λ)) * Real.log (ℓ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h3 := AntiDeSitter.ads_three hL.ne'
  have hdiff : Λ • AntiDeSitter.ads 2 L - (-1 / L ^ 2) • AntiDeSitter.ads 2 L = 0 := by
    have := congrArg₂ (· - ·) vacuum h3
    simpa only [add_sub_add_left_eq_sub, sub_self] using this
  have h00 := congrArg (fun M => (M 0 0 : Curvature.SmoothFn 3)) hdiff
  have hval := congrArg (fun f : Curvature.SmoothFn 3 => (f : (Fin 3 → ℝ) → ℝ) 0) h00
  simp [AntiDeSitter.ads, AntiDeSitter.metric, AntiDeSitter.radial] at hval
  have hΛ : Λ = -1 / L ^ 2 := by
    have h1 : -1 / L ^ 2 * L ^ 2 = -1 := by field_simp
    rw [h1] at hval
    field_simp
    linarith
  have hs : Real.sqrt (-Λ) = 1 / L := by
    rw [show -Λ = (1 / L) ^ 2 by rw [hΛ]; ring]
    exact Real.sqrt_sq (by positivity)
  have hcoef : 1 / (2 * G * Real.sqrt (-Λ)) = Holography.brownHenneaux L G / 3 := by
    rw [hs]
    unfold Holography.brownHenneaux
    field_simp
  rw [hcoef]
  exact Holography.interval_entropy_limit L G ℓ hG hℓ

/-! ### The vacuum of the boundary description and its displacements -/

section Vacuum

open AdSBoundary AdSGravity AdSSymmetry AdSKilling

/-- A solution of the boundary description has no boundary waves exactly when both of its
metric coefficients vanish. `AdSBoundary.solution_values` says that the two waves of the
correspondence give the sum and the difference of the coefficients at every point. -/
theorem boundary_waves_vanish_iff {L : ℝ} (hL : L ≠ 0) (s : Solutions L) :
    (∀ σ : ℝ, ((correspondence hL s).1).val σ = 0 ∧ ((correspondence hL s).2).val σ = 0) ↔
      s.val.1 = 0 ∧ s.val.2 = 0 := by
  have hv0 : ∀ p, value (0 : AdSBoundary.Field) p = 0 := fun p => rfl
  constructor
  · intro hw
    have hsum : s.val.1 + s.val.2 = 0 := field_ext fun t q x => by
      rw [(solution_values hL s t q x).1, (hw _).1, hv0]
    have hdiff : s.val.1 - s.val.2 = 0 := field_ext fun t q x => by
      rw [(solution_values hL s t q x).2, (hw _).2, hv0]
    have h2 := two_unit (A := AdSBoundary.Field)
    exact ⟨h2.mul_right_eq_zero.mp (by linear_combination hsum + hdiff),
      h2.mul_right_eq_zero.mp (by linear_combination hsum - hdiff)⟩
  · rintro ⟨hP, hQ⟩ σ
    have h := solution_values hL s σ 0 0
    simp only [hP, hQ, add_zero, sub_zero, hv0] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- The vacuum, with both coefficients zero, is a solution with no boundary waves. -/
theorem vacuum_solution_exists {L : ℝ} (hL : L ≠ 0) :
    ∃ s : Solutions L, ∀ σ : ℝ,
      ((correspondence hL s).1).val σ = 0 ∧ ((correspondence hL s).2).val σ = 0 :=
  ⟨⟨(0, 0), (field_equations hL 0 0).mpr ⟨map_zero _, map_zero _, by simp [Conserved]⟩⟩,
    (boundary_waves_vanish_iff hL _).mpr ⟨rfl, rfl⟩⟩

/-- **The displacements that preserve the vacuum.** The boundary description of
three-dimensional gravity reads out two boundary waves from each solution. Take a solution
whose two waves vanish. By `AdSBoundary.solution_values`, through
`boundary_waves_vanish_iff`, the waves give both metric coefficients at every point, so both
are zero and the metric is the vacuum metric. By `AdSKilling.killing_sl` a displacement
preserves it exactly when it is the field of a pair of traceless two by two matrices.
`vacuum_solution_exists` shows that such a solution exists. -/
theorem vacuum_displacements {L : ℝ} (hL : L ≠ 0) (s : Solutions L)
    (no_waves : ∀ σ : ℝ, ((correspondence hL s).1).val σ = 0 ∧
      ((correspondence hL s).2).val σ = 0)
    (X : Vec AdSBoundary.Field) :
    lie D X (bulk BTZ.radius s.val.1 s.val.2 L) = 0 ↔ ∃ M N : sl₂, X = killingVector M N := by
  obtain ⟨hP, hQ⟩ := (boundary_waves_vanish_iff hL s).mp no_waves
  rw [hP, hQ, bulk, AdSSymmetry.lie_smul, ← killing_sl X]
  constructor
  · intro h
    have h' := congrArg (fun m => (1 / L ^ 2 : ℝ) • m) h
    simp only [smul_smul, smul_zero] at h'
    rwa [one_div_mul_cancel (pow_ne_zero 2 hL), one_smul] at h'
  · intro h
    rw [h, smul_zero]

/-- **Only the vacuum keeps every displacement of the vacuum.** A solution of the boundary
description is preserved by all the fields `killingVector M N` exactly when its two boundary
waves vanish. The field equations of the boundary description, `AdSBoundary.field_equations`,
make both coefficients independent of the radius and conserved, so `AdSSymmetry.variation`
gives the change of the metric along a displacement. By `AdSKilling.killing_iff` and
`AdSKilling.killing_sl` the translations in time and in space and the common scaling of time
and space are among the fields. Preserving them forces both coefficients to vanish, and then
the waves vanish by `boundary_waves_vanish_iff`. -/
theorem only_vacuum_keeps_displacements {L : ℝ} (hL : L ≠ 0) (s : Solutions L) :
    (∀ M N : sl₂, lie D (killingVector M N) (bulk BTZ.radius s.val.1 s.val.2 L) = 0) ↔
      ∀ σ : ℝ, ((correspondence hL s).1).val σ = 0 ∧ ((correspondence hL s).2).val σ = 0 := by
  rw [boundary_waves_vanish_iff hL s]
  constructor
  · intro H
    obtain ⟨hp, hq, hcons⟩ := (field_equations hL _ _).mp s.property
    have step : ∀ f Y : AdSBoundary.Field, Conformal D f Y → third (D 2) f = 0 →
        third (D 2) Y = 0 → D 2 f = 0 →
          changeP D s.val.1 s.val.2 f Y = 0 ∧ changeQ D s.val.1 s.val.2 f Y = 0 := by
      intro f Y hc hf hY h2f
      obtain ⟨M, N, hMN⟩ := (killing_sl _).mp
        ((killing_iff D BTZ.radius BTZ.reciprocal chart _).mpr ⟨f, Y, hc, hf, hY, rfl⟩)
      have hb := H M N
      rw [← hMN, bulk, AdSSymmetry.lie_smul] at hb
      have hm : lie D (vector D BTZ.reciprocal 0 f Y)
          (metric BTZ.radius s.val.1 s.val.2) = 0 := by
        have h' := congrArg (fun m => (1 / L ^ 2 : ℝ) • m) hb
        simp only [smul_smul, smul_zero] at h'
        rwa [one_div_mul_cancel (pow_ne_zero 2 hL), one_smul] at h'
      have hv : vector D BTZ.reciprocal 0 f Y = vector D BTZ.reciprocal s.val.2 f Y := by
        simp [vector, h2f]
      rw [hv, variation D BTZ.radius BTZ.reciprocal _ _ f Y chart hp hq hcons hc] at hm
      exact ⟨by simpa using congrFun (congrFun hm 0) 0,
        by simpa using congrFun (congrFun hm 0) 2⟩
    have h2 := two_unit (A := AdSBoundary.Field)
    have h4 : IsUnit (4 : AdSBoundary.Field) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0)).map
        (algebraMap ℝ AdSBoundary.Field)
    have h8 : IsUnit (8 : AdSBoundary.Field) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (8 : ℝ) ≠ 0)).map
        (algebraMap ℝ AdSBoundary.Field)
    -- translation in time
    obtain ⟨t1, t2⟩ := step 1 0 ⟨by simp, by simp, by simp [Conserved]⟩ (by simp [third])
      (by simp [third]) (by simp)
    simp [changeP, changeQ, third] at t1 t2
    have hP0 := h4.mul_right_eq_zero.mp t1
    have hQ0 := h2.mul_right_eq_zero.mp t2
    -- translation in space
    obtain ⟨x1, x2⟩ := step 0 1 ⟨by simp, by simp, by simp [Conserved]⟩ (by simp [third])
      (by simp [third]) (by simp)
    simp [changeP, changeQ, third] at x1 x2
    have hP2 := h4.mul_right_eq_zero.mp x1
    have hQ2 := h2.mul_right_eq_zero.mp x2
    -- common scaling of time and space
    obtain ⟨d1, d2⟩ := step (AntiDeSitter.coord 0) (AntiDeSitter.coord 2)
      ⟨by simp [AntiDeSitter.coord_deriv], by simp [AntiDeSitter.coord_deriv],
        by simp [Conserved, AntiDeSitter.coord_deriv]⟩
      (by simp [third, AntiDeSitter.coord_deriv]) (by simp [third, AntiDeSitter.coord_deriv])
      (by simp [AntiDeSitter.coord_deriv])
    simp [changeP, changeQ, third, AntiDeSitter.coord_deriv, hP0, hQ0, hP2, hQ2] at d1 d2
    exact ⟨h8.mul_right_eq_zero.mp d1, h4.mul_right_eq_zero.mp d2⟩
  · rintro ⟨hP, hQ⟩ M N
    rw [hP, hQ, bulk, AdSSymmetry.lie_smul, (killing_sl _).mpr ⟨M, N, rfl⟩, smul_zero]

end Vacuum

end Group6

end FromAxioms.Links
