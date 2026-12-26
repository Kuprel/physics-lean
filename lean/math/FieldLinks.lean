import math.Links

/-!
# Two more arrows of the proof map: the free field and the range, the polarization shift and
Einstein's weak-field equation

Each theorem below applies a result proved for one box of the proof map to get a claim of a
later box, in the style of `Links.lean`.

* `free-field > range`: `yukawa_solves_static_carrier_equation`. The free field box finds that
  the plane waves of the field of mass `M` are the moving particles of mass `M`
  (`Links.field_wave_iff_moving_particle`). If the wave of a carrier of mass `m` at rest is one
  of them, then `M = m`, and the field `exp(-m r) / r` of the range box
  (`Forces.yukawa_solves`) solves that same field equation, with time held still, at every
  point away from the source.

Two more results concern the polarization shift and Einstein's weak-field equation, but they do
not prove that arrow of the map, which stays argued in words.

* `polarization_shift_fixes_no_equation`: the shift `q λ + λ q` of a spin-2 polarization, with
  `q` on the light cone and `λ·q = 0`, is ignored by every candidate equation, so it cannot be
  the "ignores changes of coordinates" that picks out Einstein's. An equation other than
  Einstein's has a conserved source and ignores every such shift.
* `weak_einstein_carries_collision_iff_same_in_sideways_frames`: the polarization shift box
  (`Gauge.frame_invariance_iff_shift_invariance`) and the equivalence box lead to the claim of
  `Links.weak_einstein_carries_collision_iff_same_in_every_frame`. It passes through the
  equivalence box, so it is the two arrows polarization-shift > equivalence and
  equivalence > weak-einstein put together, not a direct proof of the third.
-/

namespace Theory.FieldLinks

noncomputable section

/-! ## The free field, then the range of a force -/

/-- **The second derivative of a function of the distance, along one axis.** Let
`s u = u² + c` be the squared distance from the origin as one coordinate `u` varies and the
other two are held, so that `c` is the sum of their squares. Let `g` have derivative `g1` at
every positive radius, and let `g1` have derivative `g2` at the radius `ρ = √(s x)`. Then the
second derivative of `g (√(s u))` at `u = x` is `g2 ρ · x² / ρ² + g1 ρ · c / ρ³`. -/
theorem second_of_radius (g g1 g2 s : ℝ → ℝ) (c x : ℝ) (hs : ∀ u, s u = u ^ 2 + c)
    (hpos : 0 < s x) (hg : ∀ r, 0 < r → HasDerivAt g (g1 r) r)
    (hg1 : HasDerivAt g1 (g2 (Real.sqrt (s x))) (Real.sqrt (s x))) :
    QuantumField.second (fun u => ((g (Real.sqrt (s u)) : ℝ) : ℂ)) x
      = ((g2 (Real.sqrt (s x)) * x ^ 2 / s x
          + g1 (Real.sqrt (s x)) * c / (s x * Real.sqrt (s x)) : ℝ) : ℂ) := by
  obtain rfl : s = fun u => u ^ 2 + c := funext hs
  beta_reduce at hpos hg1 ⊢
  -- the distance and its derivative, wherever it is not zero
  have hρ : ∀ u, 0 < u ^ 2 + c →
      HasDerivAt (fun u => Real.sqrt (u ^ 2 + c)) (2 * u / (2 * Real.sqrt (u ^ 2 + c))) u := by
    intro u hu
    have h' : HasDerivAt (fun u => u ^ 2 + c) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const c
    exact h'.sqrt hu.ne'
  -- the first derivative near `x`
  have hf : ∀ u, 0 < u ^ 2 + c → HasDerivAt (fun u => ((g (Real.sqrt (u ^ 2 + c)) : ℝ) : ℂ))
      (((g1 (Real.sqrt (u ^ 2 + c)) * (2 * u / (2 * Real.sqrt (u ^ 2 + c))) : ℝ) : ℂ)) u := by
    intro u hu
    exact ((hg _ (Real.sqrt_pos.mpr hu)).comp u (hρ u hu)).ofReal_comp
  have hopen : IsOpen {u : ℝ | 0 < u ^ 2 + c} := isOpen_lt continuous_const (by fun_prop)
  have hev : deriv (fun u => ((g (Real.sqrt (u ^ 2 + c)) : ℝ) : ℂ))
      =ᶠ[nhds x] fun u =>
        (((g1 (Real.sqrt (u ^ 2 + c)) * (2 * u / (2 * Real.sqrt (u ^ 2 + c))) : ℝ) : ℂ)) := by
    filter_upwards [hopen.mem_nhds hpos] with u hu
    exact (hf u hu).deriv
  -- the second derivative at `x`
  set ρ := Real.sqrt (x ^ 2 + c) with hρdef
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hρsq : ρ ^ 2 = x ^ 2 + c := Real.sq_sqrt hpos.le
  have h2 : HasDerivAt
      (fun u => g1 (Real.sqrt (u ^ 2 + c)) * (2 * u / (2 * Real.sqrt (u ^ 2 + c))))
      (g2 ρ * (2 * x / (2 * ρ)) * (2 * x / (2 * ρ)) + g1 ρ
        * ((2 * (2 * ρ) - 2 * x * (2 * (2 * x / (2 * ρ)))) / (2 * ρ) ^ 2)) x := by
    have hA := hg1.comp x (hρ x hpos)
    have hB := ((hasDerivAt_id' x).const_mul 2).div ((hρ x hpos).const_mul 2)
      (by positivity)
    refine (hA.mul hB).congr_deriv ?_
    simp only [Function.comp_apply, Pi.div_apply]
    rw [hρdef]
    ring
  rw [QuantumField.second, hev.deriv_eq, h2.ofReal_comp.deriv]
  congr 1
  have hx2 : x ^ 2 + c ≠ 0 := hpos.ne'
  field_simp
  linear_combination (x ^ 2 * g1 ρ - g2 ρ * x ^ 2 * ρ) * hρsq

/-- **Yukawa's field solves the static field equation of a massive carrier.** Take the free
field's equation of mass `M > 0` in three dimensions of space, `QuantumField.KleinGordon M`.
Suppose that the wave of a carrier of mass `m > 0` at rest, `exp(-i m t)`, solves it at one
event (`hwave`). The free field box (`Links.field_wave_iff_moving_particle`) says that the waves
of this field are exactly the particles of mass `M` seen from frames that keep the direction of
time: some change of frame `Λ` carries `(M, 0, 0, 0)` to `(m, 0, 0, 0)`. A change of frame
keeps the interval `-E² + p²` (`Wigner.IsFrame.interval_mulVec`), so `M² = m²`.

Then the field `exp(-m r) / r` of the range box, held still in time, solves the same equation
at every point away from the source (`r ≠ 0`). With time held still the equation says
`∇²φ = M² φ`. For a field that depends only on the distance `r`, the left side is
`φ'' + (2 / r) φ'`, and `Forces.yukawa_solves` (with `Forces.yukawa_deriv` and
`Forces.yukawa_deriv2`) gives `φ'' + (2 / r) φ' = m² φ`. So the `μ` of the range box is the
carrier's mass `m` (in units where `ħ = c = 1`). Increasing the distance by `1 / m`
multiplies `r` times the field by `1 / e` for `m > 0` and `r > 0`.

The theorem shows that Yukawa's field is a solution, not that it is the only one.

The hypotheses can be met: `carrier_wave_solves_its_field_equation` gives `hwave` for `M = m`. -/
theorem yukawa_solves_static_carrier_equation {M m : ℝ} (hM0 : 0 < M) (hm : 0 < m)
    (t₀ x₀ y₀ z₀ : ℝ)
    (hwave : QuantumField.KleinGordon M (QuantumField.shellWave ![m, 0, 0, 0]) t₀ x₀ y₀ z₀)
    (t x y z : ℝ) (hr : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    QuantumField.KleinGordon M
      (fun _ x y z => ((Forces.yukawa m (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) : ℝ) : ℂ))
      t x y z := by
  -- the free field box: the carrier's wave is a particle of mass `M`, so `M² = m²`
  obtain ⟨Λ, hΛ⟩ :=
    (Links.field_wave_iff_moving_particle hM0 ![m, 0, 0, 0] hm t₀ x₀ y₀ z₀).mp hwave
  have hshell := (Wigner.isFrame_toMatrix Λ).interval_mulVec ![M, 0, 0, 0]
  rw [hΛ] at hshell
  have hM : M ^ 2 = m ^ 2 := by
    simp [Wigner.interval] at hshell
    linarith
  -- the range box: the field and its two derivatives
  have hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
  set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) with hρdef
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hg : ∀ r, 0 < r → HasDerivAt (Forces.yukawa m)
      ((fun r => -(m * r + 1) * Real.exp (-(m * r)) / (r * r)) r) r :=
    fun r hr => Forces.yukawa_deriv m r hr.ne'
  have hg1 := Forces.yukawa_deriv2 m ρ hρpos.ne'
  have hsolve := Forces.yukawa_solves m ρ hρpos.ne'
  -- the second derivative along each axis
  have ex := second_of_radius (Forces.yukawa m)
    (fun r => -(m * r + 1) * Real.exp (-(m * r)) / (r * r))
    (fun r => (m ^ 2 * (r * r) + 2 * m * r + 2) * Real.exp (-(m * r)) / (r * r * r))
    (fun u => u ^ 2 + y ^ 2 + z ^ 2) (y ^ 2 + z ^ 2) x (fun u => by ring) hpos hg hg1
  have ey := second_of_radius (Forces.yukawa m)
    (fun r => -(m * r + 1) * Real.exp (-(m * r)) / (r * r))
    (fun r => (m ^ 2 * (r * r) + 2 * m * r + 2) * Real.exp (-(m * r)) / (r * r * r))
    (fun u => x ^ 2 + u ^ 2 + z ^ 2) (x ^ 2 + z ^ 2) y (fun u => by ring) hpos hg hg1
  have ez := second_of_radius (Forces.yukawa m)
    (fun r => -(m * r + 1) * Real.exp (-(m * r)) / (r * r))
    (fun r => (m ^ 2 * (r * r) + 2 * m * r + 2) * Real.exp (-(m * r)) / (r * r * r))
    (fun u => x ^ 2 + y ^ 2 + u ^ 2) (x ^ 2 + y ^ 2) z (fun u => by ring) hpos hg hg1
  have et : QuantumField.second
      (fun _ : ℝ => ((Forces.yukawa m (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) : ℝ) : ℂ)) t = 0 := by
    simp [QuantumField.second]
  unfold QuantumField.KleinGordon
  rw [et, ex, ey, ez]
  simp only at hsolve ⊢
  rw [← hρdef]
  have hρsq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  have key : (m ^ 2 * (ρ * ρ) + 2 * m * ρ + 2) * Real.exp (-(m * ρ)) / (ρ * ρ * ρ)
        * x ^ 2 / (x ^ 2 + y ^ 2 + z ^ 2)
      + -(m * ρ + 1) * Real.exp (-(m * ρ)) / (ρ * ρ) * (y ^ 2 + z ^ 2)
        / ((x ^ 2 + y ^ 2 + z ^ 2) * ρ)
      + ((m ^ 2 * (ρ * ρ) + 2 * m * ρ + 2) * Real.exp (-(m * ρ)) / (ρ * ρ * ρ)
        * y ^ 2 / (x ^ 2 + y ^ 2 + z ^ 2)
      + -(m * ρ + 1) * Real.exp (-(m * ρ)) / (ρ * ρ) * (x ^ 2 + z ^ 2)
        / ((x ^ 2 + y ^ 2 + z ^ 2) * ρ))
      + ((m ^ 2 * (ρ * ρ) + 2 * m * ρ + 2) * Real.exp (-(m * ρ)) / (ρ * ρ * ρ)
        * z ^ 2 / (x ^ 2 + y ^ 2 + z ^ 2)
      + -(m * ρ + 1) * Real.exp (-(m * ρ)) / (ρ * ρ) * (x ^ 2 + y ^ 2)
        / ((x ^ 2 + y ^ 2 + z ^ 2) * ρ))
      = M ^ 2 * Forces.yukawa m ρ := by
    rw [hM, ← hsolve, ← hρsq]
    field_simp
    linear_combination (-(m ^ 2 * ρ ^ 2)) * hρsq
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at key' ⊢
  linear_combination -key'

/-- The hypothesis of `yukawa_solves_static_carrier_equation` can be met: the wave of a carrier of
mass `m` at rest solves the free field's equation of mass `m`, at every event. -/
theorem carrier_wave_solves_its_field_equation (m t x y z : ℝ) :
    QuantumField.KleinGordon m (QuantumField.shellWave ![m, 0, 0, 0]) t x y z := by
  refine (QuantumField.shell_wave_solves_klein_gordon m _ t x y z).mpr ?_
  simp [Wigner.interval]

/-! ## The polarization shift and Einstein's weak-field equation -/

/-- **Every candidate equation ignores the polarization shift.** Shifting the polarization `ε`
of a massless spin-2 wave with wave vector `q` by `ε → ε + c q` (with `ε·q = 0`) changes the
field `ε ε` by `q λ + λ q`, where `λ = c ε + (c² / 2) q`; since `q·q = 0`, also `λ·q = 0`. For a
real wave vector `k` on the light cone (`k·k = 0`) and a real `ξ` with `k·ξ = 0`, every
two-derivative candidate equation `Forces.candidate a b c d e` gives zero on such a change
`k ξ + ξ k`. This is `Forces.candidate_pureGauge` with both dot products set to zero. -/
theorem candidate_ignores_on_shell_shift (a b c d e : ℝ) (k ξ : Fin 4 → ℝ)
    (hk : Forces.ksq k = 0) (hξ : Forces.kdot k ξ = 0) (μ ν : Fin 4) :
    Forces.candidate a b c d e k (Forces.pureGauge k ξ) μ ν = 0 := by
  rw [Forces.candidate_pureGauge, hk, hξ]
  ring

/-- **The polarization shift alone does not pick out Einstein's equation.** The candidate
equation with `(a, b, c, d, e) = (1, -1, 0, 0, 1)` has a conserved source
(`Forces.conserved_iff`) and ignores every change `k ξ + ξ k` with `k·k = 0` and `k·ξ = 0`, the
kind the polarization shift makes (`candidate_ignores_on_shell_shift`). Yet it does not ignore
every change of coordinates (`Forces.gauge_invariant_iff`), so by
`Forces.spin_two_equation_unique` it is not Einstein's equation. To fix the last free number,
the demand of `Forces.only_einstein` that the equation ignore changes of coordinates must reach
`ξ` with `k·ξ ≠ 0` or `k` off the light cone, which the polarization shift of a free wave never
does. -/
theorem polarization_shift_fixes_no_equation :
    (∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
        ∀ ν, Forces.divergence k (Forces.candidate 1 (-1) 0 0 1 k h) ν = 0) ∧
      (∀ (k ξ : Fin 4 → ℝ), Forces.ksq k = 0 → Forces.kdot k ξ = 0 →
        ∀ μ ν, Forces.candidate 1 (-1) 0 0 1 k (Forces.pureGauge k ξ) μ ν = 0) ∧
      ¬ ∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4),
        Forces.candidate 1 (-1) 0 0 1 k (Forces.pureGauge k ξ) μ ν = 0 := by
  refine ⟨(Forces.conserved_iff 1 (-1) 0 0 1).mpr ⟨rfl, rfl, by norm_num⟩,
    fun k ξ hk hξ => candidate_ignores_on_shell_shift _ _ _ _ _ k ξ hk hξ, fun h => ?_⟩
  have := (Forces.gauge_invariant_iff 1 (-1) 0 0 1).mp h
  norm_num at this

/-- Four momenta in a collision where particles `0` and `1` go in and `2` and `3` come out
are **admissible** when energy and momentum are conserved and no particle moves along the
carrier `q = (1, 0, 0, 1)`, so that no denominator `p·q` of the soft factor is zero. -/
def Admissible (p : Fin 4 → Fin 4 → ℂ) : Prop :=
  p 2 + p 3 = p 0 + p 1 ∧ ∀ n, HigherSpin.mink (p n) Gauge.qC ≠ 0

/-- A change of frame acts linearly. -/
theorem act_add (Λ : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℂ) :
    Gauge.act Λ (u + v) = Gauge.act Λ u + Gauge.act Λ v := by
  simp only [Gauge.act, Matrix.mulVec_add]

/-- A sideways shift of frame turns admissible momenta into admissible momenta, and back. -/
theorem admissible_shift_iff (a b : ℝ) (p : Fin 4 → Fin 4 → ℂ) :
    Admissible (fun n => Gauge.act (Gauge.shiftFrame a b) (p n)) ↔ Admissible p := by
  have hq : ∀ u : Fin 4 → ℂ, HigherSpin.mink (Gauge.act (Gauge.shiftFrame a b) u) Gauge.qC
      = HigherSpin.mink u Gauge.qC := by
    intro u
    conv_lhs => rw [← Gauge.act_shiftFrame_momentum a b]
    exact Gauge.mink_act_shiftFrame a b u Gauge.qC
  have hback : ∀ u, Gauge.act (Gauge.shiftFrame (-a) (-b)) (Gauge.act (Gauge.shiftFrame a b) u)
      = u := by
    intro u
    rw [← Gauge.act_mul, Gauge.shiftFrame_inv_left, Gauge.act_one]
  simp only [Admissible, hq]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (Gauge.act (Gauge.shiftFrame (-a) (-b))) h
    simp only [act_add, hback] at h'
    exact h'
  · simp only [← act_add, h]

/-- **Einstein's weak-field equation carries every such collision exactly when observers in
frames shifted sideways agree.** Two kinds of particle collide head on and are deflected, as in
`Forces.equivalence_principle_iff`, with couplings `ga` and `gb` to a massless spin-2 carrier
moving up the z axis with circular polarization `ε₊`. Ask that the soft spin-2 factor
`HigherSpin.soft 2` be the same for an observer in any frame shifted sideways
(`Gauge.shiftFrame a b`), who sees the momenta shifted, for every admissible set of momenta of
the two kinds (energy and momentum conserved, none along the carrier). This is frame symmetry for the
sideways shifts, the changes of frame of the polarization shift box.

The polarization shift box (`Gauge.frame_invariance_iff_shift_invariance`) turns this demand
into the demand that the factor not notice the shift `ε₊ → ε₊ + c q`, for every complex `c`.
For the head-on collision that forces `ga = gb` (`HigherSpin.spin_two_equivalence_principle`),
which is the hypothesis of `Links.weak_einstein_carries_collision_iff_same_in_every_frame`:
so Einstein's weak-field equation `G[h] = T` has a symmetric solution with the collision's
source `T`. The other way, a solution forces `ga = gb`, and with one coupling the factor of
every conserving collision is the same in every frame shifted sideways.

The wave vector `q` of the source must be off the light cone and not at right angles to any of
the four momenta; `Links.head_on_wave_vector_exists` gives one.

The proof passes through the equivalence box (`HigherSpin.spin_two_equivalence_principle` and
`Forces.equivalence_principle_iff`), so it is the two arrows polarization-shift > equivalence
and equivalence > weak-einstein put together. One thing it adds to
`Connections.equal_couplings_from_frames` is that the demand is made only for admissible
momenta, so no denominator `p·q` is ever zero.

What this does not give: the polarization shift does not by itself make the field equation
blind to every change of coordinates (`hgauge` of `Forces.only_einstein`); see
`polarization_shift_fixes_no_equation`. -/
theorem weak_einstein_carries_collision_iff_same_in_sideways_frames (Ea Eb k θ ga gb : ℝ)
    (hEa : 0 < Ea) (hEb : 0 < Eb) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) (q : Fin 4 → ℝ)
    (hq : ∀ n, Forces.minkowski
      ((![Forces.pA Ea k, Forces.pB Eb k, Forces.pA' Ea k θ, Forces.pB' Eb k θ] :
        Fin 4 → Fin 4 → ℝ) n) q ≠ 0)
    (hq2 : Forces.ksq q ≠ 0) :
    (∀ (a b : ℝ) (p : Fin 4 → Fin 4 → ℂ), Admissible p →
      HigherSpin.soft 2 (HigherSpin.weights ga gb)
          (fun n => Gauge.act (Gauge.shiftFrame a b) (p n)) Gauge.qC Gauge.pol
        = HigherSpin.soft 2 (HigherSpin.weights ga gb) p Gauge.qC Gauge.pol) ↔
      ∃ h : Fin 4 → Fin 4 → ℝ, (∀ μ ν, h μ ν = h ν μ) ∧
        ∀ μ ν, Forces.einstein q h μ ν = Links.softSpinTwoSource ![-1, -1, 1, 1] ![ga, gb, ga, gb]
          ![Forces.pA Ea k, Forces.pB Eb k, Forces.pA' Ea k θ, Forces.pB' Eb k θ] q μ ν := by
  classical
  -- the soft factor, counted only for admissible momenta
  let amp : (Fin 4 → Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ := fun p k' e =>
    if Admissible p then HigherSpin.soft 2 (HigherSpin.weights ga gb) p k' e else 0
  have hcov : ∀ (a b : ℝ) (p : Fin 4 → Fin 4 → ℂ) (k' e : Fin 4 → ℂ),
      amp (fun n => Gauge.act (Gauge.shiftFrame a b) (p n)) (Gauge.act (Gauge.shiftFrame a b) k')
        (Gauge.act (Gauge.shiftFrame a b) e) = amp p k' e := by
    intro a b p k' e
    simp only [amp, admissible_shift_iff, Gauge.soft_covariant]
  have hiff := Gauge.frame_invariance_iff_shift_invariance amp hcov
  have hsame_iff : (∀ (a b : ℝ) (p : Fin 4 → Fin 4 → ℂ), Admissible p →
      HigherSpin.soft 2 (HigherSpin.weights ga gb)
          (fun n => Gauge.act (Gauge.shiftFrame a b) (p n)) Gauge.qC Gauge.pol
        = HigherSpin.soft 2 (HigherSpin.weights ga gb) p Gauge.qC Gauge.pol) ↔
      ∀ (a b : ℝ) (p : Fin 4 → Fin 4 → ℂ),
        amp (fun n => Gauge.act (Gauge.shiftFrame a b) (p n)) Gauge.qC Gauge.pol
          = amp p Gauge.qC Gauge.pol := by
    constructor
    · intro h a b p
      by_cases hp : Admissible p
      · simp only [amp, admissible_shift_iff, ite_eq_left hp]
        exact h a b p hp
      · simp only [amp, admissible_shift_iff, ite_eq_right hp]
    · intro h a b p hp
      have h1 := h a b p
      simp only [amp, admissible_shift_iff, ite_eq_left hp] at h1
      exact h1
  rw [hsame_iff, hiff,
    ← Links.weak_einstein_carries_collision_iff_same_in_every_frame Ea Eb k θ ga gb hEa hEb hk hθ
      q hq hq2,
    Forces.equivalence_principle_iff Ea Eb k θ ga gb hEa hEb hk hθ]
  -- the head-on collision is admissible
  have hcoll : Admissible (HigherSpin.momenta Ea Eb k θ) :=
    ⟨(HigherSpin.momentum_conserved Ea Eb k θ).symm,
      HigherSpin.momenta_q_ne_zero Ea Eb k θ hEa hEb⟩
  constructor
  · intro hshift
    have hinv : HigherSpin.Invariant 2 (HigherSpin.weights ga gb) (HigherSpin.momenta Ea Eb k θ)
        HigherSpin.qUp HigherSpin.pol := by
      intro c
      have h1 := hshift c (HigherSpin.momenta Ea Eb k θ)
      simp only [amp, ite_eq_left hcoll] at h1
      exact h1
    have hg := (HigherSpin.spin_two_equivalence_principle Ea Eb k θ ga gb hEa hEb hk hθ).mp hinv
    exact_mod_cast hg
  · rintro rfl c p
    by_cases hp : Admissible p
    · simp only [amp, ite_eq_left hp]
      obtain ⟨hcons, hpq⟩ := hp
      have hinv := (HigherSpin.spin_two_conditions (HigherSpin.weights ga ga) p Gauge.qC
        Gauge.pol hpq).mpr ⟨?_, ?_⟩
      · exact hinv c
      all_goals
        have h0 := congrFun hcons 0
        have h1 := congrFun hcons 1
        have h2 := congrFun hcons 2
        have h3 := congrFun hcons 3
        simp only [Pi.add_apply] at h0 h1 h2 h3
        simp only [Fin.sum_univ_four, HigherSpin.weights, HigherSpin.mink, Gauge.pol, Gauge.qC,
          HigherSpin.vec4_0, HigherSpin.vec4_1, HigherSpin.vec4_2, HigherSpin.vec4_3]
        first
          | linear_combination (ga : ℂ) * (h1 + Complex.I * h2)
          | linear_combination (ga : ℂ) * (h3 - h0)
    · simp only [amp, ite_eq_right hp]

end

end Theory.FieldLinks
