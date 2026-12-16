import Mathlib
import FromAxioms.Continuity
import FromAxioms.Qubit

/-!
# Evolution in time: the group law, the choice of phase, and the Schrödinger equation

Step 4 of the page reads the change that time brings as steady rotation.
`Continuity.schrodinger_for_matrices` turns a continuous family of unitary matrices `U t` that
composes like time, `U (s + t) = U s * U t`, into the Schrödinger equation. This file supplies
that family.

Continuity in time is a regularity assumption of its own, as in `Continuity.lean`. It is not
rule pure-state reachability of the page. pure-state reachability says that any pure state can be carried to any other along a continuous
path of reversible changes; it says nothing about how the change brought by a wait of `t`
depends on `t`.

## Where the group law comes from

Let `E t₁ t₂` be the reversible change from time `t₁` to time `t₂`. Going from `t₁` to `t₂`
and then from `t₂` to `t₃` is the same as going from `t₁` to `t₃`:
`E t₂ t₃ * E t₁ t₂ = E t₁ t₃`. By frame symmetry the laws are the same at every time, so moving both times
by the same amount gives the same change. Then `U t = E 0 t` obeys the group law.

## The choice of phase

A state is a ray: a vector and its multiples by a phase `c` with `‖c‖ = 1` describe the same
state. So a matrix and its multiples by phases describe the same change, and the two rules
above need only hold up to phases. What follows is `U (s + t) = c • (U s * U t)` with a phase
`c` that may depend on `s` and `t`. Bargmann (1954) showed that on the real line such phases
can always be removed. In finite dimensions there is a short proof.

1. The determinant of `U t` has length one and is continuous in `t`. It has a continuous
   logarithm along the line, because `exp` is a covering map of the punctured plane
   (`Complex.isCoveringMapOn_exp`) and the line has no holes.
2. Divide `U t` by an `N`-th root of its determinant, taken from that logarithm. The new
   matrices `V t` have determinant one.
3. Then `V (s + t) = k • (V s * V t)` with `k ^ N = 1`. The leftover phase `k` is continuous
   in `(s, t)`, it has only `N` possible values, and the plane is connected. So `k` is one
   constant `ω`.
4. The family `ω • V t` obeys the group law exactly.

## Main results

* `group_law`: composition and the same laws at every time give `U (s + t) = U s * U t`.
* `group_law_up_to_phase`: the same when every equality holds only up to a phase.
* `exists_continuous_log`: a continuous function from the line to the nonzero complex numbers
  has a continuous logarithm.
* `bargmann_lift`: a continuous unitary family that obeys the group law up to phases can be
  multiplied by continuous phases so that it obeys the group law exactly.
* `schrodinger_up_to_phase`, `schrodinger_from_composition`: the rephased family obeys the
  Schrödinger equation with a Hermitian Hamiltonian.
* `phase_choice_shifts_energy`: another choice of phases changes the Hamiltonian only by a
  real multiple of the identity, a shift of the zero of energy.
* `evolution_is_exponential`: the rephased family is `exp (-(i t H))`. This is Stone's
  theorem for `N` levels.
* `qubit_schrodinger`, `qubit_turns_obey_schrodinger`: the turns `Qubit.U` of one bit are such
  a family, and their Hamiltonian is `σz / 2`.

## What is not checked

The matrices `U t` are assumed to be chosen so that their entries are continuous in `t`. This
is assumed, not derived from finite state geometry to exact bit tests or frame symmetry to the static interaction. Two points are left open. First, continuity
in time is a regularity input of its own. pure-state reachability gives a path between two pure states.
Continuity as a function of the waiting time requires a separate argument. Second, a physical change acts on
rays, and that a family of rays that changes continuously has a continuous choice of matrices
is not proved here.

For a family that obeys the group law exactly, continuity at time zero is enough
(`Continuity.continuous_of_continuousAt_zero`, `Continuity.schrodinger_from_continuity_at_zero`).
The theorems here that allow phases (`bargmann_lift`, `schrodinger_up_to_phase`,
`schrodinger_from_composition`, `evolution_is_exponential`) assume continuity at every time, and
continuity at time zero would not do for them. For one level, take `U t = 1` for every `t`
except `U 5 = -1`. This family obeys the group law up to a phase and is continuous near time
zero, but no continuous choice of phases makes it obey the group law exactly.

## Source

V. Bargmann, "On unitary ray representations of continuous groups", Annals of Mathematics 59
(1954), 1-46. The removal of phases for the line is the simplest case of his theorem. See also
S. Weinberg, *The Quantum Theory of Fields*, Volume I (1995), Section 2.7. The exponential
form is M. H. Stone, "On one-parameter unitary groups in Hilbert space", Annals of
Mathematics 33 (1932), 643-648, here for finitely many levels.
-/

namespace FromAxioms.Evolution

open scoped Matrix

variable {N : ℕ}

/-! ## Part 1. The group law from composition and the same laws at every time -/

/-- **Composition and the same laws at every time give the group law.** Let `E t₁ t₂` be the
change from time `t₁` to time `t₂`, an element of any monoid, for example the `N × N`
matrices. Suppose changes compose: from `t₁` to `t₂` and then on to `t₃` is the same as from
`t₁` to `t₃` (`E t₂ t₃ * E t₁ t₂ = E t₁ t₃`). Suppose too that the laws are the same at every
time, as frame symmetry says: moving both times by the same amount `a` gives the same change. Then the
change `U t = E 0 t` over a stretch of time `t` composes like time:
`U (s + t) = U s * U t`. -/
theorem group_law {M : Type*} [Monoid M] (E : ℝ → ℝ → M)
    (hcomp : ∀ t₁ t₂ t₃, E t₂ t₃ * E t₁ t₂ = E t₁ t₃)
    (hshift : ∀ t₁ t₂ a, E (t₁ + a) (t₂ + a) = E t₁ t₂) (s t : ℝ) :
    E 0 (s + t) = E 0 s * E 0 t := by
  have h := hshift 0 s t
  rw [zero_add] at h
  rw [← hcomp 0 t (s + t), h]

/-- Two matrices are equal up to a phase when `A = c • B` for a complex number `c` of length
one. Then they do the same thing to every ray, so they describe the same physical change. -/
def EqUpToPhase (A B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • B

/-- **The group law up to a phase.** A state is a ray, so the matrix of a change is fixed
only up to a phase. Suppose the two rules of `group_law` hold only up to phases. Then
`U t = E 0 t` obeys the group law up to a phase: `U (s + t) = c • (U s * U t)` for a complex
number `c` of length one. -/
theorem group_law_up_to_phase (E : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hcomp : ∀ t₁ t₂ t₃, EqUpToPhase (E t₂ t₃ * E t₁ t₂) (E t₁ t₃))
    (hshift : ∀ t₁ t₂ a, EqUpToPhase (E (t₁ + a) (t₂ + a)) (E t₁ t₂)) (s t : ℝ) :
    EqUpToPhase (E 0 (s + t)) (E 0 s * E 0 t) := by
  obtain ⟨c₁, hc₁, h₁⟩ := hcomp 0 t (s + t)
  obtain ⟨c₂, hc₂, h₂⟩ := hshift 0 s t
  rw [zero_add] at h₂
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    simp at hc₁
  refine ⟨c₁⁻¹ * c₂, by rw [norm_mul, norm_inv, hc₁, hc₂, inv_one, one_mul], ?_⟩
  rw [mul_smul, ← smul_mul_assoc, ← h₂, h₁, smul_smul, inv_mul_cancel₀ hc₁0, one_smul]

/-! ## Part 2. Removing the phases (Bargmann) -/

/-- A complex number of length one, times its complex conjugate, is one. -/
lemma star_mul_self_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  have h : (starRingEnd ℂ) c * c = (‖c‖ : ℂ) ^ 2 := Complex.conj_mul' c
  rw [hc, Complex.ofReal_one, one_pow] at h
  exact h

/-- Multiplying a unitary matrix by a phase gives a unitary matrix. -/
lemma unitary_smul {A : Matrix (Fin N) (Fin N) ℂ} (hA : Aᴴ * A = 1) {c : ℂ} (hc : ‖c‖ = 1) :
    (c • A)ᴴ * (c • A) = 1 := by
  rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, hA, star_mul_self_of_norm_eq_one hc,
    one_smul]

/-- **A continuous logarithm along the line.** A continuous function `f` from the real line
to the nonzero complex numbers is `exp g` for a continuous `g`. The reason is that `exp`
wraps the complex plane around the punctured plane as a covering map, and a continuous map
from the line, which has no holes, lifts through a covering map. -/
theorem exists_continuous_log {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t, Complex.exp (g t) = f t := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(ℝ, ℂ)) (a₀ := 0) (e₀ := Complex.log (f 0)) (Complex.exp_log (h0 0)) h0
  exact ⟨F, F.continuous, fun t => congrFun hF t⟩

/-- **A continuous choice among finitely many values is constant.** A continuous function on
the plane whose values are all `n`-th roots of one, for some `n > 0`, takes one value only.
There are only `n` such roots, and the plane is connected. -/
theorem eq_of_pow_eq_one {K : ℝ × ℝ → ℂ} (hK : Continuous K) {n : ℕ} (hn : 0 < n)
    (hpow : ∀ p, K p ^ n = 1) (p q : ℝ × ℝ) : K p = K q := by
  have hfin : {z : ℂ | z ^ n = 1}.Finite := by
    refine (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRootsFinset hn] using hz
  exact isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hK.continuousOn
    (fun x _ => hpow x) (Set.mem_univ p) (Set.mem_univ q)

/-- **Bargmann's theorem for the line, with `N` levels.** Let `U t` be a unitary `N × N`
matrix for each time `t`, with every entry continuous in `t`. Suppose the family obeys the
group law up to a phase: for all `s` and `t`, `U (s + t) = c • (U s * U t)` for some complex
number `c` of length one, which may depend on `s` and `t`. Then there is a continuous phase
`φ t` of length one such that the family `φ t • U t` obeys the group law exactly. Each
`φ t • U t` is the same physical change as `U t`. Continuity is assumed at every time, not only
at time zero; the header says why that matters when phases are allowed. -/
theorem bargmann_lift (U : ℝ → Matrix (Fin N) (Fin N) ℂ) (hunit : ∀ t, (U t)ᴴ * U t = 1)
    (hcont : ∀ i j, Continuous fun t => U t i j)
    (hproj : ∀ s t, EqUpToPhase (U (s + t)) (U s * U t)) :
    ∃ φ : ℝ → ℂ, Continuous φ ∧ (∀ t, ‖φ t‖ = 1) ∧
      ∀ s t, φ (s + t) • U (s + t) = (φ s • U s) * (φ t • U t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ => 1, continuous_const, fun _ => norm_one, fun _ _ => Subsingleton.elim _ _⟩
  have hU : Continuous U := continuous_matrix hcont
  -- the determinant has length one and a continuous logarithm `g`
  have hdet : ∀ t, ‖(U t).det‖ = 1 := fun t => CStarRing.norm_of_mem_unitary
    (Matrix.det_of_mem_unitary (Matrix.mem_unitaryGroup_iff'.mpr (hunit t)))
  obtain ⟨g, hg, hexp⟩ : ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t, Complex.exp (g t) = (U t).det :=
    exists_continuous_log hU.matrix_det fun t h => by simpa [h] using hdet t
  -- divide `U t` by an `N`-th root of its determinant
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℂ, ∀ t, ψ t = Complex.exp (-g t / N) := ⟨_, fun _ => rfl⟩
  have hψc : Continuous ψ := by
    rw [show ψ = fun t => Complex.exp (-g t / N) from funext hψ]
    fun_prop
  have hψdet : ∀ t, ψ t ^ N * (U t).det = 1 := by
    intro t
    rw [hψ, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hN0, ← hexp t, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero]
  have hψn : ∀ t, ‖ψ t‖ = 1 := by
    intro t
    have h := congrArg norm (hψdet t)
    rw [norm_mul, norm_pow, hdet t, mul_one, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Matrix (Fin N) (Fin N) ℂ, ∀ t, V t = ψ t • U t :=
    ⟨_, fun _ => rfl⟩
  have hVc : Continuous V := by
    rw [show V = fun t => ψ t • U t from funext hV]
    exact hψc.smul hU
  have hVdet : ∀ t, (V t).det = 1 := by
    intro t
    rw [hV, Matrix.det_smul, Fintype.card_fin, hψdet]
  have hVV : ∀ t, V t * (V t)ᴴ = 1 := by
    intro t
    rw [mul_eq_one_comm, hV]
    exact unitary_smul (hunit t) (hψn t)
  -- the leftover phase `K (s, t)`, read off from one diagonal entry
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ → ℂ,
      ∀ p, K p = (V (p.1 + p.2) * (V p.2)ᴴ * (V p.1)ᴴ) i₀ i₀ := ⟨_, fun _ => rfl⟩
  have hKc : Continuous K := by
    rw [show K = fun p => (V (p.1 + p.2) * (V p.2)ᴴ * (V p.1)ᴴ) i₀ i₀ from funext hK]
    exact (((hVc.comp (continuous_fst.add continuous_snd)).matrix_mul
      (hVc.comp continuous_snd).matrix_conjTranspose).matrix_mul
      (hVc.comp continuous_fst).matrix_conjTranspose).matrix_elem i₀ i₀
  have hkey : ∀ s t, V (s + t) = K (s, t) • (V s * V t) ∧ K (s, t) ^ N = 1 := by
    intro s t
    obtain ⟨c, hc, hst⟩ := hproj s t
    -- the phase that relates `V (s + t)` to `V s * V t`
    have hVk : V (s + t) = (ψ (s + t) * c * star (ψ s) * star (ψ t)) • (V s * V t) := by
      rw [hV, hV, hV, hst, smul_mul_smul_comm, smul_smul, smul_smul]
      congr 1
      linear_combination (-(ψ (s + t) * c)) * star_mul_self_of_norm_eq_one (hψn s)
        + (-(ψ (s + t) * c * (star (ψ s) * ψ s))) * star_mul_self_of_norm_eq_one (hψn t)
    have hKk : K (s, t) = ψ (s + t) * c * star (ψ s) * star (ψ t) := by
      rw [hK]
      dsimp only
      rw [hVk, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc (V s), hVV t, Matrix.mul_one,
        hVV s]
      simp
    refine ⟨by rw [hKk]; exact hVk, ?_⟩
    have h := congrArg Matrix.det hVk
    simp only [Matrix.det_smul, Matrix.det_mul, hVdet, Fintype.card_fin, mul_one] at h
    rw [hKk]
    exact h.symm
  -- the leftover phase is one constant `ω`
  have hconst : ∀ s t, K (s, t) = K (0, 0) := fun s t =>
    eq_of_pow_eq_one hKc hN (fun p => (hkey p.1 p.2).2) (s, t) (0, 0)
  have hω : ‖K (0, 0)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hkey 0 0).2 hN.ne'
  refine ⟨fun t => K (0, 0) * ψ t, continuous_const.mul hψc, fun t => ?_, fun s t => ?_⟩
  · rw [norm_mul, hω, hψn, one_mul]
  · simp only [mul_smul, ← hV]
    rw [(hkey s t).1, hconst s t, smul_mul_smul_comm, smul_smul]

/-! ## Part 3. The Schrödinger equation for the rephased family -/

/-- **The Schrödinger equation, with the choice of phase.** Let `U t` be a unitary `N × N`
matrix for each time `t`, with every entry continuous in `t`, that obeys the group law up to
a phase. Then there is a continuous phase `φ t` of length one and a Hermitian matrix `H` such
that the rephased family `W t = φ t • U t` obeys the Schrödinger equation
`dW/dt = -(i H) W`, entry by entry. `W t` and `U t` are the same physical changes. -/
theorem schrodinger_up_to_phase (U : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hunit : ∀ t, (U t)ᴴ * U t = 1) (hcont : ∀ i j, Continuous fun t => U t i j)
    (hproj : ∀ s t, EqUpToPhase (U (s + t)) (U s * U t)) :
    ∃ φ : ℝ → ℂ, Continuous φ ∧ (∀ t, ‖φ t‖ = 1) ∧ ∃ H : Matrix (Fin N) (Fin N) ℂ,
      H.IsHermitian ∧ ∀ t i j, HasDerivAt (fun s => (φ s • U s) i j)
        ((-(Complex.I • H) * (φ t • U t)) i j) t := by
  obtain ⟨φ, hφc, hφn, hlaw⟩ := bargmann_lift U hunit hcont hproj
  have hWc : ∀ i j, Continuous fun t => (φ t • U t) i j := fun i j => hφc.mul (hcont i j)
  obtain ⟨H, hH, hd⟩ := Continuity.schrodinger_for_matrices (fun t => φ t • U t) hlaw
    (fun t => unitary_smul (hunit t) (hφn t)) hWc
  exact ⟨φ, hφc, hφn, H, hH, hd⟩

/-- **From composition to the Schrödinger equation.** Let `E t₁ t₂` be the `N × N` matrix of
the change from time `t₁` to time `t₂`. Suppose changes compose up to a phase, and the laws
are the same at every time up to a phase (frame symmetry). Suppose the changes `E 0 t` from time zero
are unitary and continuous in `t`. Then after a continuous choice of phase `φ t` the changes
from time zero obey the Schrödinger equation with a Hermitian Hamiltonian `H`. -/
theorem schrodinger_from_composition (E : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hcomp : ∀ t₁ t₂ t₃, EqUpToPhase (E t₂ t₃ * E t₁ t₂) (E t₁ t₃))
    (hshift : ∀ t₁ t₂ a, EqUpToPhase (E (t₁ + a) (t₂ + a)) (E t₁ t₂))
    (hunit : ∀ t, (E 0 t)ᴴ * E 0 t = 1) (hcont : ∀ i j, Continuous fun t => E 0 t i j) :
    ∃ φ : ℝ → ℂ, Continuous φ ∧ (∀ t, ‖φ t‖ = 1) ∧ ∃ H : Matrix (Fin N) (Fin N) ℂ,
      H.IsHermitian ∧ ∀ t i j, HasDerivAt (fun s => (φ s • E 0 s) i j)
        ((-(Complex.I • H) * (φ t • E 0 t)) i j) t :=
  schrodinger_up_to_phase (E 0) hunit hcont (group_law_up_to_phase E hcomp hshift)

/-- **The choice of phase only moves the zero of energy.** Let `W₁` and `W₂` be two families
of `N × N` matrices that describe the same physical changes: `W₂ t = χ t • W₁ t` for some
complex numbers `χ t`. Suppose both start at the identity at time zero, and their rates of
change there are `-(i H₁)` and `-(i H₂)`, entry by entry, with `H₁` and `H₂` Hermitian. Then
`H₂ = H₁ + a • 1` for a real number `a`. Adding `a` to the Hamiltonian adds `a` to every
energy and changes no prediction. So the Hamiltonian that `schrodinger_up_to_phase` gives
is fixed by the physical changes up to this one real constant. -/
theorem phase_choice_shifts_energy (W₁ W₂ : ℝ → Matrix (Fin N) (Fin N) ℂ) (χ : ℝ → ℂ)
    (hW : ∀ t, W₂ t = χ t • W₁ t) (h₁ : W₁ 0 = 1) (h₂ : W₂ 0 = 1)
    (H₁ H₂ : Matrix (Fin N) (Fin N) ℂ) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hd₁ : ∀ i j, HasDerivAt (fun s => W₁ s i j) (-(Complex.I • H₁) i j) 0)
    (hd₂ : ∀ i j, HasDerivAt (fun s => W₂ s i j) (-(Complex.I • H₂) i j) 0) :
    ∃ a : ℝ, H₂ = H₁ + (a : ℂ) • 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, Subsingleton.elim _ _⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have hW' : ∀ s i j, W₂ s i j = χ s * W₁ s i j := fun s i j => by
    rw [hW s, Matrix.smul_apply, smul_eq_mul]
  have hden : W₁ 0 i₀ i₀ = 1 := by
    rw [h₁]
    exact Matrix.one_apply_eq i₀
  have hnum : W₂ 0 i₀ i₀ = 1 := by
    rw [h₂]
    exact Matrix.one_apply_eq i₀
  have hχ0 : χ 0 = 1 := by
    have h := hW' 0 i₀ i₀
    rw [hden, hnum, mul_one] at h
    exact h.symm
  -- the ratio `χ` has a rate of change at time zero: near zero it is a quotient of two entries
  obtain ⟨c, hc⟩ : ∃ c, c = -(Complex.I • H₂) i₀ i₀ - -(Complex.I • H₁) i₀ i₀ := ⟨_, rfl⟩
  have hden' : W₁ 0 i₀ i₀ ≠ 0 := by
    rw [hden]
    exact one_ne_zero
  have hχd : HasDerivAt χ c 0 := by
    have hq := (hd₂ i₀ i₀).div (hd₁ i₀ i₀) hden'
    rw [hden, hnum, one_pow, div_one, mul_one, one_mul, ← hc] at hq
    have hev : ∀ᶠ s in nhds (0 : ℝ), W₁ s i₀ i₀ ≠ 0 :=
      (hd₁ i₀ i₀).continuousAt.eventually_ne hden'
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    show χ s = W₂ s i₀ i₀ / W₁ s i₀ i₀
    rw [hW' s i₀ i₀, mul_div_assoc, div_self hs, mul_one]
  -- so the two rates of change differ by `c` times the identity
  have hD : -(Complex.I • H₂) = c • (1 : Matrix (Fin N) (Fin N) ℂ) + -(Complex.I • H₁) := by
    ext i j
    have h := (hχd.mul (hd₁ i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hW' s i j)
    rw [h₁, hχ0, one_mul] at h
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hd₂ i j).unique h
  have hI : ∀ H : Matrix (Fin N) (Fin N) ℂ, Complex.I • -(Complex.I • H) = H := by
    intro H
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hHb : H₂ = H₁ + (Complex.I * c) • 1 := by
    rw [← hI H₂, hD, smul_add, hI H₁, smul_smul, add_comm]
  -- both Hamiltonians are Hermitian, so the constant is real
  have hstar : star (Complex.I * c) = Complex.I * c := by
    have h := congrArg Matrix.conjTranspose hHb
    rw [hH₂.eq, Matrix.conjTranspose_add, hH₁.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one] at h
    have h' := congrArg (fun M => M i₀ i₀) (add_left_cancel (hHb.symm.trans h))
    simpa using h'.symm
  refine ⟨(Complex.I * c).re, ?_⟩
  rw [Complex.conj_eq_iff_re.mp hstar]
  exact hHb

/-! ## Part 4. The evolution is an exponential -/

section Exponential

open scoped Matrix.Norms.L2Operator

/-- **A constant rate gives an exponential.** If a family of `N × N` matrices `W t` starts at
the identity and changes at the rate `X * W t` at every time, then `W t = exp (t X)`. The
product `exp (-u X) * W u` has rate of change zero, so it keeps its value `1` from time zero.
The rate of change is taken in the operator norm on matrices. -/
theorem eq_exp_of_hasDerivAt (W : ℝ → Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) ℂ)
    (h0 : W 0 = 1) (hd : ∀ t, HasDerivAt W (X * W t) t) (t : ℝ) :
    W t = NormedSpace.exp (t • X) := by
  -- `exp (-u X) * W u` has rate of change zero
  have hF : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-X)) * W u) 0 u := by
    intro u
    refine ((hasDerivAt_exp_smul_const (-X) u).mul (hd u)).congr_deriv ?_
    simp only [mul_assoc, neg_mul, mul_neg, neg_add_cancel]
  have hconst : ∀ u : ℝ, NormedSpace.exp (u • (-X)) * W u = 1 := by
    intro u
    rw [is_const_of_deriv_eq_zero (fun v => (hF v).differentiableAt) (fun v => (hF v).deriv)
      u 0, zero_smul, NormedSpace.exp_zero, one_mul, h0]
  -- and `exp (t X)` undoes `exp (-t X)`
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℂ _
  have hinv : NormedSpace.exp (t • X) * NormedSpace.exp (t • (-X)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute
      (((Commute.refl X).neg_right.smul_left t).smul_right t), ← smul_add, add_neg_cancel,
      smul_zero, NormedSpace.exp_zero]
  calc W t = NormedSpace.exp (t • X) * (NormedSpace.exp (t • (-X)) * W t) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = NormedSpace.exp (t • X) := by rw [hconst t, mul_one]

/-- **Every continuous evolution is an exponential, up to phases.** This is Stone's theorem
for `N` levels, together with Bargmann's removal of phases. Let `U t` be a unitary `N × N`
matrix for each time `t`, with every entry continuous in `t`, that obeys the group law up to
a phase. Then there are a continuous phase `φ t` of length one and a Hermitian matrix `H`
with `φ t • U t = exp (-(i t H))` at every time `t`. So, up to phases that do not change any
state, every such evolution is `exp (-(i t H))`. -/
theorem evolution_is_exponential (U : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hunit : ∀ t, (U t)ᴴ * U t = 1) (hcont : ∀ i j, Continuous fun t => U t i j)
    (hproj : ∀ s t, EqUpToPhase (U (s + t)) (U s * U t)) :
    ∃ (φ : ℝ → ℂ) (H : Matrix (Fin N) (Fin N) ℂ), Continuous φ ∧ (∀ t, ‖φ t‖ = 1) ∧
      H.IsHermitian ∧ ∀ t, φ t • U t = NormedSpace.exp (t • (-(Complex.I • H))) := by
  obtain ⟨φ, hφc, hφn, hlaw⟩ := bargmann_lift U hunit hcont hproj
  have hWunit : ∀ t, star (φ t • U t) * (φ t • U t) = 1 :=
    fun t => unitary_smul (hunit t) (hφn t)
  have hWc : Continuous fun t => φ t • U t := hφc.smul (continuous_matrix hcont)
  obtain ⟨H, hH, hd⟩ :=
    Continuity.schrodinger_from_continuity (fun t => φ t • U t) hlaw hWunit hWc
  -- the rephased family starts at the identity
  have hW0 : φ 0 • U 0 = 1 := by
    have h1 := hlaw 0 0
    rw [add_zero] at h1
    calc φ 0 • U 0 = star (φ 0 • U 0) * (φ 0 • U 0) * (φ 0 • U 0) := by
          rw [hWunit 0, one_mul]
      _ = star (φ 0 • U 0) * ((φ 0 • U 0) * (φ 0 • U 0)) := by rw [mul_assoc]
      _ = star (φ 0 • U 0) * (φ 0 • U 0) := by rw [← h1]
      _ = 1 := hWunit 0
  exact ⟨φ, H, hφc, hφn, hH, eq_exp_of_hasDerivAt (fun t => φ t • U t) _ hW0 hd⟩

end Exponential

/-! ## Part 5. One bit -/

/-- Every entry of the turn `Qubit.U θ` is a continuous function of the angle `θ`. -/
theorem qubit_turn_continuous (i j : Fin 2) : Continuous fun θ => Qubit.U θ i j := by
  fin_cases i <;> fin_cases j <;> simp [Qubit.U] <;> fun_prop

/-- **One bit: the turns obey the Schrödinger equation.** The turns `Qubit.U θ` of the ball
about the z axis compose like time (`Qubit.U_add`), are unitary (`Qubit.U_unitary`) and are
continuous. So `Continuity.schrodinger_for_matrices` applies to them and gives a Hermitian
Hamiltonian. -/
theorem qubit_schrodinger : ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧
    ∀ t i j, HasDerivAt (fun s => Qubit.U s i j) ((-(Complex.I • H) * Qubit.U t) i j) t :=
  Continuity.schrodinger_for_matrices Qubit.U Qubit.U_add Qubit.U_unitary qubit_turn_continuous

/-- The rate of change at angle zero of the phase `exp (i a θ)`. -/
lemma hasDerivAt_exp_mul_I (a : ℂ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (a * θ * Complex.I)) (a * Complex.I) 0 := by
  have h : HasDerivAt (fun θ : ℝ => a * (θ : ℂ) * Complex.I) (a * 1 * Complex.I) 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul a).mul_const Complex.I
  simpa using h.cexp

/-- Two 2×2 matrices are equal when their four entries are equal. -/
lemma ext2 {A B : Matrix (Fin 2) (Fin 2) ℂ} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

/-- **The Hamiltonian of the turns is `σz / 2`.** If `H` gives the rates of change of the
turns `Qubit.U` at angle zero, as the Schrödinger equation says, then `H` is half of `σz`.
So the Hamiltonian is fixed, and it is the one of spin one half. -/
theorem qubit_hamiltonian_eq (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ i j, HasDerivAt (fun s => Qubit.U s i j) ((-(Complex.I • H) * Qubit.U 0) i j) 0) :
    H = (1 / 2 : ℂ) • Qubit.σz := by
  -- each entry of `H` is `i` times the rate of change of that entry of the turn
  have hH : ∀ i j (v : ℂ), HasDerivAt (fun s => Qubit.U s i j) v 0 → H i j = Complex.I * v := by
    intro i j v hv
    have h := (hd i j).unique hv
    rw [Qubit.U_zero, Matrix.mul_one, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h
    linear_combination Complex.I * h + H i j * Complex.I_sq
  have d00 : HasDerivAt (fun s => Qubit.U s 0 0) ((-1 / 2 : ℂ) * Complex.I) 0 := by
    have e : (fun s : ℝ => Qubit.U s 0 0)
        = fun θ : ℝ => Complex.exp ((-1 / 2 : ℂ) * θ * Complex.I) := by
      funext θ
      have h : Qubit.U θ 0 0 = Complex.exp (-(θ / 2) * Complex.I) := rfl
      rw [h]
      ring_nf
    rw [e]
    exact hasDerivAt_exp_mul_I _
  have d11 : HasDerivAt (fun s => Qubit.U s 1 1) ((1 / 2 : ℂ) * Complex.I) 0 := by
    have e : (fun s : ℝ => Qubit.U s 1 1)
        = fun θ : ℝ => Complex.exp ((1 / 2 : ℂ) * θ * Complex.I) := by
      funext θ
      have h : Qubit.U θ 1 1 = Complex.exp ((θ / 2) * Complex.I) := rfl
      rw [h]
      ring_nf
    rw [e]
    exact hasDerivAt_exp_mul_I _
  have d01 : HasDerivAt (fun s => Qubit.U s 0 1) 0 0 := by
    have e : (fun s : ℝ => Qubit.U s 0 1) = fun _ => 0 := by
      funext θ
      simp [Qubit.U]
    rw [e]
    exact hasDerivAt_const _ _
  have d10 : HasDerivAt (fun s => Qubit.U s 1 0) 0 0 := by
    have e : (fun s : ℝ => Qubit.U s 1 0) = fun _ => 0 := by
      funext θ
      simp [Qubit.U]
    rw [e]
    exact hasDerivAt_const _ _
  have s00 : ((1 / 2 : ℂ) • Qubit.σz) 0 0 = 1 / 2 := by simp [Qubit.σz]
  have s01 : ((1 / 2 : ℂ) • Qubit.σz) 0 1 = 0 := by simp [Qubit.σz]
  have s10 : ((1 / 2 : ℂ) • Qubit.σz) 1 0 = 0 := by simp [Qubit.σz]
  have s11 : ((1 / 2 : ℂ) • Qubit.σz) 1 1 = -(1 / 2) := by simp [Qubit.σz]
  apply ext2
  · rw [hH 0 0 _ d00, s00]
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · rw [hH 0 1 _ d01, s01, mul_zero]
  · rw [hH 1 0 _ d10, s10, mul_zero]
  · rw [hH 1 1 _ d11, s11]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-- **One bit: the turns obey the Schrödinger equation with `H = σz / 2`.** Combining
`qubit_schrodinger` with `qubit_hamiltonian_eq`: the rate of change of the turn `Qubit.U t`
is `-(i σz / 2) * Qubit.U t` at every angle `t`. -/
theorem qubit_turns_obey_schrodinger (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => Qubit.U s i j)
      ((-(Complex.I • ((1 / 2 : ℂ) • Qubit.σz)) * Qubit.U t) i j) t := by
  obtain ⟨H, -, hd⟩ := qubit_schrodinger
  rw [← qubit_hamiltonian_eq H fun i j => hd 0 i j]
  exact hd t i j

end FromAxioms.Evolution
