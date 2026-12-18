import math.MajoranaModes
import math.ChargeTests

/-!
# Charge phases of Majorana and Dirac terms
-/
namespace Theory.Majorana
noncomputable section
open Matrix YukawaSpectrum MassRephasing
open scoped ComplexConjugate

open Charges

def phase (q t : ℝ) : ℂ := Complex.exp ((q*t : ℝ) * Complex.I)

theorem phase_unit (q t : ℝ) : ‖phase q t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_square (q t : ℝ) :
    phase q t ^ 2 = Complex.exp ((2*q*t : ℝ)*Complex.I) := by
  rw [phase, sq, ← Complex.exp_add]
  push_cast
  ring_nf

/-- Both entries transform by the same scalar. The spinor contraction
is independent of that scalar and the Majorana flavor form is bilinear. -/
def bilinear (m x y : ℂ) := x * m * y

theorem bilinear_transform (q t : ℝ) (m x y : ℂ) :
    bilinear m (phase q t*x) (phase q t*y) =
      Complex.exp ((2*q*t : ℝ)*Complex.I) * bilinear m x y := by
  rw [← phase_square]
  unfold bilinear
  ring

theorem neutral {q : ℝ} {m : ℂ} (hm : m ≠ 0) :
    (∀ t : ℝ, ∀ x y : ℂ, bilinear m (phase q t*x) (phase q t*y) = bilinear m x y) ↔ q = 0 := by
  constructor
  · intro h
    apply ChargeTests.phase_fixed hm
    intro t
    have e := h t 1 1
    rw [bilinear_transform] at e
    simpa [bilinear] using e
  · rintro rfl
    simp [phase]

/-- The first factor of a Dirac mass term lies in the conjugate representation. -/
def dirac (m x y : ℂ) := star x * m * y

theorem dirac_invariant (q t : ℝ) (m x y : ℂ) :
    dirac m (phase q t*x) (phase q t*y) = dirac m x y := by
  unfold dirac
  rw [star_mul]
  linear_combination (star x * m * y) * MassRephasing.cancel (phase_unit q t)

/-- One explicit family with a right-handed singlet. The neutrino
charge is -1, and an arbitrary nonzero Dirac mass is permitted. -/
theorem charged_dirac (m : ℂ) (hm : m ≠ 0) :
    ∃ u e, Consistent (familyWithNeutrino u e) ∧ neutrino e = -1 ∧
      dirac m 1 1 ≠ 0 ∧ ∀ t : ℝ, ∀ x y : ℂ,
        dirac m (phase (neutrino e) t*x) (phase (neutrino e) t*y) = dirac m x y :=
  ⟨1,-2,charged_deuterium.1,by norm_num [neutrino],by simpa [dirac] using hm,
    fun t x y => dirac_invariant _ t m x y⟩
variable {n : ℕ}

/-- An invariant nonzero self-conjugate eigendirection cannot carry a
nontrivial continuous phase character while remaining self-conjugate. -/
theorem fixed_phase {x : Field n} (hx : x ≠ 0) (hc : conjugate x = x) {q : ℝ}
    (h : ∀ t, conjugate (phase q t • x) = phase q t • x) : q = 0 := by
  refine ChargeTests.phase_fixed (m := 1) one_ne_zero (fun t => ?_)
  have k := antilinear (phase q t) x 0
  have cz : conjugate (0 : Field n) = 0 := by
    ext j
    cases j <;> simp [conjugate]
  rw [add_zero, h, hc, cz, add_zero] at k
  have e : phase q t = star (phase q t) := smul_left_injective ℂ hx k
  rw [mul_one, ← phase_square, sq]
  exact (congrArg (phase q t * ·) e).trans (MassRephasing.cancel (phase_unit q t))

theorem mass_and_charge {M : Mat n} (hm : M.det ≠ 0) (h : Mᵀ = M)
    (hs : Function.Injective (singular M)) :
    ∃ U : Mat n, Uᴴ * U = 1 ∧ Uᵀ * M * U = diagonal (fun i => (singular M i : ℂ)) ∧
      LinearIndependent ℂ (mode U) ∧ ∀ i, 0 < singular M i ∧
        conjugate (mode U i) = mode U i ∧
        doubled M *ᵥ mode U i = (singular M i : ℂ) • mode U i ∧
        ∀ q : ℝ, (∀ t, conjugate (phase q t • mode U i) = phase q t • mode U i) ↔ q = 0 := by
  obtain ⟨U,hu,hd,li,he⟩ := modes hm h hs
  refine ⟨U,hu,hd,li,fun i => ⟨(he i).1,(he i).2.1,(he i).2.2,fun q => ⟨?_,?_⟩⟩⟩
  · exact fixed_phase (li.ne_zero i) (he i).2.1
  · rintro rfl
    simp [phase,fixed]


end
end Theory.Majorana
