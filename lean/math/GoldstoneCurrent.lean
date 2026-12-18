import math.MixedSpectrum

/-!
# The conserved vector and scalar mixed spectrum

Smear each current component with the same test. In the spectral
representation of the scalar excitation, Lorentz covariance requires
the four mixed densities to be fixed by the infinitesimal little group.
No parametrization of a longitudinal density or pole is assumed.
-/
namespace Theory.Goldstone
open IsolatedMass (Event square)
open MixedSpectrum MeasureTheory TranslationSpectrum
noncomputable section

abbrev C := Fin 4 → ℂ
def lift (p : Event) : C := fun i => p i

/-- Three infinitesimal boosts and the three spatial rotations. -/
def lorentz (a b c d e f : ℝ) (v : C) : C :=
  ![a*v 1+b*v 2+c*v 3, a*v 0+d*v 2+e*v 3,
    b*v 0-d*v 1+f*v 3, c*v 0-e*v 1-f*v 2]

def Covariant (p : Event) (v : C) : Prop :=
  ∀ a b c d e f : ℝ, lorentz a b c d e f (lift p) = 0 → lorentz a b c d e f v = 0

def contract (p : Event) (v : C) :=
  (p 0:ℂ)*v 0 - (p 1:ℂ)*v 1 - (p 2:ℂ)*v 2 - (p 3:ℂ)*v 3

def shell := {p : Event | 0 < p 0 ∧ square p = 0}

theorem measurable_shell : MeasurableSet shell :=
  (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (IsolatedMass.measurable (measurableSet_singleton 0))

theorem longitudinal {p : Event} {v : C} (h : Covariant p v) :
    (p 0:ℂ)*v 1 = (p 1:ℂ)*v 0 ∧ (p 0:ℂ)*v 2 = (p 2:ℂ)*v 0 ∧
      (p 0:ℂ)*v 3 = (p 3:ℂ)*v 0 := by
  have h12 := h (p 2) (-p 1) 0 (-p 0) 0 0 (by
    ext i; fin_cases i <;> simp [lorentz,lift] <;> ring)
  have h13 := h (p 3) 0 (-p 1) 0 (-p 0) 0 (by
    ext i; fin_cases i <;> simp [lorentz,lift] <;> ring)
  have a := congrFun h12 2
  have b := congrFun h12 1
  have c := congrFun h13 1
  simp [lorentz] at a b c
  exact ⟨by linear_combination a,by linear_combination -b,by linear_combination -c⟩

theorem null {p : Event} {v : C} (hp : 0 ≤ p 0) (h : Covariant p v)
    (hd : contract p v = 0) (hv : v 0 ≠ 0) : p ∈ shell := by
  obtain ⟨h1,h2,h3⟩ := longitudinal h
  have ht : 0 < p 0 := by
    apply lt_of_le_of_ne hp
    intro hz
    rw [← hz,Complex.ofReal_zero,zero_mul] at h1 h2 h3
    have a : p 1 = 0 := Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h1.symm).resolve_right hv)
    have b : p 2 = 0 := Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h2.symm).resolve_right hv)
    have c : p 3 = 0 := Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h3.symm).resolve_right hv)
    have e := h 1 0 0 0 0 0 (by
      ext i; fin_cases i <;> simp [lorentz,lift,← hz,a,b,c])
    exact hv (by simpa [lorentz] using congrFun e 1)
  refine ⟨ht,Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hv)⟩
  unfold square SpinStatistics.interval
  unfold contract at hd
  push_cast
  linear_combination (p 0:ℂ)*hd + (p 1:ℂ)*h1 + (p 2:ℂ)*h2 + (p 3:ℂ)*h3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : Data Event H) (x : H)

/-- Translation derivatives of smeared currents. The minus signs account
for spatial momenta in the translation pairing. -/
def Conserved (J : Fin 4 → H) : Prop :=
  ∃ y : Fin 4 → H,
    (∀ i, HasDerivAt (fun t : ℝ => D.T (t • coord i) (J i)) (y i) 0) ∧
      y 0 - y 1 - y 2 - y 3 = 0

def current (J : Fin 4 → H) (p : Event) : C := fun i => channel D x (J i) p

theorem transverse {J : Fin 4 → H} (h : Conserved D J) :
    ∀ᵐ p ∂D.μ x, contract p (current D x J p) = 0 := by
  obtain ⟨y,hy,e⟩ := h
  let Y := fun i => channel D x (y i)
  have k : Y 0 - Y 1 - Y 2 - Y 3 = 0 := by
    simp only [Y,← map_sub,e,map_zero]
  have a := Lp.eq_zero_iff_ae_eq_zero.mp k
  filter_upwards [a,Lp.coeFn_sub (Y 0 - Y 1 - Y 2) (Y 3),
    Lp.coeFn_sub (Y 0 - Y 1) (Y 2),Lp.coeFn_sub (Y 0) (Y 1),
    ae_all_iff.mpr (fun i => translation D x i (hy i))] with p hz h3 h2 h1 d
  rw [h3,Pi.sub_apply,h2,Pi.sub_apply,h1,Pi.sub_apply,Pi.zero_apply] at hz
  simp only [Y,d] at hz
  apply mul_left_cancel₀ Complex.I_ne_zero
  simp only [mul_zero,contract,current,mul_sub,← mul_assoc]
  exact hz

end
end Theory.Goldstone
