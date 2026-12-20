import math.AdSBoundaryModes

/-!
# Separation of a second-order chart operator

One radial variable, one cyclic variable and an inner factor suffice
at each step for both spheres and global AdS. The operator differentiates
functions on the chart. The separation formula is a theorem on products.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal

abbrev Chart (X : Type*) := ℝ × ℝ × X
abbrev Differential (X : Type*) := (X → ℂ) → X → ℂ

structure Coefficients where
  second : ℝ → ℝ
  first : ℝ → ℝ
  cyclic : ℝ → ℝ
  inner : ℝ → ℝ

variable {X : Type*}

def Scales (D : Differential X) : Prop :=
  ∀ (c : ℂ) (u : X → ℂ) (x : X), D (fun y => c * u y) x = c * D u x

def combine (C : Coefficients) (D : Differential X) : Differential (Chart X) :=
  fun u p =>
    C.second p.1 * deriv (deriv (fun s => u (s,p.2))) p.1 +
    C.first p.1 * deriv (fun s => u (s,p.2)) p.1 +
    C.cyclic p.1 * deriv (deriv (fun s => u (p.1,s,p.2.2))) p.2.1 +
    C.inner p.1 * D (fun y => u (p.1,p.2.1,y)) p.2.2

theorem Scales.combine {D : Differential X} (h : Scales D) (C : Coefficients) :
    Scales (KaluzaKlein.combine C D) := by
  intro c u p
  unfold Scales at h
  simp only [KaluzaKlein.combine,deriv_const_mul_field',h]
  ring

def reduce (C : Coefficients) (γ κ : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  C.second x * deriv (deriv f) x + C.first x * deriv f x +
  (C.cyclic x * γ + C.inner x * κ) * f x

def product (f : ℝ → ℝ) (g : ℝ → ℂ) (u : X → ℂ) (q : Chart X) :=
  (f q.1:ℂ) * g q.2.1 * u q.2.2

theorem cast_deriv (f : ℝ → ℝ) :
    deriv (fun y => (f y:ℂ)) = fun y => Complex.ofReal (deriv f y) := by
  funext y
  by_cases h : DifferentiableAt ℝ f y
  · exact h.hasDerivAt.ofReal_comp.deriv
  rw [deriv_zero_of_not_differentiableAt h,Complex.ofReal_zero]
  apply deriv_zero_of_not_differentiableAt
  intro g
  exact h (Complex.reCLM.differentiableAt.comp y g)

theorem separate (C : Coefficients) {D : Differential X} (h : Scales D)
    (f : ℝ → ℝ) {g : ℝ → ℂ} {u : X → ℂ} (p : Chart X) {γ κ : ℝ}
    (hg : deriv (deriv g) p.2.1 = γ * g p.2.1)
    (hu : D u p.2.2 = κ * u p.2.2) :
    combine C D (product f g u) p = product (reduce C γ κ f) g u p := by
  unfold Scales at h
  simp only [combine,product,reduce,deriv_mul_const_field',deriv_const_mul_field',
    cast_deriv,h,hg,hu,Complex.ofReal_add,Complex.ofReal_mul]
  ring

def circle : Differential ℝ := fun f t => -deriv (deriv f) t

theorem circle_scales : Scales circle := by
  intro c u p
  simp only [circle,deriv_const_mul_field',mul_neg]

def turn (m : ℤ) := AdSNormal.phase (-m)

theorem turn_wave (m : ℤ) (t : ℝ) :
    deriv (deriv (turn m)) t = (-((m.natAbs:ℝ)^2):ℝ) * turn m t := by
  have e : (m:ℝ)^2 = (m.natAbs:ℝ)^2 := by rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  rw [turn,phase_wave,Complex.ofReal_neg,neg_sq,← Complex.ofReal_pow,e,Complex.ofReal_neg]

theorem circle_turn (m : ℤ) (t : ℝ) :
    circle (turn m) t = ((m.natAbs:ℝ)^2:ℝ) * turn m t := by
  rw [circle,turn_wave,Complex.ofReal_neg,neg_mul,neg_neg]

end
end Theory.KaluzaKlein
