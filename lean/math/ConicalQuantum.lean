import math.ConicalCalibration
import math.ThermalEmergence

/-!
# Recovering the four-dimensional line element from circle transports

Start with the two matrix flows driven by stress readings of actual
occupied modes. Add a round two-sphere and measure the matrix velocity
of a path. The remaining circle velocity is free. The minimum determines
the reduced metric. Its location determines the electric potential.
The normalization by the circle radius is the Einstein-frame convention.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real AdSGlobal
open ThermalCircle
open scoped Matrix.Norms.Operator

/-- A path tangent in dimensionless time, logarithmic radius and
circle angle. -/
def affine (y v : ℝ) (s : ℝ) := y + s*v

def reading (L : ℝ) (A B : ℝ → SL) (t r x θ u w i j ω : ℝ) :=
  Frame.interval L Frame.measurement A B BTZQuotient.base
    (affine t (u/L)) (affine (log (r/L)) (w/r)) (affine x ω) 0 +
    sectionScale L * (i^2+sin θ^2*j^2)

def Flows {m d l : ℕ} (L : ℝ) (v : System m) (α : Fin d) (β : Fin l) (A B : ℝ → SL) :=
  Frame.Develops L (ThermalCircle.newton (m+1) L) (Wave.offsets v).1 (Wave.offsets v).2
    (Wave.basis α) (Wave.basis β) A B

variable {m d l : ℕ} {L r : ℝ} {v : System m} {α : Fin d} {β : Fin l}
variable {A B : ℝ → SL}

theorem develop (L : ℝ) (v : System m) (α : Fin d) (β : Fin l) :
    ∃! pair : (ℝ → SL) × (ℝ → SL), Flows L v α β pair.1 pair.2 :=
  Frame.exists_unique _ _ _ _ _ _

theorem affine_derivative (y v : ℝ) : HasDerivAt (affine y v) v 0 := by
  unfold affine
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add y

theorem normalization (n : ℕ) (hL : 0 < L) :
    4*ThermalCircle.newton n L/L = 12/(n:ℝ) := by
  unfold ThermalCircle.newton
  field_simp
  ring

theorem expansion_rule (n : ℕ) (hL : 0 < L) (hr : 0 < r) (E F θ u w i j ω : ℝ) :
    L^2*BTZQuotient.line (12/n*F) (12/n*E) (r/L) (u/L) (r/L*(w/r)) ω +
        sectionScale L*(i^2+sin θ^2*j^2) =
      interval L (massDatum n E F) (fluxDatum n L E F) r θ u w i j/r +
      r^2*(ω+potential (fluxDatum n L E F) r*u)^2 := by
  rw [line,BTZQuotient.line,lapse,profile,massDatum,fluxDatum,potential]
  field_simp
  ring

theorem Flows.square (h : Flows L v α β A B) (hL : 0 < L) (hr : 0 < r)
    (t x θ u w i j ω : ℝ) :
    let E := plus (m+1) (Wave.active v α.val β.val)
    let F := minus (m+1) (Wave.active v α.val β.val)
    reading L A B t r x θ u w i j ω =
      interval L (massDatum (m+1) E F) (fluxDatum (m+1) L E F) r θ u w i j/r +
      r^2*(ω + potential (fluxDatum (m+1) L E F) r*u)^2 := by
  dsimp only
  rw [reading,Frame.reading Frame.exists_measure (Frame.aligned Frame.exists_measure)
    h.1 h.2 L (affine_derivative _ _) (affine_derivative _ _) (affine_derivative _ _),
    Wave.constant,Wave.constant,normalization _ hL,(Wave.active_energy v _ _).1,
    (Wave.active_energy v _ _).2]
  simp only [affine,zero_mul,add_zero,exp_log (div_pos hr hL)]
  exact expansion_rule _ hL hr _ _ _ _ _ _ _ _

theorem Flows.radius (h : Flows L v α β A B) (hL : 0 < L) (hr : 0 < r)
    (t x θ : ℝ) : √(reading L A B t r x θ 0 0 0 0 1) = r := by
  rw [h.square hL hr]
  simp [line,Real.sqrt_sq hr.le]

theorem Flows.minimum (h : Flows L v α β A B) (hL : 0 < L) (hr : 0 < r)
    (t x θ u w i j : ℝ) :
    let E := plus (m+1) (Wave.active v α.val β.val)
    let F := minus (m+1) (Wave.active v α.val β.val)
    let f := reading L A B t r x θ u w i j
    let z := -potential (fluxDatum (m+1) L E F) r*u
    let y := interval L (massDatum (m+1) E F) (fluxDatum (m+1) L E F) r θ u w i j
    IsLeast (Set.range f) (y/r) ∧ (∀ ω, f ω = y/r ↔ ω = z) := by
  intro E F f z y
  have a (ω : ℝ) : f ω = y/r + r^2*(ω-z)^2 := by
    unfold f z y E F
    rw [h.square hL hr,neg_mul,sub_neg_eq_add]
  constructor
  · refine ⟨⟨z,by rw [a z]; ring⟩,?_⟩
    rintro _ ⟨ω,rfl⟩
    rw [a]
    exact le_add_of_nonneg_right (by positivity)
  intro ω
  rw [a,add_eq_left,mul_eq_zero,or_iff_right (by positivity : r^2 ≠ 0),sq_eq_zero_iff,
    sub_eq_zero]

end
end Theory.ThermalSphere
