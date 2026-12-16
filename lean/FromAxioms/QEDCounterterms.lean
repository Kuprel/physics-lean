import FromAxioms.QEDRadial

/-!
# Zero-momentum subtraction in Feynman gauge

Write the corrections to the Euclidean inverse propagators as
i slash(p) A + B and (q² δ − q q) Π. Set A, B and Π to zero at
vanishing external invariant after adding local counterterms.
The mass counterterm is the change of the mass parameter itself,
so the constant term of the inverse propagator also includes m δZ₂.
For charge use the compatible vertex prescription δZ₁ = δZ₂.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology
open QEDScattering (SpinMatrix Four)
open Complex (I)
open Matrix (trace)

def kineticPart (e m R s : ℝ) :=
  loopFactor e * ∫ x in (0:ℝ)..1, 2*(1-x)*openLog (fermionD (m^2) s x) R

def scalarPart (e m R s : ℝ) :=
  loopFactor e * ∫ x in (0:ℝ)..1, 4*m*openLog (fermionD (m^2) s x) R

theorem weight1 : (∫ x in (0:ℝ)..1, 2*(1-x)) = 1 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (g := fun x => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const]
  norm_num

theorem weight2 : (∫ x in (0:ℝ)..1, 8*u x) = 4/3 := by
  have hu (x : ℝ) : u x = x-x^2 := by unfold u; ring
  simp only [hu]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun x => x) (g := fun x => x^2)
      (continuous_id.intervalIntegrable _ _)
      ((continuous_id.pow 2).intervalIntegrable _ _),integral_id,integral_pow]
  norm_num

theorem zero_values (e m R : ℝ) :
    kineticPart e m R 0 = loopFactor e * openLog (m^2) R ∧
    scalarPart e m R 0 = loopFactor e * (4*m*openLog (m^2) R) ∧
    photon e (m^2) R 0 = loopFactor e * (4/3*pvLog (m^2) R) := by
  simp only [kineticPart,scalarPart,photon,fermionD,photonD,mul_zero,add_zero]
  rw [intervalIntegral.integral_mul_const,weight1,intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const,weight2]
  simp

structure Local where
  z₂ : ℝ
  mass : ℝ
  z₃ : ℝ
  charge : ℝ

def conditions (e m R : ℝ) (c : Local) : Prop :=
  kineticPart e m R 0 + c.z₂ = 0 ∧
  scalarPart e m R 0 + m*c.z₂ + c.mass = 0 ∧
  photon e (m^2) R 0 + c.z₃ = 0 ∧
  c.charge + e*(c.z₂ + c.z₃/2) = e*c.z₂

def counterterms (e m R : ℝ) : Local where
  z₂ := -loopFactor e * openLog (m^2) R
  mass := -3*m*loopFactor e * openLog (m^2) R
  z₃ := -(4/3)*loopFactor e * pvLog (m^2) R
  charge := (2/3)*e*loopFactor e * pvLog (m^2) R

theorem unique (e m R : ℝ) (c : Local) :
    conditions e m R c ↔ c = counterterms e m R := by
  obtain ⟨h₁,h₂,h₃⟩ := zero_values e m R
  rw [conditions,h₁,h₂,h₃]
  constructor
  · rintro ⟨ha,hb,hp,he⟩
    cases c
    simp only [counterterms,Local.mk.injEq] at *
    exact ⟨by linear_combination ha, by linear_combination hb - m*ha,
      by linear_combination hp, by linear_combination he - e/2*hp⟩
  · rintro rfl
    simp only [counterterms]
    exact ⟨by ring,by ring,by ring,by ring⟩


end
end FromAxioms.QEDLoop
