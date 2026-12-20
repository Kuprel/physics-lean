import math.ConicalGauss
import math.ConicalEnergy
import math.ThermalGravity

/-!
# Fixing the scale without using an entropy

Match the empty circle state to the member whose lifted time and
circle directions have the global AdS metric. Brown–York energy and
electric flux are the two gravity readouts. We identify these with
the time and angular generators of the circle. This matching rule
is a choice of dictionary between systems.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real
open AdSVacuumEnergy (norm22 tangent)
open ThermalCircle (zero_modes plus minus empty)

def Ground (L m e : ℝ) : Prop :=
  ∀ u ω, interval L m e 1 (π/2) u 0 0 0 + (ω+potential e 1*u)^2 =
    norm22 (tangent L 0 1 0 u 0 ω)

def Match (L G E F m e : ℝ) : Prop :=
  mass L G m e = (E+F)/L ∧ charge L G m e 1 = E-F

def Calibrated (n : ℕ) (L G : ℝ) : Prop :=
  ∃ m e, Ground L m e ∧ Match L G (plus n (empty n)) (minus n (empty n)) m e

def newton (n : ℕ) (L : ℝ) := 6*L*sectionScale L/n
def massDatum (n : ℕ) (E F : ℝ) := 24*(E+F)/n
def fluxDatum (n : ℕ) (L E F : ℝ) := 12*L*(E-F)/n

variable {L G E F m e : ℝ} {n : ℕ}

theorem ground_iff (hL : 0 < L) : Ground L m e ↔ m = -1 ∧ e = 0 := by
  unfold Ground
  simp_rw [line,AdSVacuumEnergy.induced hL]
  constructor
  · intro h
    have a := h 1 0
    have b := h 1 1
    simp [lapse,profile,potential] at a b
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩ u ω
  simp [lapse,profile,potential]
  ring

theorem newton_pos (hn : 0 < n) (hL : 0 < L) : 0 < newton n L := by
  have := positive_scale hL
  unfold newton
  positivity

theorem calibration (hn : 0 < n) (hL : 0 < L) (hG : 0 < G) :
    Calibrated n L G ↔ G = newton n L := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have t : Calibrated n L G ↔ Match L G (plus n (empty n)) (minus n (empty n)) (-1) 0 := by
    refine ⟨?_,fun a => ⟨-1,0,(ground_iff hL).mpr ⟨rfl,rfl⟩,a⟩⟩
    rintro ⟨m,e,h,a⟩
    obtain ⟨rfl,rfl⟩ := (ground_iff hL).mp h
    exact a
  rw [t,(zero_modes n).1,(zero_modes n).2,Match,mass_eq hL,gauss hL one_pos,newton]
  constructor
  · intro a
    have z := a.1
    field_simp at z ⊢
    linarith
  intro a
  constructor
  · field_simp at a ⊢
    linarith
  simp

theorem calibrated (hn : 0 < n) (hL : 0 < L) : Calibrated n L (newton n L) :=
  (calibration hn hL (newton_pos hn hL)).mpr rfl

theorem matching (hn : 0 < n) (hL : 0 < L) :
    Match L (newton n L) E F m e ↔ m = massDatum n E F ∧ e = fluxDatum n L E F := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have := positive_scale hL
  rw [Match,mass_eq hL,gauss hL one_pos,newton,massDatum,fluxDatum]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> field_simp at a b ⊢ <;> linarith

/-- The geometric calibrations obtained by the two routes also obey
the ordinary volume factors of a unit reference circle and a sphere
of radius L/2. -/
theorem reduction (hn : 0 < n) (hL : 0 < L) :
    newton n L = 2*sectionScale L*ThermalCircle.newton n L ∧
    ∃! G₅ : ℝ, 0 < G₅ ∧
      G₅/Schwarzschild.sphereArea (L/2) = ThermalCircle.newton n L ∧
      G₅/(2*π) = newton n L := by
  have a : newton n L = 2*sectionScale L*ThermalCircle.newton n L := by
    unfold newton ThermalCircle.newton
    ring
  have := newton_pos hn hL
  refine ⟨a,2*π*newton n L,⟨by positivity,?_,mul_div_cancel_left₀ _ (by positivity)⟩,?_⟩
  · rw [a,Schwarzschild.sphere_area,sectionScale]
    field_simp
    ring
  intro y hy
  exact ((div_eq_iff (by positivity : 2*π ≠ 0)).mp hy.2.2).trans (mul_comm _ _)

end
end Theory.ThermalSphere
