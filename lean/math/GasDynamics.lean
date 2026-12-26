import Mathlib
import math.Irreducible

/-!
# Null translation flow on an expanding three-torus
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

/-- The last two real momentum coordinates are grouped as a plane. -/
abbrev Momentum := ℝ × ℂ
abbrev Circle₁ := AddCircle (1 : ℝ)
abbrev Position := Circle₁ × Circle₁ × Circle₁
abbrev Phase := Position × Momentum

def scale (t : ℝ) := 1 + t

theorem expanding : StrictMono scale := fun _ _ h => add_lt_add_right h 1

def energy (p : Momentum) : ℝ := √(p.1^2 + ‖p.2‖^2)

@[fun_prop] theorem energy_continuous : Continuous energy := by unfold energy; fun_prop

theorem energy_nonneg (p : Momentum) : 0 ≤ energy p := sqrt_nonneg _

theorem energy_sq (p : Momentum) : energy p ^ 2 = p.1^2 + ‖p.2‖^2 :=
  sq_sqrt (by positivity)

def shell : Set Momentum := energy ⁻¹' Icc 1 2

theorem shell_measurable : MeasurableSet shell := measurableSet_Icc.preimage energy_continuous.measurable

theorem energy_pos {p : Momentum} (hp : p ∈ shell) : 0 < energy p :=
  zero_lt_one.trans_le hp.1

/-- Future null covectors for the inverse metric with scale factor 1+t. -/
def nullForm (t e : ℝ) (p : Momentum) : ℝ :=
  (-e^2 + p.1^2 + ‖p.2‖^2) / scale t ^ 2

theorem mass_shell {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (p : Momentum) :
    nullForm t e p = 0 ↔ e = energy p := by
  have ha : 0 < scale t := by unfold scale; positivity
  unfold nullForm
  rw [div_eq_zero_iff, or_iff_left (by positivity : scale t ^ 2 ≠ 0)]
  constructor
  · intro h
    nlinarith [energy_sq p, energy_nonneg p]
  · rintro rfl
    linarith [energy_sq p]

def velocity (p : Momentum) : Momentum :=
  (p.1 / energy p, (energy p)⁻¹ • p.2)

@[fun_prop] theorem measurable_velocity : Measurable velocity := by unfold velocity; fun_prop

theorem unit_speed {p : Momentum} (hp : p ∈ shell) : energy (velocity p) = 1 := by
  have h := energy_pos hp
  have e : energy (velocity p) ^ 2 = 1 := by
    rw [energy_sq]
    simp only [velocity, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h]
    field_simp
    nlinarith [energy_sq p]
  nlinarith [energy_nonneg (velocity p)]

def dot (p q : Momentum) : ℝ := p.1*q.1 + p.2.re*q.2.re + p.2.im*q.2.im

/-- Hamilton's first equation in every cotangent direction. -/
theorem energy_derivative {p : Momentum} (hp : p ∈ shell) (q : Momentum) :
    HasDerivAt (fun s : ℝ => energy (p + s • q)) (dot (velocity p) q) 0 := by
  have hd (a b : ℝ) : HasDerivAt (fun s : ℝ => (a+s*b)^2) (2*a*b) 0 := by
    simpa [mul_assoc, Pi.pow_def] using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).pow 2
  have e (p : Momentum) : energy p = √(p.1^2+(p.2.re^2+p.2.im^2)) := by
    rw [energy, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have h := energy_pos hp
  have h' : 0 < p.1^2+(p.2.re^2+p.2.im^2) := by
    rw [e] at h
    exact sqrt_pos.mp h
  have D := ((hd p.1 q.1).add ((hd p.2.re q.2.re).add (hd p.2.im q.2.im))).sqrt (by simpa using h'.ne')
  simp only [e, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  convert! D using 1
  simp only [Pi.add_apply, zero_mul, add_zero, dot, velocity, Complex.smul_re, Complex.smul_im, smul_eq_mul, ← e]
  field_simp
  ring
/-- The lifted straight line is reduced modulo the lattice in each coordinate. -/
def displacement (t : ℝ) (p : Momentum) : Position :=
  (↑(t*(velocity p).1), ↑(t*(velocity p).2.re), ↑(t*(velocity p).2.im))

def flow (t : ℝ) (z : Phase) : Phase := (z.1 + displacement t z.2, z.2)

@[fun_prop] theorem measurable_displacement (t : ℝ) : Measurable (displacement t) := by
  have m : Measurable ((↑) : ℝ → Circle₁) := AddCircle.measurable_mk'
  unfold displacement
  exact (m.comp (by fun_prop)).prodMk ((m.comp (by fun_prop)).prodMk (m.comp (by fun_prop)))

set_option synthInstance.maxSize 256 in
@[fun_prop] theorem measurable_flow (t : ℝ) : Measurable (flow t) := by
  exact (measurable_fst.add ((measurable_displacement t).comp measurable_snd)).prodMk measurable_snd

@[simp] theorem flow_zero (z : Phase) : flow 0 z = z := by
  simp [flow, displacement, Prod.ext_iff]

theorem flow_add (s t : ℝ) (z : Phase) : flow (s+t) z = flow s (flow t z) := by
  simp only [flow, displacement, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    add_mul, AddCircle.coe_add]
  simp [add_comm, add_left_comm]

theorem shell_invariant (t : ℝ) (z : Phase) : (flow t z).2 ∈ shell ↔ z.2 ∈ shell := Iff.rfl

theorem hamilton (z : Phase) (t : ℝ) (hz : z.2 ∈ shell) (q : Momentum) :
    HasDerivAt (fun s : ℝ => dot (s • velocity z.2) q) (dot (velocity z.2) q) t ∧
    HasDerivAt (fun s : ℝ => energy (z.2 + s • q)) (dot (velocity z.2) q) 0 ∧
    HasDerivAt (fun s : ℝ => (flow s z).2) 0 t := by
  refine ⟨?_, energy_derivative hz q, hasDerivAt_const _ _⟩
  have he (s : ℝ) : dot (s • velocity z.2) q = s * dot (velocity z.2) q := by
    simp [dot, mul_add, mul_assoc]
  simp_rw [he]
  simpa using (hasDerivAt_id' t).mul_const (dot (velocity z.2) q)


end
end Theory.TestGas
