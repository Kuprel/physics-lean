import FromAxioms.ScalarExchange

/-!
# Uniqueness of the scalar radiation amplitude from the field equations

A candidate consists of four differentiable leg factors and a mediator
field. It need only solve the scalar equations to first order in the
strength of the external wave. Its amplitude is the first variation at
the receiving cubic interaction. No inverse or pole sum is part of the
equations. All such solutions give the same amplitude near the soft limit.
-/
namespace FromAxioms.ScalarExchange
noncomputable section
open Forces QEDScattering TreePoles Emission Filter Topology

/-- The diagonal of the free scalar action. -/
def kinetic (m : ℝ) (p : Four) : ℂ :=
  (TreeResponse.coupled minkowski 0 m p p 0 0 : ℝ)

theorem kinetic_shift (m s t : ℝ) (p q : Four) :
    kinetic m (p + (s*t) • q) = inversePropagator (vec p) (vec q) s m t := by
  rw [inversePropagator, ← shift, Emission.dot]
  simp [kinetic, TreeResponse.coupled]

structure Fields where
  leg : Leg → ℝ → ℂ
  inner : ℝ → ℂ

namespace Fields

def source (W : Fields) (D : Model) (z : ℝ) := D.left * W.leg 0 z * W.leg 2 z
def sink (W : Fields) (D : Model) (z : ℝ) := D.right * W.leg 1 z * W.leg 3 z
def amplitude (W : Fields) (D : Model) := deriv (W.inner * W.sink D) 0

end Fields

namespace Model

def recoil (D : Model) (t : ℝ) := kinetic D.M (D.K + (-1*t) • D.q)
def shiftedLeg (D : Model) (i : Leg) (t : ℝ) :=
  kinetic (D.mass i) (D.p i + (sign i*t) • D.q)

structure Solution (D : Model) (F : Vertex) (t : ℝ) (W : Fields) : Prop where
  initial : ∀ i, W.leg i 0 = 1
  incident : kinetic D.M D.K * W.inner 0 = D.left
  legs : ∀ i, DifferentiableAt ℝ (W.leg i) 0
  field : DifferentiableAt ℝ W.inner 0
  external : ∀ i, HasDerivAt (fun z : ℝ =>
    D.shiftedLeg i t * (W.leg i z - 1) - (z : ℂ) * D.legVertex F i t * W.leg i z) 0 0
  internal : HasDerivAt (fun z : ℝ =>
    D.recoil t * (W.inner z - W.inner 0) - (W.source D z - D.left) -
      (z : ℂ) * D.middleVertex F t * W.inner z) 0 0

variable (D : Model) (F : Vertex) {t : ℝ}

theorem external_ne (h : D.Channel) (ht : t ≠ 0) (i : Leg) : D.external i t ≠ 0 := by
  have k := D.kinematics h
  rw [external, pole k i t]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (by rcases k.sign i with h | h <;> simp [h])) (k.away i)) (Complex.ofReal_ne_zero.mpr ht)

theorem bare : kinetic D.M D.K = D.denom 0 0 := by
  simpa [denom, Q] using kinetic_shift D.M 0 0 D.K D.q

theorem shiftedLeg_eq (i : Leg) (t : ℝ) : D.shiftedLeg i t = D.external i t :=
  kinetic_shift _ _ _ _ _

theorem recoil_eq (t : ℝ) : D.recoil t = D.denom (-1) t := kinetic_shift _ _ _ _ _

theorem perturbation_rate {f : ℝ → ℂ} (hd : DifferentiableAt ℝ f 0) (v : ℂ) :
    HasDerivAt (fun z : ℝ => (z : ℂ) * v * f z) (v * f 0) 0 := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
    zero_mul, add_zero] using!
    (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const v).mul hd.hasDerivAt)


variable {W : Fields}

theorem product_rate {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (hf0 : f 0 = 1) (hg0 : g 0 = 1) (a : ℂ) :
    HasDerivAt (fun z => a * f z * g z) (a * (deriv f 0 + deriv g 0)) 0 := by
  have h := (hf.hasDerivAt.const_mul a).mul hg.hasDerivAt
  simp only [hf0, hg0, mul_one, ← mul_add] at h
  exact h

theorem external_iff (h : D.Channel) (ht : t ≠ 0) (i : Leg)
    (hi : W.leg i 0 = 1) (hd : DifferentiableAt ℝ (W.leg i) 0) :
    HasDerivAt (fun z : ℝ =>
      D.shiftedLeg i t * (W.leg i z - 1) - (z : ℂ) * D.legVertex F i t * W.leg i z) 0 0 ↔
    deriv (W.leg i) 0 = D.legVertex F i t / D.external i t := by
  have hr := ((hd.hasDerivAt.sub_const 1).const_mul (D.shiftedLeg i t)).sub
    (perturbation_rate hd (D.legVertex F i t))
  rw [hi, mul_one, D.shiftedLeg_eq] at hr
  rw [D.shiftedLeg_eq, eq_div_iff (D.external_ne h ht i), mul_comm, ← sub_eq_zero]
  exact ⟨fun hz => hr.unique hz, fun hz => hz ▸ hr⟩

theorem internal_iff (hd : D.denom (-1) t ≠ 0)
    (hi : ∀ i, W.leg i 0 = 1) (hl : ∀ i, DifferentiableAt ℝ (W.leg i) 0)
    (hf : DifferentiableAt ℝ W.inner 0) :
    HasDerivAt (fun z : ℝ =>
      D.recoil t * (W.inner z - W.inner 0) - (W.source D z - D.left) -
        (z : ℂ) * D.middleVertex F t * W.inner z) 0 0 ↔
    deriv W.inner 0 =
      (D.left * (deriv (W.leg 0) 0 + deriv (W.leg 2) 0) +
        D.middleVertex F t * W.inner 0) / D.denom (-1) t := by
  have hs := product_rate (hl 0) (hl 2) (hi 0) (hi 2) D.left
  have hr := (((hf.hasDerivAt.sub_const (W.inner 0)).const_mul (D.recoil t)).sub
    (hs.sub_const D.left)).sub (perturbation_rate hf (D.middleVertex F t))
  rw [D.recoil_eq, sub_sub (D.denom (-1) t * deriv W.inner 0)] at hr
  rw [D.recoil_eq, eq_div_iff hd, mul_comm, ← sub_eq_zero]
  exact ⟨fun hz => hr.unique hz, fun hz => hz ▸ hr⟩


def canonical (t : ℝ) : Fields where
  leg i := D.wave F i t
  inner := D.field F t

theorem canonical_zero (t : ℝ) : (D.canonical F t).inner 0 = D.base := by
  simp [canonical, Model.field, source, wave]

theorem exists_solution (h : D.Channel) (ht : t ≠ 0) (hd : D.denom (-1) t ≠ 0) :
    D.Solution F t (D.canonical F t) := by
  have hi (i) : (D.canonical F t).leg i 0 = 1 := by simp [canonical, wave]
  have hl (i) : DifferentiableAt ℝ ((D.canonical F t).leg i) 0 :=
    (D.wave_rate F t i).differentiableAt
  have hf : DifferentiableAt ℝ (D.canonical F t).inner 0 :=
    (D.field_rate F t).differentiableAt
  refine ⟨hi, ?_, hl, hf, ?_, ?_⟩
  · rw [D.bare, canonical_zero, base, mul_div_cancel₀ _ (D.denom_ne h _)]
  · intro i
    exact (D.external_iff F h ht i (hi i) (hl i)).mpr (D.wave_rate F t i).deriv
  · apply (D.internal_iff F hd hi hl hf).mpr
    rw [canonical_zero]
    simp only [canonical, (D.wave_rate F t _).deriv, (D.field_rate F t).deriv]

/-- Higher-order changes in any of the five fields have no effect. -/
theorem unique (h : D.Channel) (ht : t ≠ 0) (hd : D.denom (-1) t ≠ 0)
    (hw : D.Solution F t W) : W.amplitude D = D.radiation F t := by
  have he (i) := (D.external_iff F h ht i (hw.initial i) (hw.legs i)).mp (hw.external i)
  have hb : W.inner 0 = D.base := by
    rw [base, eq_div_iff (D.denom_ne h _), mul_comm, ← bare]
    exact hw.incident
  have hf := (D.internal_iff F hd hw.initial hw.legs hw.field).mp hw.internal
  have hs := product_rate (hw.legs 1) (hw.legs 3) (hw.initial 1) (hw.initial 3) D.right
  have ha := hw.field.hasDerivAt.mul hs
  have hs₀ : D.sink F t 0 = D.right := by simp [sink, wave]
  unfold Fields.amplitude Fields.sink
  rw [ha.deriv, radiation,
    ((D.field_rate F t).mul (D.sink_rate F t)).deriv, hs₀]
  simp only [hf, he, hw.initial, hb, mul_one, show D.field F t 0 = D.base from D.canonical_zero F t]


/-- The radiation expansion is forced for any first-order solutions
at sufficiently small positive frequencies. There is no continuity
assumption on the choice of the solutions as frequency varies. -/
theorem expansion (h : D.Channel) {j : ℕ} {e : V} (r : Rule j D.q e F)
    {U : ℝ → Fields} (hu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), D.Solution F τ (U τ)) :
    Expansion (fun τ => (U τ).amplitude D) (HigherSpin.soft j D.weights D.P D.Q e * D.hard) := by
  have he : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (U τ).amplitude D = D.radiation F τ := by
    filter_upwards [hu, self_mem_nhdsWithin,
      (D.no_internal_pole h).filter_mono nhdsWithin_le_nhds] with τ hw ht hd
    exact D.unique F h (show 0 < τ from ht).ne' hd hw
  obtain ⟨hl,d,hd⟩ := D.leading F h r
  exact ⟨hl.congr' (he.mono fun _ hτ => congrArg (_ * ·) hτ.symm),
    d, hd.congr' (he.mono fun _ hτ => congrArg (· - _) hτ.symm)⟩

theorem realizable (h : D.Channel) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), D.Solution F τ (D.canonical F τ) := by
  filter_upwards [self_mem_nhdsWithin,
    (D.no_internal_pole h).filter_mono nhdsWithin_le_nhds] with τ ht hd
  exact D.exists_solution F h (show 0 < τ from ht).ne' hd

end Model
end
end FromAxioms.ScalarExchange
