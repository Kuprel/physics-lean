import FromAxioms.Emission

/-!
# Radiation from a scalar exchange channel

Two incoming scalars 0,1 scatter into 2,3 by exchanging a massive scalar
between cubic interactions (0,2) and (1,3). Freeze the hard momenta in
the stripped amplitude. A wave emitted to the left of the exchanged line
shifts its momentum from K = p₀ − p₂ to K − t q. To the right it leaves K
unchanged. An internal emission sees both propagators.

Compute the amplitude as the first variation in the wave strength z of
the two source products and the intervening scalar solution. This fixes
the external residues and every regular term for this exchange channel.
-/
namespace FromAxioms.ScalarExchange
noncomputable section
open Forces HigherSpin QEDScattering TreePoles Emission Filter Topology

abbrev Leg := Fin 4

structure Model where
  p : Leg → Four
  mass : Leg → ℝ
  charge : Leg → ℝ
  q : Four
  M : ℝ
  G : ℝ
  left : ℂ
  right : ℂ

def sign : Leg → ℝ := ![-1,-1,1,1]
def side (i : Leg) : ℝ := if i = 0 ∨ i = 2 then -1 else 0

namespace Model
variable (D : Model)
def K := D.p 0 - D.p 2
def P (i : Leg) := vec (D.p i)
def Q := vec D.q
def weights (i : Leg) : ℂ := sign i * (D.charge i : ℂ)

def denom (s t : ℝ) : ℂ :=
  inversePropagator (vec D.K) D.Q s D.M t

def external (i : Leg) (t : ℝ) : ℂ :=
  inversePropagator (D.P i) D.Q (sign i) (D.mass i) t

def hard := D.left * D.right / D.denom 0 0

structure Channel : Prop where
  balance : D.p 0 + D.p 1 = D.p 2 + D.p 3
  massive : 0 < D.M
  shell : ∀ i, minkowski (D.p i) (D.p i) = -(D.mass i)^2
  null : minkowski D.q D.q = 0
  away : ∀ i, minkowski (D.p i) D.q ≠ 0
  off : minkowski D.K D.K + D.M^2 ≠ 0

/-- The real scalar propagator in the complex momentum convention. -/
theorem propagator (p q : Four) (s m t : ℝ) :
    (inversePropagator (vec p) (vec q) s m t)⁻¹ =
      (PremiseLinks.propagator minkowski m (p + (s*t) • q) : ℂ) := by
  simp [inversePropagator, ← shift, Emission.dot, PremiseLinks.propagator]

theorem kinematics (h : D.Channel) :
    Kinematics D.P D.Q (fun i => sign i) (fun i => D.mass i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Q, Emission.dot, h.null]
  · intro i; simp [P, Emission.dot, h.shell]
  · intro i; fin_cases i <;> simp [sign]
  · intro i; simpa [P, Q, Emission.dot] using h.away i

theorem denom_zero (s : ℝ) :
    D.denom s 0 = ((minkowski D.K D.K + D.M^2 : ℝ) : ℂ) := by
  simp [denom, inversePropagator, shifted, Emission.dot]

theorem denom_ne (h : D.Channel) (s : ℝ) : D.denom s 0 ≠ 0 := by
  rw [D.denom_zero]
  exact Complex.ofReal_ne_zero.mpr h.off

theorem denom_reg (s : ℝ) : DifferentiableAt ℝ (D.denom s) 0 := by
  unfold denom inversePropagator shifted mink
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem no_internal_pole (h : D.Channel) :
    ∀ᶠ t in 𝓝 (0 : ℝ), D.denom (-1) t ≠ 0 :=
  (D.denom_reg (-1)).continuousAt.eventually_ne (D.denom_ne h _)


theorem denom_fixed (t : ℝ) : D.denom 0 t = D.denom 0 0 := by
  simp [denom, inversePropagator, shifted]

variable (F : Vertex)

def legVertex (i : Leg) (t : ℝ) :=
  F (D.charge i) (D.mass i) (D.p i) (D.p i + (sign i * t) • D.q)

def middleVertex (t : ℝ) :=
  F D.G D.M D.K (D.K + (-1 * t) • D.q)

/-- The zeroth and first variations of each external wave are enough
for the derivative of the cubic interaction. -/
def wave (i : Leg) (t z : ℝ) : ℂ :=
  1 + (z : ℂ) * (D.legVertex F i t / D.external i t)

def source (t z : ℝ) :=
  D.left * D.wave F 0 t z * D.wave F 2 t z

def sink (t z : ℝ) :=
  D.right * D.wave F 1 t z * D.wave F 3 t z

def base := D.left / D.denom 0 0

/-- In the recoiling channel the source changes, and the wave also
couples directly to the already present hard field. -/
def field (t z : ℝ) :=
  D.base + (D.source F t z - D.left + z * D.middleVertex F t * D.base) / D.denom (-1) t

def radiation (t : ℝ) : ℂ :=
  deriv (D.field F t * D.sink F t) 0

/-- Every solution of the linearized scalar equation has the same
recoiling component. Existence holds throughout a neighborhood of zero. -/
theorem field_equation (h : D.Channel) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (z : ℝ) (X : ℂ),
      D.denom (-1) t * (X - D.base) =
        D.source F t z - D.left + z * D.middleVertex F t * D.base ↔ X = D.field F t z := by
  filter_upwards [D.no_internal_pole h] with t ht
  intro z X
  rw [field, add_comm D.base, ← sub_eq_iff_eq_add (a := X), eq_div_iff ht, mul_comm (D.denom _ _)]

def numerator (i : Leg) (t : ℝ) :=
  D.legVertex F i t * (D.left * D.right / D.denom (side i) t)

def internal (t : ℝ) :=
  D.left * D.right * D.middleVertex F t / (D.denom 0 0 * D.denom (-1) t)

theorem wave_rate (t : ℝ) (i : Leg) :
    HasDerivAt (D.wave F i t) (D.legVertex F i t / D.external i t) 0 := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using! ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const
      (D.legVertex F i t / D.external i t)).const_add (1 : ℂ)

theorem source_rate (t : ℝ) :
    HasDerivAt (D.source F t)
      (D.left * (D.legVertex F 0 t / D.external 0 t + D.legVertex F 2 t / D.external 2 t)) 0 := by
  have h := ((D.wave_rate F t 0).const_mul D.left).mul (D.wave_rate F t 2)
  simp only [show ∀ i, D.wave F i t 0 = 1 by intro i; simp [wave], mul_one, ← mul_add] at h
  exact h

theorem sink_rate (t : ℝ) :
    HasDerivAt (D.sink F t)
      (D.right * (D.legVertex F 1 t / D.external 1 t + D.legVertex F 3 t / D.external 3 t)) 0 := by
  have h := ((D.wave_rate F t 1).const_mul D.right).mul (D.wave_rate F t 3)
  simp only [show ∀ i, D.wave F i t 0 = 1 by intro i; simp [wave], mul_one, ← mul_add] at h
  exact h

theorem field_rate (t : ℝ) :
    HasDerivAt (D.field F t)
      ((D.left * (D.legVertex F 0 t / D.external 0 t + D.legVertex F 2 t / D.external 2 t) +
        D.middleVertex F t * D.base) / D.denom (-1) t) 0 := by
  have h := ((((D.source_rate F t).sub_const D.left).add
    (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (D.middleVertex F t)).mul_const
      D.base)).div_const (D.denom (-1) t)).const_add D.base
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
  exact h

/-- The product rule gives four external attachments and a single
internal emission, including the two adjacent internal propagators. -/
theorem attachments : D.radiation F =
    tree D.P D.Q (fun i => sign i) (fun i => D.mass i) (D.numerator F) (D.internal F) := by
  funext t
  have hs : D.sink F t 0 = D.right := by simp [sink, wave]
  have hf : D.field F t 0 = D.base := by simp [field, source, wave]
  rw [radiation, ((D.field_rate F t).mul (D.sink_rate F t)).deriv, hs, hf, tree,
    Fin.sum_univ_four]
  simp only [numerator, internal, side, base, external, show (0 : Leg) ≠ 2 by decide,
    show (1 : Leg) ≠ 2 by decide, show (3 : Leg) ≠ 2 by decide, one_ne_zero,
    show (3 : Leg) ≠ 0 by decide, if_true, if_false, or_true, or_false, D.denom_fixed]
  ring


variable {j : ℕ} {e : V}

/-- Regularity follows from a single off-shell condition on the hard
exchange. The external numerators may still vary with the recoil. -/
theorem regular (h : D.Channel) (r : Rule j D.q e F) :
    ContinuousAt (D.internal F) 0 := by
  have he : D.middleVertex F = fun _ => 2 * D.G * mink (vec D.K) e ^ j :=
    funext (r D.G D.M D.K (-1))
  unfold internal
  rw [he]
  exact continuousAt_const.div
    (continuousAt_const.mul (D.denom_reg (-1)).continuousAt)
    (mul_ne_zero (D.denom_ne h 0) (D.denom_ne h (-1)))

theorem smooth (h : D.Channel) (r : Rule j D.q e F) (i : Leg) :
    DifferentiableAt ℝ (D.numerator F i) 0 := by
  have he : D.legVertex F i = fun _ => 2 * D.charge i * mink (D.P i) e ^ j :=
    funext (r (D.charge i) (D.mass i) (D.p i) (sign i))
  unfold numerator
  rw [he]
  exact differentiableAt_const _ |>.mul
    ((differentiableAt_const _).div (D.denom_reg (side i)) (D.denom_ne h _))

/-- Both signs come from the shifted kinetic operator. The same hard
amplitude factors out of every external numerator. -/
theorem residues (r : Rule j D.q e F) :
    Residues j D.weights D.P e (fun i => sign i) (D.numerator F) D.hard := by
  intro i
  rw [numerator, legVertex, r, weights, P, hard, D.denom_zero, D.denom_zero]
  have hs : (sign i : ℂ) = 1 ∨ (sign i : ℂ) = -1 := by fin_cases i <;> simp [sign]
  rcases hs with hs | hs <;> simp only [hs] <;> ring

theorem leading (h : D.Channel) (r : Rule j D.q e F) :
    Expansion (D.radiation F) (soft j D.weights D.P D.Q e * D.hard) := by
  rw [D.attachments F]
  exact TreePoles.leading (D.kinematics h) (D.smooth F h r) (D.regular F h r) (D.residues F r)

theorem photon (h : D.Channel) (he : mink D.Q e = 0) :
    Expansion (D.radiation (Emission.photon e)) (soft 1 D.weights D.P D.Q e * D.hard) :=
  D.leading _ h (vector_rule he)

theorem graviton (h : D.Channel) (he : mink D.Q e = 0) (ht : mink e e = 0) :
    Expansion (D.radiation (Emission.gravity e)) (soft 2 D.weights D.P D.Q e * D.hard) :=
  D.leading _ h (metric_rule he ht)

end Model
end
end FromAxioms.ScalarExchange
