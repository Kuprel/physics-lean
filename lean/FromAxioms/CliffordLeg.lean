import FromAxioms.RegularLeg

/-!
# External Dirac states from the Clifford identity

Work with any representation of the Clifford algebra. The projection
onto singular equations is constructed using the emitted null direction,
so the argument works even for a massless external particle away from
collinearity. No eigenbasis or inverse fermion propagator is needed.
-/
namespace FromAxioms.SoftShell
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def embed : Four →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := vec
      map_add' := by intros; ext i; simp [vec]
      map_smul' := by intros; ext i; simp [vec, Complex.real_smul] }

/-- Only real momenta are needed in the Clifford identity. -/
structure Symbol (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  C : V →L[ℂ] Op X
  square : ∀ a, C (vec a) * C (vec a) = minkowski a a • (1 : Op X)

namespace Symbol
variable (G : Symbol X)

def L : Four →L[ℝ] Op X := (G.C.restrictScalars ℝ).comp embed

theorem sq (a : Four) : G.L a * G.L a = minkowski a a • (1 : Op X) := G.square a

def D (p : Four) (μ : ℂ) := G.L p - μ • (1 : Op X)
def A (p : Four) (μ : ℂ) := G.L p + μ • (1 : Op X)

theorem factor (p : Four) (μ : ℂ) :
    G.D p μ * G.A p μ = ((minkowski p p : ℂ) - μ ^ 2) • (1 : Op X) := by
  rw [D, A, sub_mul, mul_add, G.sq, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
    smul_add, smul_smul, sub_smul, pow_two, Complex.coe_smul]
  abel

theorem reverse (p : Four) (μ : ℂ) :
    G.A p μ * G.D p μ = ((minkowski p p : ℂ) - μ ^ 2) • (1 : Op X) := by
  simpa [D, A, sub_eq_add_neg] using G.factor p (-μ)

variable {p v : Four} {μ : ℂ}

def projection (p v : Four) (μ : ℂ) : Op X :=
  (2 * minkowski p v)⁻¹ • (G.L v * G.A p μ)

theorem annihilate (hp : (minkowski p p : ℂ) = μ ^ 2) (v : Four) :
    G.projection p v μ * G.D p μ = 0 := by
  rw [projection, smul_mul_assoc, mul_assoc, G.reverse, hp, sub_self,
    zero_smul, mul_zero, smul_zero]

theorem swap (p v : Four) (μ : ℂ) :
    G.A p μ * G.L v + G.L v * G.D p μ = (2 * minkowski p v) • (1 : Op X) := by
  have h := G.sq (p + v)
  simp only [map_add, add_mul, mul_add, G.sq, LinearMap.add_apply,
    minkowski_symm v p, add_smul] at h
  rw [A, D, add_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, two_mul, add_smul]
  linear_combination (norm := abel) h

theorem image (hv : minkowski v v = 0) (ha : minkowski p v ≠ 0) (μ : ℂ) :
    G.projection p v μ * G.L v = G.L v := by
  rw [projection, smul_mul_assoc, mul_assoc, eq_sub_iff_add_eq.mpr (G.swap p v μ),
    mul_sub, mul_smul_comm, mul_one, ← mul_assoc, G.sq, hv, zero_smul, zero_mul,
    sub_zero, inv_smul_smul₀ (mul_ne_zero two_ne_zero ha)]

theorem projector (hv : minkowski v v = 0) (ha : minkowski p v ≠ 0) (μ : ℂ) :
    G.projection p v μ * G.projection p v μ = G.projection p v μ := by
  conv_lhs => rhs; unfold projection
  rw [mul_smul_comm, ← mul_assoc, G.image hv ha]
  rfl

theorem crossing (hp : (minkowski p p : ℂ) = μ ^ 2) (hv : minkowski v v = 0)
    (ha : minkowski p v ≠ 0) :
    IsUnit (G.projection p v μ * G.L v + (1 - G.projection p v μ) * G.D p μ) := by
  have he : G.L v + G.D p μ = G.D (p+v) μ := by rw [D, D, map_add]; abel
  have hc : (minkowski (p+v) (p+v) : ℂ) - μ ^ 2 = ↑(2 * minkowski p v : ℝ) := by
    simp only [map_add, LinearMap.add_apply, minkowski_symm v p, hv]
    push_cast
    rw [hp]
    ring
  rw [G.image hv ha, sub_mul, one_mul, G.annihilate hp, sub_zero, he]
  have hn := Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero ha)
  refine isUnit_iff_exists.mpr ⟨(↑(2 * minkowski p v : ℝ) : ℂ)⁻¹ • G.A (p+v) μ, ?_, ?_⟩
  · rw [mul_smul_comm, G.factor, hc, inv_smul_smul₀ hn]
  · rw [smul_mul_assoc, G.reverse, hc, inv_smul_smul₀ hn]

/-- The spinor at the nearby momentum is obtained by applying the
other Dirac factor to a fixed auxiliary state. -/
theorem shell {u : X} (hp : (minkowski p p : ℂ) = μ ^ 2)
    (hu : G.D p μ u = 0) (ha : minkowski p v ≠ 0) :
    Shell (fun k => G.D (p+k) μ) (G.projection p v μ) p u := by
  have he : HasFDerivAt (fun k => G.D (p+k) μ) G.L 0 := by
    simp only [D, map_add]
    exact (G.L.hasFDerivAt.const_add _).sub_const _
  refine ⟨he.differentiableAt, fun x => ?_, ?_⟩
  · rw [add_zero, ← mul_apply_eq_comp, G.annihilate hp]
    rfl
  let y := (2 * minkowski p v)⁻¹ • G.L v u
  refine ⟨fun k => G.A (p+k) μ y, ?_, ?_, ?_⟩
  · unfold A
    fun_prop
  · dsimp [y]
    rw [add_zero, ContinuousLinearMap.map_smul_of_tower, ← mul_apply_eq_comp,
      eq_sub_iff_add_eq.mpr (G.swap p v μ), sub_apply, mul_apply_eq_comp, hu, map_zero,
      sub_zero, smul_apply, one_apply_eq_self, inv_smul_smul₀ (mul_ne_zero two_ne_zero ha)]
  · filter_upwards with k hk
    rw [← mul_apply_eq_comp, G.factor, hk, hp, sub_self, zero_smul]
    rfl

/-- The current is the first variation of the kinetic symbol in the
direction of the polarized external potential. -/
theorem variation (p a : Four) (μ c : ℂ) (u : X) :
    HasDerivAt (fun z : ℝ => G.D (p + z • a) μ (c • u)) (G.C.flip (c • u) (vec a)) 0 := by
  have hd (x : X) : HasDerivAt (fun z : ℝ => G.D (p + z • a) μ x) (G.L a x) 0 := by
    simp only [D, map_add, map_smul, sub_apply, add_apply, smul_apply]
    simpa only [one_smul] using!
      ((((hasDerivAt_id' (0 : ℝ)).smul_const (G.L a x)).const_add
        (G.L p x)).sub_const (μ • (1 : Op X) x))
  exact hd (c • u)

/-- The longitudinal equation follows from the same on-shell equation
as the projector. It does not constrain the measured amplitude. -/
theorem ward {u : X} (hu : G.D p μ u = 0) (c : ℂ) :
    Ward (fun k => G.D (p+k) μ) u c (fun _ => G.C.flip (c • u)) := by
  refine ⟨fun _ => continuousAt_const, fun _ => c • u, continuousAt_const, rfl, ?_⟩
  filter_upwards with k
  have he : G.D (p+k) μ = G.D p μ + G.L k := by rw [D, D, map_add]; abel
  rw [he, add_apply, (G.D p μ).map_smul, hu, smul_zero, zero_add]
  rfl

def leg {u : X} (hp : (minkowski p p : ℂ) = μ ^ 2)
    (hu : G.D p μ u = 0) (hv : minkowski v v = 0) (ha : minkowski p v ≠ 0)
    (c : ℂ) (e : V) : Leg X p v u c e where
  D k := G.D (p+k) μ
  P := G.projection p v μ
  J _ := G.C.flip (c • u)
  shell := G.shell hp hu ha
  projector := G.projector hv ha μ
  crossing := by
    have he : HasFDerivAt (fun k => G.D (p+k) μ) G.L 0 := by
      simp only [D, map_add]
      exact (G.L.hasFDerivAt.const_add _).sub_const _
    rw [he.fderiv, add_zero]
    exact G.crossing hp hv ha
  second := by
    apply second_of_analytic
    simp only [D, map_add, map_smul]
    exact (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).sub analyticAt_const
  ward := G.ward hu c
  source := differentiableAt_const _

end Symbol
end
end FromAxioms.SoftShell
