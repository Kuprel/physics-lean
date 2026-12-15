import FromAxioms.RegularLeg

/-!
# Scalar inputs to a general hard process

This supplies the same external-state interface as CliffordLeg. Each
line can be chosen independently. Match the sources to the derivatives
of the scalar actions, and the solution to the original propagator.
-/
namespace FromAxioms.SoftShell.Scalar
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology

variable {p v : Four} {m : ℝ}

def D (p : Four) (m : ℝ) (k : Four) : Op ℂ :=
  (minkowski (p+k) (p+k) + m^2) • (1 : Op ℂ)

def J (p : Four) (u c : ℂ) (k : Four) : V →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => TreePoles.current (vec p) (vec (p+k)) e * (c * u)
      map_add' := by intros; simp [TreePoles.current, mink]; ring
      map_smul' := by intros; simp [TreePoles.current, mink]; ring }

theorem source (p : Four) (u c : ℂ) (e : V) :
    Differentiable ℝ (fun k => J p u c k e) := by
  change Differentiable ℝ (fun k => (pair e p + pair e (p + k)) * (c * u))
  have hd := (LinearMap.toContinuousLinearMap (pair e)).differentiable
  exact ((hd.comp (differentiable_id.const_add p)).const_add _).mul_const _

theorem ward (hp : minkowski p p = -m^2) (u c : ℂ) :
    Ward (D p m) u c (J p u c) := by
  refine ⟨fun a => (source p u c (vec a) 0).continuousAt, fun _ => c • u,
    continuousAt_const, rfl, ?_⟩
  filter_upwards with k
  change (mink (vec p) (vec k) + mink (vec (p+k)) (vec k)) * (c*u) = _
  rw [dot, dot, D, smul_apply, one_apply_eq_self, Complex.real_smul, smul_eq_mul]
  simp only [map_add, LinearMap.add_apply, hp, minkowski_symm k p]
  push_cast
  ring

theorem shell (hp : minkowski p p = -m^2) (u : ℂ) : Shell (D p m) 1 p u := by
  refine ⟨?_, ?_, fun _ => u, continuousAt_const, rfl, ?_⟩
  · unfold D
    simp only [minkowski_apply, Pi.add_apply]
    fun_prop
  · intro x
    simp [D, hp]
  · filter_upwards with k h
    rw [D, h, hp, neg_add_cancel, zero_smul]
    rfl

theorem ray (hp : minkowski p p = -m^2) (hv : minkowski v v = 0) :
    (fun t : ℝ => D p m (t • v)) = fun t => t • ((2 * minkowski p v) • (1 : Op ℂ)) := by
  funext t
  rw [D, smul_smul]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hp, hv, minkowski_symm v p]
  congr 1
  ring

theorem crossing (hp : minkowski p p = -m^2) (hv : minkowski v v = 0)
    (ha : minkowski p v ≠ 0) : IsUnit (fderiv ℝ (D p m) 0 v) := by
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd : HasDerivAt (fun t : ℝ => D p m (t • v)) (fderiv ℝ (D p m) 0 v) 0 :=
    (shell hp 1).smooth.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  rw [ray hp hv] at hd
  rw [hd.unique ((hasDerivAt_id' (0 : ℝ)).smul_const
    ((2 * minkowski p v) • (1 : Op ℂ))), one_smul]
  have hn := mul_ne_zero two_ne_zero ha
  refine isUnit_iff_exists.mpr ⟨(2 * minkowski p v)⁻¹ • 1, ?_, ?_⟩
  · rw [smul_mul_assoc, one_mul, smul_inv_smul₀ hn]
  · rw [smul_mul_assoc, one_mul, inv_smul_smul₀ hn]

def leg (hp : minkowski p p = -m^2) (hv : minkowski v v = 0) (ha : minkowski p v ≠ 0)
    (u c : ℂ) (e : V) : Leg ℂ p v u c e where
  D := D p m
  P := 1
  J := J p u c
  shell := shell hp u
  projector := one_mul _
  crossing := by simpa using crossing hp hv ha
  second := by
    rw [ray hp hv]
    exact second_of_analytic (analyticAt_id.smul analyticAt_const)
  ward := ward hp u c
  source := (source p u c e).differentiableAt.comp 0
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).differentiableAt

/-- The matrix-free inverse in this representation is exactly the
scalar propagator, for any complex source. -/
theorem inverse (p k : Four) (m : ℝ) (x b : ℂ)
    (h : minkowski (p+k) (p+k) + m^2 ≠ 0) :
    D p m k x = b ↔ x = PremiseLinks.propagator minkowski m (p+k) • b := by
  rw [D, smul_apply, one_apply_eq_self, PremiseLinks.propagator, one_div]
  constructor
  · intro he
    rw [← he, inv_smul_smul₀ h]
  · intro he
    rw [he, smul_inv_smul₀ h]

theorem photon (u : ℂ) (p k : Four) (m g : ℝ) (e : V) :
    J p u g k e = Emission.photon e g m p (p+k) * u := by
  rw [Emission.photon_eq]
  change TreePoles.current _ _ _ * (_ * _) = _
  ring

theorem graviton (u : ℂ) (p : Four) (m g t : ℝ) {e : V}
    (he : mink (vec v) e = 0) (ht : mink e e = 0) :
    J p u (g * mink (vec p) e) (t • v) e = gravity e g m p (p + t • v) * u := by
  have h := metric_rule he ht g m p 1 t
  rw [one_mul] at h
  have hs := shift p v 1 t
  rw [one_mul] at hs
  rw [h]
  change TreePoles.current _ _ _ * (_ * _) = _
  rw [TreePoles.current, hs, TreePoles.transverse _ _ _ he]
  ring

end
end FromAxioms.SoftShell.Scalar
