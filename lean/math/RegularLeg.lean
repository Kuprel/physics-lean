import math.SoftShell

/-!
# Resolving the singular external equation

Split the target of D into the component annihilating D(0) and its
complement. Divide only the former equation by the soft parameter.
The resulting operator is tested for invertibility at one point, using
only D(0) and its first derivative. This proves existence and uniqueness
off shell, and gives a differentiable extension of t times the response.
-/

namespace Theory.SoftShell
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Nondegenerate crossing of the mass shell in the direction v.
Only the kinetic operator needs a second-order expansion on this ray. -/
structure Leg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p v : Four) (u : X) (c : ℂ) (e : V) where
  D : Four → Op X
  P : Op X
  J : Four → V →L[ℂ] X
  shell : Shell D P p u
  crossing : IsUnit (P * fderiv ℝ D 0 v + (1 - P) * D 0)
  second : DifferentiableAt ℝ (dslope (fun t : ℝ => D (t • v)) 0) 0
  ward : Ward D u c J
  source : DifferentiableAt ℝ (fun t : ℝ => J (t • v) e) 0

theorem second_of_analytic {f : ℝ → Op X} (h : AnalyticAt ℝ f 0) :
    DifferentiableAt ℝ (dslope f 0) 0 := by
  obtain ⟨_, hp⟩ := h
  exact (AnalyticAt.differentiableAt ⟨_, hp.has_fpower_series_dslope_fslope⟩)

/-- Real differentiation of the action of a complex operator. -/
theorem apply_diff {A : ℝ → Op X} {x : ℝ → X}
    (hA : DifferentiableAt ℝ A 0) (hx : DifferentiableAt ℝ x 0) :
    DifferentiableAt ℝ (fun t => A t (x t)) 0 :=
  (((ContinuousLinearMap.restrictScalarsL ℂ X X ℝ ℝ).differentiableAt).comp
    0 hA).clm_apply hx

namespace Leg
variable {p v : Four} {u : X} {c : ℂ} {e : V} (l : Leg X p v u c e)

def regular (t : ℝ) : Op X :=
  l.P * dslope (fun r : ℝ => l.D (r • v)) 0 t + (1 - l.P) * l.D (t • v)

def scale (t : ℝ) : Op X := l.P + t • (1 - l.P)

def numerator (t : ℝ) : X :=
  Ring.inverse (l.regular t) (l.scale t (l.J (t • v) e))

theorem at_zero :
    l.regular 0 = l.P * fderiv ℝ l.D 0 v + (1 - l.P) * l.D 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd := l.shell.smooth.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  unfold regular
  rw [dslope_same, zero_smul]
  exact congrArg (fun A => l.P * A + (1 - l.P) * l.D 0) hd.deriv

theorem unit_zero : IsUnit (l.regular 0) := by rw [at_zero]; exact l.crossing

theorem regular_diff : DifferentiableAt ℝ l.regular 0 := by
  have h := l.second.of_dslope
  exact ((differentiableAt_const _).mul l.second).add ((differentiableAt_const _).mul h)

theorem scaled (t : ℝ) : t • l.regular t = l.scale t * l.D (t • v) := by
  have hs := sub_smul_dslope (fun r : ℝ => l.D (r • v)) 0 t
  rw [sub_zero, zero_smul] at hs
  have hz : l.P * l.D 0 = 0 := by
    ext x
    exact l.shell.annihilate x
  rw [regular, scale, smul_add, ← mul_smul_comm, hs, mul_sub, hz,
    sub_zero, add_mul, smul_mul_assoc]

/-- An idempotent gives the converse direction, from a rescaled
solution to a solution of the original equation. -/
theorem injective (projector : l.P * l.P = l.P) {t : ℝ} (ht : t ≠ 0) : Function.Injective (l.scale t) := by
  have hp : l.P * l.scale t = l.P := by
    rw [scale, mul_add, mul_smul_comm, mul_sub, mul_one, projector,
      sub_self, smul_zero, add_zero]
  intro x y h
  have he := congrArg l.P h
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hp] at he
  simp only [scale, add_apply, smul_apply, sub_apply, one_apply_eq_self, he,
    add_right_inj, smul_right_inj ht, sub_left_inj] at h
  exact h

/-- The wavefunction normalization and any regular polarization
components cancel before contracting with a hard amplitude. -/
theorem residue (null : minkowski v v = 0) (away : minkowski p v ≠ 0) :
    l.numerator 0 = (c * mink (vec p) e / (minkowski p v : ℂ)) • u := by
  have h : l.P (fderiv ℝ l.D 0 v u) = l.regular 0 u := by
    rw [l.at_zero, add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      l.shell.on_shell, map_zero, add_zero]
  rw [numerator, zero_smul, scale, zero_smul, add_zero, current l.shell l.ward null away,
    h, map_smul, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ l.unit_zero, one_apply_eq_self]

variable [CompleteSpace X]

theorem differentiable : DifferentiableAt ℝ l.numerator 0 := by
  have hs : DifferentiableAt ℝ l.scale 0 :=
    (differentiableAt_const _).add ((hasDerivAt_id' (0 : ℝ)).smul_const (1 - l.P)).differentiableAt
  exact apply_diff (l.regular_diff.inverse l.unit_zero) (apply_diff hs l.source)

/-- Every actual solution determines the rescaled numerator. This
direction needs no idempotence or surjectivity of the scaling map. -/
theorem rescale :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x : X, l.D (t • v) x = l.J (t • v) e → t • x = l.numerator t := by
  have ho : ∀ᶠ t in 𝓝 0, IsUnit (l.regular t) :=
    l.regular_diff.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds l.unit_zero)
  filter_upwards [ho] with t ht x h
  have eq : l.regular t (t • x) = l.scale t (l.J (t • v) e) := by
    rw [← h, ← mul_apply_eq_comp, ← scaled, smul_apply,
      ContinuousLinearMap.map_smul_of_tower]
  rw [numerator, ← eq, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ ht, one_apply_eq_self]

/-- The original, unscaled equation has exactly one solution near the
pole. No inverse of the singular operator at zero has been used. -/
theorem equation (projector : l.P * l.P = l.P) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x : X,
      l.D (t • v) x = l.J (t • v) e ↔ t • x = l.numerator t := by
  have ho : ∀ᶠ t in 𝓝 0, IsUnit (l.regular t) :=
    l.regular_diff.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds l.unit_zero)
  filter_upwards [ho.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hn
  intro x
  rw [← (l.injective projector (show t ≠ 0 from hn)).eq_iff, ← mul_apply_eq_comp, ← scaled,
    smul_apply, ← ContinuousLinearMap.map_smul_of_tower]
  constructor
  · intro h
    rw [numerator, ← h, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ ht, one_apply_eq_self]
  · intro h
    rw [h, numerator, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ ht, one_apply_eq_self]

theorem unique (projector : l.P * l.P = l.P) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃! x : X, l.D (t • v) x = l.J (t • v) e := by
  filter_upwards [l.equation projector, self_mem_nhdsWithin] with t h hn
  have ht : t ≠ 0 := hn
  exact ⟨t⁻¹ • l.numerator t, (h _).mpr (smul_inv_smul₀ ht _), fun x hx => by
    rw [← (h x).mp hx, inv_smul_smul₀ ht]⟩

end Leg
end
end Theory.SoftShell
