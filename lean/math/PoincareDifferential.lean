import math.PoincareOrbit

/-!
# Differentiating the action on smooth vectors

Differentiate along a path through the identity. Its image has a smooth
orbit with extension obtained by applying the first derivative to the
left-translated tangent field. The two mixed second derivatives cancel
in the commutator, leaving the bracket of the tangents.
-/
namespace Theory.PoincareDomain
open SpinPoincare SharpMass Filter Set
open scoped Matrix.Norms.Operator ContDiff Topology InnerProductSpace
noncomputable section

structure Path where
  curve : ℝ → Lifted
  tangent : Ambient
  zero : curve 0 = 1
  rate : HasDerivAt (fun t => point (curve t)) tangent 0

theorem Path.limit (X : Path) : Tendsto X.curve (𝓝 0) (𝓝 1) := by
  apply embedding.isEmbedding.tendsto_nhds_iff.mpr
  simpa only [X.zero,Function.comp_def] using! X.rate.continuousAt.tendsto

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Action H} {f : Ambient → H} {x : H}

def d (U : Action H) (X : Path) (x : H) := deriv (fun t => U (X.curve t) x) 0

def along (X : Path) (f : Ambient → H) (z : Ambient) :=
  fderiv ℝ f z (field X.tangent z)

theorem Represents.rate (h : Represents U x f) (X : Path) :
    HasDerivAt (fun t => U (X.curve t) x) (fderiv ℝ f (point 1) X.tangent) 0 := by
  have hd := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 X.rate
  rw [X.zero] at hd
  exact hd.congr_of_eventuallyEq (EventuallyEq.symm (X.limit.eventually h.agrees))

theorem derivative (hx : x ∈ domain U) (X : Path) :
    HasDerivAt (fun t => U (X.curve t) x) (d U X x) 0 := by
  obtain ⟨f,h⟩ := hx
  exact (h.rate X).differentiableAt.hasDerivAt

theorem Represents.along (h : Represents U x f) (Y : Path) :
    Represents U (d U Y x) (PoincareDomain.along Y f) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply (field_smooth _), ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h.agrees] with g hg
  have ht : Tendsto (fun t => g * Y.curve t) (𝓝 0) (𝓝 g) := by
    simpa using (tendsto_const_nhds (x := g)).mul Y.limit
  have hl := left_derivative (point g) Y.rate
  have hd := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hl
  rw [Y.zero, ← point_mul, mul_one] at hd
  let L := (U g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hk := L.hasFDerivAt.comp_hasDerivAt 0 (h.rate Y).differentiableAt.hasDerivAt
  apply hd.unique
  apply hk.congr_of_eventuallyEq
  filter_upwards [ht.eventually hg] with t hgt
  simp only [Function.comp_apply, ← point_mul, hgt, map_mul]
  rfl

theorem invariant_derivative (hx : x ∈ domain U) (X : Path) : d U X x ∈ domain U := by
  obtain ⟨f,h⟩ := hx
  exact ⟨along X f,h.along X⟩

theorem Represents.second (h : Represents U x f) (X Y : Path) :
    d U X (d U Y x) =
      fderiv ℝ (fderiv ℝ f) (point 1) X.tangent Y.tangent +
      fderiv ℝ f (point 1) (cross X.tangent Y.tangent) := by
  have hl := field_derivative X.tangent Y.tangent (f := fun t => point (X.curve t))
    (by rw [X.zero]) X.rate
  have hg := h.smooth.fderiv_right (show ∞ + 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have ha := (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 X.rate
  have hd := ha.clm_apply hl
  simp only [Function.comp_apply, X.zero, field_one] at hd
  apply ((h.along Y).rate X).differentiableAt.hasDerivAt.unique
  exact hd.congr_of_eventuallyEq (EventuallyEq.symm (X.limit.eventually (h.along Y).agrees))

theorem Represents.commutator (h : Represents U x f) (X Y : Path) :
    d U X (d U Y x) - d U Y (d U X x) =
      fderiv ℝ f (point 1) (cross X.tangent Y.tangent - cross Y.tangent X.tangent) := by
  have he := h.smooth.contDiffAt (x := point 1) |>.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  rw [h.second,h.second,map_sub,add_sub_add_comm]
  have hz := sub_eq_zero.mpr (he.eq X.tangent Y.tangent)
  exact (congrArg (fun a => a + _) hz).trans (zero_add _)

theorem skew (hx : x ∈ domain U) {y : H} (hy : y ∈ domain U) (X : Path) :
    ⟪d U X x,y⟫_ℂ + ⟪x,d U X y⟫_ℂ = 0 := by
  have hd := (derivative hx X).inner ℂ (derivative hy X)
  rw [add_comm]
  simpa only [X.zero,map_one] using!
    hd.unique (by simpa using (hasDerivAt_const (0:ℝ) ⟪x,y⟫_ℂ))

end
end Theory.PoincareDomain
