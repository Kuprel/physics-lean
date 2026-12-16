import FromAxioms.TranslationEnergy

/-!
# Compactness from a confining potential on three-dimensional space

Use units in which the kinetic energy is the sum of the squared L² norms
of the three distributional derivatives, represented by translation
derivatives. Shift a lower-bounded potential so V ≥ 0. The resolvent
identity at -1 gives the energy estimates. Compactness is then obtained
by finite-rank approximation, with no spectral discreteness hypothesis.
-/
namespace FromAxioms.LocalAverages
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
noncomputable section

def Confines (V : X → ℝ) := ∀ b : ℝ, ∃ L : ℝ, ∀ x : X, L ≤ ‖x‖ → b ≤ V x
def pot (V : X → ℝ) (f : Wave) (x : X) := V x * ‖f x‖^2
def kin (D : X →L[ℝ] Wave) := ∑ i, ‖D (EuclideanSpace.basisFun (Fin 3) ℝ i)‖^2

theorem directional (D : X →L[ℝ] Wave) (h : X) : ‖D h‖^2 ≤ kin D * ‖h‖^2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : D h = ∑ i, ⟪b i,h⟫_ℝ • D (b i) := by
    simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] using
      (congrArg D (b.sum_repr h)).symm
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_smul]
  rw [mul_comm (kin D), ← b.sum_sq_norm_inner_right h]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- An inverse of 1+H, specified by injectivity and the energy identity
tested on the solution f = R u. The real diagonal identity also implies
self-adjointness by polarization. -/
structure Resolvent (V : X → ℝ) where
  R : Wave →L[ℂ] Wave
  injective : Function.Injective R
  domain : ∀ u, Integrable (pot V (R u))
  form : ∀ u, ∃ D : X →L[ℝ] Wave,
    (∀ h : X, HasDerivAt (fun t : ℝ => shift (t • h) (R u)) (D h) 0) ∧
    ⟪R u,u⟫_ℂ = ((‖R u‖^2 + kin D + ∫ x, pot V (R u) x : ℝ) : ℂ)

variable {V : X → ℝ}

theorem Resolvent.symmetric (T : Resolvent V) : T.R.toLinearMap.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro u
  obtain ⟨_,_,he⟩ := T.form u
  change starRingEnd ℂ ⟪T.R u,u⟫_ℂ = _
  rw [he,Complex.conj_ofReal]
  exact he.symm

theorem Resolvent.estimates (T : Resolvent V) (hv : ∀ x, 0 ≤ V x) (u : Wave) :
    Kinetic (T.R u) (‖u‖^2) ∧ (∫ x, pot V (T.R u) x) ≤ ‖u‖^2 := by
  obtain ⟨D,hd,he⟩ := T.form u
  have h := norm_inner_le_norm (𝕜 := ℂ) (T.R u) u
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  have hu := (le_abs_self _).trans h
  have hk : 0 ≤ kin D := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hp : 0 ≤ ∫ x, pot V (T.R u) x :=
    integral_nonneg fun x => mul_nonneg (hv _) (sq_nonneg _)
  have hb : kin D + (∫ x, pot V (T.R u) x) ≤ ‖u‖^2 := by
    nlinarith [sq_nonneg (‖T.R u‖ - ‖u‖)]
  exact ⟨fun h => ⟨D h,hd h,(directional D h).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩,by linarith⟩

/-- A bound for any wave orthogonal to the ball averages on a finite cover. -/
theorem small {C r L : ℝ} (f : Wave) (hv : ∀ x, 0 ≤ V x) (hr : 0 < r)
    (hc : 0 ≤ C) (hk : Kinetic f C) (hi : Integrable (pot V f)) (hp : (∫ x, pot V f x) ≤ C)
    (tail : ∀ x : X, L ≤ ‖x‖ → 1/r^2 ≤ V x)
    (zero : ∀ x ∈ closedBall (0:X) L, ∃ a, x ∈ ball a r ∧ (∫ y in ball a r, f y) = 0) :
    ‖f‖^2 ≤ 33*C*r^2 := by
  let m := volume.real (ball (0:X) r)
  have hm : 0 < m := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne'
    measure_ball_lt_top.ne
  obtain ⟨ha,hb⟩ := translate_average hk hc hr
  have hpt (x : X) : m * ‖f x‖^2 ≤ (∫ h in ball (0:X) (2*r), changeSq f x h) +
      (m*r^2) * pot V f x := by
    by_cases hx : x ∈ closedBall (0:X) L
    · obtain ⟨a,hxa,hz⟩ := zero x hx
      exact (compare f hxa hz).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (mul_nonneg (hv _) (sq_nonneg _))))
    · have ht := tail x (le_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))
      have he := (div_le_iff₀ (sq_pos_of_pos hr)).mp ht
      refine le_add_of_nonneg_of_le (integral_nonneg fun h => sq_nonneg _) ?_
      unfold pot
      nlinarith only [mul_le_mul_of_nonneg_right he
        (show 0 ≤ m * ‖f x‖^2 by positivity)]
  have h := integral_mono ((square f).const_mul m) (ha.fun_add (hi.const_mul (m*r^2))) hpt
  rw [integral_const_mul, mass, integral_add ha (hi.const_mul (m*r^2)),integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hm
  change _ ≤ m * _ at hb
  linarith only [h,hb,mul_le_mul_of_nonneg_left hp (show 0 ≤ m*r^2 by positivity)]

def test (a : X) (r : ℝ) : Wave :=
  indicatorConstLp 2 (measurableSet_ball (x := a) (ε := r)) measure_ball_lt_top.ne 1

theorem compact (T : Resolvent V) (hv : ∀ x, 0 ≤ V x) (grow : Confines V) :
    IsCompactOperator T.R := by
  let S := {A : Wave →L[ℂ] Wave | IsCompactOperator A}
  have closed : IsClosed S := isClosed_setOfPred_isCompactOperator
  change T.R ∈ S
  rw [← closed.closure_eq,Metric.mem_closure_iff]
  intro ε he
  let r := ε/24
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨L,hL⟩ := grow (1/r^2)
  obtain ⟨s,_,hs,cover⟩ := (isCompact_closedBall (0:X) L).finite_cover_balls hr
  let P := Submodule.span ℂ ((fun a => T.R (test a r)) '' s)
  let : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite _ (hs.image _)
  let A := T.R.comp P.starProjection
  have compactP : IsCompactOperator P.starProjection := by
    exact (isCompactOperator_of_locallyCompactSpace_dom P.orthogonalProjectionOnto).clm_comp P.subtypeL
  refine ⟨A,compactP.clm_comp T.R,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 12*r by positivity) ?_)
    (by unfold r; linarith)
  intro u
  let w := u - P.starProjection u
  have ortho : w ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hw : ‖w‖ ≤ 2*‖u‖ := by
    exact (norm_sub_le _ _).trans (by linarith [P.norm_starProjection_apply_le u])
  obtain ⟨hk,hp⟩ := T.estimates hv w
  have zero (x) (h : x ∈ closedBall (0:X) L) :
      ∃ a, x ∈ ball a r ∧ (∫ y in ball a r, T.R w y) = 0 := by
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (cover h)
    refine ⟨a,hx,?_⟩
    rw [← L2.inner_indicatorConstLp_one measurableSet_ball measure_ball_lt_top.ne]
    change ⟪test a r,T.R w⟫_ℂ = 0
    exact (T.symmetric (test a r) w).symm.trans
      ((Submodule.mem_orthogonal _ _).mp ortho _ (Submodule.subset_span ⟨a,ha,rfl⟩))
  have bound := small _ hv hr (sq_nonneg _) hk (T.domain w) hp hL zero
  change ‖T.R u - T.R (P.starProjection u)‖ ≤ _
  rw [← map_sub]
  apply le_of_sq_le_sq _ (by positivity)
  refine bound.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg r),
    sq_nonneg (‖u‖ * r)]
end
end FromAxioms.LocalAverages
