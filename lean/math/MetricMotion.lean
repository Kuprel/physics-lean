import math.RayScreens

/-!
# Free motion for the metric action

Use the quadratic affine-parameter action for both massive and massless
motion. The physical input is stationarity under fixed-endpoint variations.
It suffices to test one coordinate at a time with quadratic displacements
on every subinterval. Derive the local equations, constancy of the squared
speed and the straight line law in a constant metric.
-/
namespace Theory.MetricMotion
open GeodesicVariation RayScreens Curvature Matrix Filter Topology Set
noncomputable section

def weight (a b s : ℝ) := (s-a)*(b-s)

private theorem detect {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ a b : ℝ, a < b → (∫ s in a..b, weight a b s * f s) = 0) (x : ℝ) :
    f x ≤ 0 := by
  by_contra! hx
  obtain ⟨δ,hd,hpos⟩ := Metric.eventually_nhds_iff.mp (hf.continuousAt.eventually
    (lt_mem_nhds hx))
  let a := x - δ/2
  let b := x + δ/2
  have ha : a < x := by dsimp [a]; linarith
  have hb : x < b := by dsimp [b]; linarith
  have hab := ha.trans hb
  have hi : 0 < ∫ s in a..b, weight a b s * f s := by
    refine intervalIntegral.integral_pos hab ?_ ?_ ⟨x, ⟨ha.le,hb.le⟩, ?_⟩
    · unfold weight
      exact (by fun_prop : Continuous (fun s => (s-a)*(b-s)*f s)).continuousOn
    · intro s hs
      have hp : 0 < f s := hpos (y := s) (by
        rw [Real.dist_eq, abs_lt]
        dsimp [a,b] at hs
        constructor <;> linarith [hs.1,hs.2])
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)) hp.le
    · exact mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) hx
  exact hi.ne' (h a b hab)

def StationaryComponent (p q : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → (∫ s in a..b, (a+b-2*s)*p s + weight a b s * q s) = 0

/-- Integration by parts and localization of the first variation. -/
theorem euler {p q v : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (v x) x)
    (hv : Continuous v) (hq : Continuous q) (h : StationaryComponent p q) (x : ℝ) :
    v x = q x := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun s => (hp s).continuousAt
  have hz (a b : ℝ) (hab : a < b) : (∫ s in a..b, weight a b s * (v s - q s)) = 0 := by
    have hw : Continuous (weight a b) := by unfold weight; fun_prop
    have ht (s : ℝ) : HasDerivAt (fun r => weight a b r * p r)
        ((a+b-2*s)*p s + weight a b s * v s) s := by
      have hd : HasDerivAt (weight a b) (a+b-2*s) s := by
        unfold weight
        rw [show a+b-2*s = 1*(b-s) + (s-a)*(-1) by ring]
        exact ((hasDerivAt_id' s).sub_const a).mul ((hasDerivAt_id' s).const_sub b)
      exact hd.mul (hp s)
    have hc' (w : ℝ → ℝ) (h' : Continuous w) :
        Continuous fun s => (a+b-2*s)*p s + weight a b s * w s := by fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun s _ => ht s) ((hc' v hv).intervalIntegrable a b)
    have he : (fun s => weight a b s * (v s - q s)) =
        fun s => ((a+b-2*s)*p s + weight a b s * v s) -
          ((a+b-2*s)*p s + weight a b s * q s) := by funext; ring
    rw [he, intervalIntegral.integral_sub ((hc' v hv).intervalIntegrable a b)
      ((hc' q hq).intervalIntegrable a b), hi, h a b hab]
    simp [weight]
  have h1 := detect (hv.sub hq) hz x
  have h2 := detect (hv.sub hq).neg (by
    intro a b hab
    simp only [Pi.neg_apply, Pi.sub_apply, mul_neg, intervalIntegral.integral_neg, hz a b hab,
      neg_zero]) x
  simp only [Pi.neg_apply, Pi.sub_apply] at h1 h2
  linarith

variable {n : ℕ} (X : Vec n) (g gi : ChartMatrix n)

def path (u : Param) (f : Scalar) (s : ℝ) := atParam (u + axis s) f

theorem path_derivative (u : Param) (f : Scalar) (s : ℝ) :
    HasDerivAt (path u f) (path u (D 0 f) s) s := by
  have h : HasDerivAt axis (Pi.single 0 1) s := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [axis] using hasDerivAt_id' s
    · simpa [axis, Pi.single_apply, hi] using hasDerivAt_const s (0 : ℝ)
  exact (smooth_differentiable f _).hasFDerivAt.comp_hasDerivAt s (h.const_add u)

theorem path_continuous (u : Param) (f : Scalar) : Continuous (path u f) :=
  continuous_iff_continuousAt.mpr fun s => (path_derivative u f s).continuousAt

def momentum := g.map (pull X) *ᵥ diff 0 X

/-- Twice the derivative of the Lagrangian with respect to position. -/
def metricGradient (a : Fin n) : Scalar :=
  diff 0 X ⬝ᵥ ((dMat (smoothD n a) g).map (pull X) *ᵥ diff 0 X)

/-- First variation with fixed endpoints of the metric quadratic form.
The two terms are its velocity and position derivatives. -/
def Stationary : Prop :=
  ∀ u a, StationaryComponent (path u (momentum X g a))
    (path u ((1/2 : ℝ) • metricGradient X g a))

theorem balance (h : Stationary X g) (a : Fin n) :
    diff 0 (momentum X g) a = (1/2 : ℝ) • metricGradient X g a := by
  apply Subtype.ext
  funext u
  have he := euler (path_derivative u _) (path_continuous u _) (path_continuous u _) (h u a) 0
  simp only [path, axis, Pi.single_zero, add_zero] at he
  exact he

variable (Γ : Fin n → ChartMatrix n)

theorem metric_derivative (hc : Compatible (smoothD n) Γ g) :
    dMat (D 0) (g.map (pull X)) =
      (omega X Γ 0)ᵀ * g.map (pull X) + g.map (pull X) * omega X Γ 0 := by
  have he : dMat (D 0) (g.map (pull X)) =
      ∑ a, diff 0 X a • (dMat (smoothD n a) g).map (pull X) := by
    apply Matrix.ext
    intro a b
    simpa only [dMat_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] using chain X 0 (g a b)
  rw [he]
  unfold Compatible at hc
  simp only [hc, omega, Matrix.transpose_sum, transpose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.map_add _ (map_add _), Matrix.map_mul, transpose_map,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem metric_force (hg : gᵀ = g) (ht : TorsionFree Γ) (hc : Compatible (smoothD n) Γ g)
    (a : Fin n) :
    (1/2 : ℝ) • metricGradient X g a = ((omega X Γ 0)ᵀ *ᵥ momentum X g) a := by
  let M := (Γ a).map (pull X)
  let v := diff 0 X
  let G := g.map (pull X)
  have hG : Gᵀ = G := by unfold G; rw [← transpose_map, hg]
  have he : metricGradient X g a = (2 : ℝ) • ((M *ᵥ v) ⬝ᵥ (G *ᵥ v)) := by
    rw [metricGradient, hc, Matrix.map_add _ (map_add _), Matrix.map_mul,
      Matrix.map_mul, transpose_map, add_mulVec, dotProduct_add, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, two_smul]
    change _ + v ⬝ᵥ G *ᵥ (M *ᵥ v) = _
    rw [dotProduct_mulVec v G, ← mulVec_transpose, hG, dotProduct_comm (G *ᵥ v)]
  rw [he, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  change _ = ∑ b, omega X Γ 0 b a * (G *ᵥ v) b
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [omega, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M, v, mulVec,
    dotProduct, Matrix.map_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ht a b c, mul_comm]

/-- Stationarity gives parallel velocity. No condition on causal type is used. -/
theorem free_motion (hg : gᵀ = g) (hi : g * gi = 1) (h : Stationary X g) :
    nabla X (leviCivita (smoothD n) g gi) 0 (diff 0 X) = 0 := by
  let C := leviCivita (smoothD n) g gi
  have ht := leviCivita_torsion_free (smoothD n) g gi hg
  have hc := leviCivita_compatible (smoothD n) g gi hg hi
  have hb : diff 0 (momentum X g) = (omega X C 0)ᵀ *ᵥ momentum X g :=
    funext fun a => (balance X g h a).trans (metric_force X g C hg ht hc a)
  unfold momentum at hb
  rw [diff_mulVec, metric_derivative X g C hc, add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, add_assoc, ← mulVec_add, add_eq_left] at hb
  have hin : gi.map (pull X) * g.map (pull X) = 1 := by
    rw [← Matrix.map_mul, inverse_left g gi hi, Matrix.map_one _ (map_zero _) (map_one _)]
  apply_fun (fun y => gi.map (pull X) *ᵥ y) at hb
  rw [mulVec_mulVec, hin, one_mulVec, mulVec_zero] at hb
  rw [nabla, add_comm]
  exact hb

/-- A stationary family supplies the entire geodesic hypothesis of Jacobi. -/
theorem geodesics (hg : gᵀ = g) (hi : g * gi = 1) (h : Stationary X g) (u : Param) :
    GeodesicsAt X (leviCivita (smoothD n) g gi) u := by
  unfold GeodesicsAt
  rw [free_motion X g gi hg hi h]
  exact Eventually.of_forall fun _ _ => rfl

theorem path_constant (u : Param) (f : Scalar) (hf : D 0 f = 0) (t : ℝ) :
    path u f t = path u f 0 := by
  apply is_const_of_deriv_eq_zero (fun s => (path_derivative u f s).differentiableAt)
  intro s
  rw [(path_derivative u f s).deriv, hf]
  exact map_zero _

/-- Null velocities remain null and timelike velocities remain timelike. -/
theorem squared_speed (hg : gᵀ = g) (hi : g * gi = 1) (h : Stationary X g)
    (u : Param) (t : ℝ) :
    path u (diff 0 X ⬝ᵥ momentum X g) t = path u (diff 0 X ⬝ᵥ momentum X g) 0 := by
  let C := leviCivita (smoothD n) g gi
  have ht := leviCivita_torsion_free (smoothD n) g gi hg
  have hc := leviCivita_compatible (smoothD n) g gi hg hi
  have hb : diff 0 (momentum X g) = (omega X C 0)ᵀ *ᵥ momentum X g :=
    funext fun a => (balance X g h a).trans (metric_force X g C hg ht hc a)
  have hf : diff 0 (diff 0 X) + omega X C 0 *ᵥ diff 0 X = 0 := free_motion X g gi hg hi h
  apply path_constant
  have prod (U V : Vec n) : D 0 (U ⬝ᵥ V) = U ⬝ᵥ diff 0 V + diff 0 U ⬝ᵥ V := by
    simp only [diff, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [prod, hb, dotProduct_mulVec, vecMul_transpose, ← add_dotProduct, add_comm, hf,
    zero_dotProduct]

/-- A constant metric gives straight lines with affine parameter, including
the zero-speed case. -/
theorem straight (hg : gᵀ = g) (hi : g * gi = 1)
    (flat : ∀ c a b, smoothD n c (g a b) = 0) (h : Stationary X g)
    (u : Param) (a : Fin n) (t : ℝ) :
    path u (X a) t = path u (X a) 0 + t * path u (diff 0 X a) 0 := by
  have hc : ∀ c, leviCivita (smoothD n) g gi c = 0 := by
    intro c
    apply Matrix.ext
    intro i j
    simp [leviCivita, flat]
  have ho : omega X (leviCivita (smoothD n) g gi) 0 = 0 := by
    simp only [omega, hc, Matrix.map_zero _ (map_zero _), smul_zero, Finset.sum_const_zero]
  have hm := free_motion X g gi hg hi h
  rw [nabla, ho, zero_mulVec, add_zero] at hm
  have hd (s : ℝ) : HasDerivAt (fun r => path u (X a) r - r * path u (diff 0 X a) 0) 0 s := by
    have hv := path_constant u (diff 0 X a) (congrFun hm a) s
    have hv' : HasDerivAt (path u (X a)) (path u (diff 0 X a) s) s :=
      path_derivative _ _ _
    rw [hv] at hv'
    simpa using! hv'.sub ((hasDerivAt_id' s).mul_const (path u (diff 0 X a) 0))
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [zero_mul, sub_zero] at he
  linarith

/-- Free motion to focusing, with a calibrated transported screen. -/
theorem free_deviation (Y : Vec 4) (G Gi : ChartMatrix 4) (P E : Frame)
    (hg : Gᵀ = G) (hi : G * Gi = 1) (h : Stationary Y G) (t : ℝ)
    (hs : ScreenAt Y (leviCivita (smoothD 4) G Gi) P E G t) :
    Raychaudhuri.Deviation (J Y P) (V Y (leviCivita (smoothD 4) G Gi) P)
      (K Y (leviCivita (smoothD 4) G Gi) E G) t :=
  deviation Y _ P E G (leviCivita_torsion_free _ _ _ hg) (geodesics Y G Gi hg hi h _) hs

end
end Theory.MetricMotion
