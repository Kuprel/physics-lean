import FromAxioms.MaxwellOptics
import FromAxioms.NullScreens

/-!
# From a Maxwell phase to the deviation equation on the screen

A ray family follows the metric dual of the phase gradient. This is a
first-order condition. We deduce stationarity, the null speed and the
second-order law for the separation of the rays. No stationarity or
deviation hypothesis is supplied. The chart and screen must be regular.
-/

namespace FromAxioms.OpticalScreen
open Matrix Curvature Maxwell GeodesicVariation MetricMotion RayScreens MaxwellOptics
noncomputable section
variable {n : ℕ} (X : Vec n) (g q : ChartMatrix n)
variable (p : Fin n → SmoothFn n)

/-- An integral family of the wave normal, with the index lowered. -/
def Follows : Prop := momentum X g = fun j => pull X (p j)

theorem velocity (hi : g * q = 1) (hf : Follows X g p) (i : Fin n) :
    diff 0 X i = pull X ((q *ᵥ p) i) := by
  have hi' : q.map (pull X) * g.map (pull X) = 1 := by
    rw [← Matrix.map_mul, inverse_left g q hi, Matrix.map_one _ (map_zero _) (map_one _)]
  have hv : q.map (pull X) *ᵥ momentum X g = diff 0 X := by
    rw [momentum, mulVec_mulVec, hi', one_mulVec]
  rw [← hv, show momentum X g = _ from hf]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

theorem along_family (hg : gᵀ = g) (hi : g * q = 1) (hf : Follows X g p)
    (w : Fin n → SmoothFn n) :
    pull X (OpticalPhase.pair q p w) = ∑ i, diff 0 X i * pull X (w i) := by
  have hs := inverse_symm g q hg hi
  unfold OpticalPhase.pair
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [velocity X g q p hi hf i, ← map_mul]
  congr 1
  simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun j _ => by rw [entry_symm hs i j]

theorem parallel (hg : gᵀ = g) (hi : g * q = 1) (hf : Follows X g p)
    (Γ : Fin n → ChartMatrix n)
    (hp : ∀ d, OpticalPhase.along (smoothD n) Γ q p p d = 0) (d : Fin n) :
    D 0 (momentum X g d) = ((omega X Γ 0)ᵀ *ᵥ momentum X g) d := by
  have e := along_family X g q p hg hi hf (fun j => nablaCo (smoothD n) Γ j p d)
  rw [show OpticalPhase.pair q p _ = 0 from hp d, map_zero] at e
  simp only [nablaCo, map_sub, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib] at e
  rw [show momentum X g = _ from hf, chain, sub_eq_zero.mp e.symm]
  simp only [omega, transpose_apply, mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem stationary_of_derivative (u : Param) (f : GeodesicVariation.Scalar) :
    StationaryComponent (path u f) (path u (D 0 f)) := by
  intro a b _
  have ht (s : ℝ) : HasDerivAt (fun r => weight a b r * path u f r)
      ((a+b-2*s)*path u f s + weight a b s * path u (D 0 f) s) s := by
    have hw : HasDerivAt (weight a b) (a+b-2*s) s := by
      unfold weight
      rw [show a+b-2*s = 1*(b-s) + (s-a)*(-1) by ring]
      exact ((hasDerivAt_id' s).sub_const a).mul ((hasDerivAt_id' s).const_sub b)
    exact hw.mul (path_derivative u f s)
  have h₁ := path_continuous u f
  have h₂ := path_continuous u (D 0 f)
  have h : Continuous fun s => (a+b-2*s)*path u f s + weight a b s * path u (D 0 f) s := by
    unfold weight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ht s)
    (h.intervalIntegrable a b)]
  simp [weight]

theorem stationary (hg : gᵀ = g) (hi : g * q = 1) (hf : Follows X g p)
    (hp : ∀ d, OpticalPhase.along (smoothD n) (leviCivita (smoothD n) g q) q p p d = 0) :
    Stationary X g := by
  intro u d
  rw [metric_force X g _ hg (leviCivita_torsion_free _ _ _ hg)
    (leviCivita_compatible _ _ _ hg hi), ← parallel X g q p hg hi hf _ hp]
  exact stationary_of_derivative _ _

variable (Y : Vec 4) (G Q : ChartMatrix 4)

/-- Maxwell propagation supplies the deviation law used by the focusing
theorem. Only the normal direction, first cut and screen are specified. -/
theorem deviation (hg : Gᵀ = G) (hi : G * Q = 1)
    (S : SmoothFn 4) (a b : Fin 4 → SmoothFn 4)
    (ha : ∀ f : SmoothFn 4, (∀ d, f * a d = 0) → f = 0)
    (lorenz : (gaugeSeries (smoothD 4) (leviCivita (smoothD 4) G Q) Q
      (grad (smoothD 4) S) a b).natDegree ≤ 1)
    (vacuum : ∀ d, (waveSeries (smoothD 4) (leviCivita (smoothD 4) G Q) Q
      (grad (smoothD 4) S) a b d).natDegree ≤ 1)
    (hf : Follows Y G (grad (smoothD 4) S))
    (cut : ∀ j, atParam (axis 0) (NullScreens.pair Y G (separation Y j) (diff 0 Y)) = 0)
    (P E : Frame) (t : ℝ) (hc : NullScreens.calibrated Y G P E t)
    (dual : ∀ i, P i = E i ᵥ* G.map (pull Y))
    (tr : Transport Y (leviCivita (smoothD 4) G Q) P t) :
    Raychaudhuri.Deviation (J Y P) (V Y (leviCivita (smoothD 4) G Q) P)
      (K Y (leviCivita (smoothD 4) G Q) E G) t := by
  let v := grad (smoothD 4) S
  obtain ⟨_, null, hgeo, _⟩ := rays (smoothD 4) (leviCivita (smoothD 4) G Q) G Q
    (smoothD_commuting 4) (leviCivita_torsion_free _ _ _ hg) hg hi
    (leviCivita_compatible _ _ _ hg hi) S a b ha lorenz vacuum
  refine NullScreens.deviation_from_cut Y G Q hg hi (stationary Y G Q v hg hi hf hgeo)
    ?_ cut P E t hc dual tr
  intro u _
  change atParam u (diff 0 Y ⬝ᵥ momentum Y G) = 0
  rw [show momentum Y G = _ from hf]
  change atParam u (∑ i, diff 0 Y i * pull Y (v i)) = 0
  rw [← along_family Y G Q v hg hi hf v, show OpticalPhase.pair Q v v = 0 from null,
    map_zero, map_zero]

end
end FromAxioms.OpticalScreen
