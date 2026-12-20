import math.EventClockScale

/-!
# Both functions of a spherical exterior from clocks alone

Given only an unlabelled family of calibrated tables, compute the
squared photon radius as an infimum and the inverse radial coefficient
by continuity. The same data supply the logarithmic derivative of
the lapse. The normalization fixes the angular speed of the photon
circle to one and does not assume a unit of static time at infinity.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*} {G : Exterior} (P : I → Snapshot)

structure Isolated (U : Factor G) : Prop where
  smooth : ContinuousOn G.J (Ioi G.p)
  energy : U.Dominant
  finite : FiniteMass U

def position (i : I) := (radius P (tag (P i)))^2
def edge := sInf (range (position P))
def extend (v : Snapshot → ℝ) (x : ℝ) := limUnder (comap (position P) (𝓝 x)) (fun i => v (P i))
def radial (x : ℝ) := extend P intercept x + x*extend P slope x
def gradient (x : ℝ) := extend P slope x / radial P x
def temporal (x : ℝ) := edge P * exp (∫ u in edge P..x, gradient P u)
def weight (x : ℝ) := radial P x / temporal P x

namespace Survey
variable {U : Factor G} {P : I → Snapshot} {x : ℝ} (f : Survey P U) (m : Isolated U)
include f m

theorem location (i : I) : position P i = f.x i := by
  rw [position,f.locate m.smooth m.energy m.finite,sq_sqrt (G.p_pos.trans (f.outer i)).le]

theorem photon : edge P = G.p := by
  obtain ⟨j,_⟩ := f.dense G.p (G.p+1) le_rfl (lt_add_one _)
  have b : G.p ∈ lowerBounds (range (position P)) := by
    rintro _ ⟨i,rfl⟩
    rw [f.location m]; exact (f.outer i).le
  apply (show IsGLB (range (position P)) G.p from ?_).csInf_eq ⟨_,mem_range_self j⟩
  refine ⟨b,?_⟩
  intro u k
  by_contra! h
  obtain ⟨i,w⟩ := f.dense _ _ le_rfl h
  have v := k (mem_range_self i)
  rw [f.location m] at v
  exact w.2.not_ge v

theorem hits_position (b : G.p ≤ x) {W : Set ℝ} (h : W ∈ 𝓝 x) :
    ∃ i, position P i ∈ W := by
  obtain ⟨_,u,v,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨i,l⟩ := f.dense x u b v.2
  refine ⟨i,?_⟩
  rw [f.location m]
  exact k ⟨v.1.trans l.1,l.2⟩

theorem at_position (b : G.p ≤ x) {v : Snapshot → ℝ} {w : ℝ → ℝ}
    (h : ∀ i, v (P i) = w (f.x i)) (c : ContinuousAt w x) :
    Clocks.extend P v x = w x := by
  have : (comap (position P) (𝓝 x)).NeBot :=
    comap_neBot_iff.mpr fun _ a => f.hits_position m b a
  apply Tendsto.limUnder_eq
  apply (c.tendsto.comp (tendsto_comap (f:=position P))).congr'
  filter_upwards with i
  rw [Function.comp_apply,f.location m,h]

theorem derivatives (b : G.p ≤ x) :
    Clocks.extend P slope x = U.D (√x) * G.A x ∧
    Clocks.extend P intercept x = U.D (√x) * G.Q x := by
  have v := G.hp.le.trans b
  have d := (U.deriv _ (sqrt_lt_sqrt G.hh.le (G.hp.trans_le b))).continuousAt.comp
    (continuous_sqrt.continuousAt (x:=x))
  exact ⟨f.at_position m b (w:=fun u => U.D (√u)*G.A u)
    (fun i => (f.values i).1) (d.mul (G.second _ v).continuousAt),
    f.at_position m b (w:=fun u => U.D (√u)*G.Q u)
      (fun i => (f.values i).2) (d.mul (G.intercept_deriv v).continuousAt)⟩

theorem inverse_radial (b : G.p ≤ x) : radial P x = U.D (√x)*G.F x := by
  obtain ⟨a,q⟩ := f.derivatives m b
  rw [radial,a,q,Exterior.Q]; ring

theorem log_rate (b : G.p ≤ x) : gradient P x = G.A x / G.F x := by
  have k := U.pos _ (sqrt_lt_sqrt G.hh.le (G.hp.trans_le b))
  rw [gradient,f.inverse_radial m b,(f.derivatives m b).1,mul_div_mul_left _ _ k.ne']

theorem profile (b : G.p ≤ x) : temporal P x = G.F x / G.A G.p := by
  have w : uIcc G.p x ⊆ Ici G.p := by rw [uIcc_of_le b]; exact Icc_subset_Ici_self
  have d (u : ℝ) (c : u ∈ uIcc G.p x) :
      HasDerivAt (fun y => log (G.F y)) (gradient P u) u := by
    rw [f.log_rate m (w c)]
    exact (G.first _ (G.hp.le.trans (w c))).log (G.bright (w c)).ne'
  have k : ContinuousOn (gradient P) (uIcc G.p x) := by
    apply ContinuousOn.congr (f:=fun y => G.A y / G.F y) _ (fun _ a => f.log_rate m (w a))
    intro u a
    have v := G.hp.le.trans (w a)
    exact ((G.second u v).continuousAt.div (G.first u v).continuousAt
      (G.bright (w a)).ne').continuousWithinAt
  rw [temporal,f.photon m,intervalIntegral.integral_eq_sub_of_hasDerivAt d k.intervalIntegrable,
    exp_sub,exp_log (G.bright b),exp_log (G.bright le_rfl),G.photon]
  have p := G.p_pos
  have q := G.rising _ G.hp.le
  field_simp

theorem scale_at (b : G.p ≤ x) : weight P x = U.D (√x)*G.A G.p := by
  rw [weight,f.inverse_radial m b,f.profile m b]
  have a := G.bright b
  have k := G.rising _ G.hp.le
  field_simp

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Clocks
