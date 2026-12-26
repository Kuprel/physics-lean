import math.ScreenProjection

/-!
# From the metric to focusing and the geometric half of Jacobson's argument

At the event use an orthonormal chart. For every nonzero null direction,
the local initial-value problem supplies a ray, a parallel frame and two
Jacobi fields. We derive the projected deviation law, regularity before
the first caustic, the curvature trace and the actual area deficit.

The Jacobson theorem still needs a heat law. No equation for the screen,
initial trace, determinant or expansion is an input to it.
-/

namespace Theory.Rays
noncomputable section
open Matrix Curvature Raychaudhuri Horizon RayTransport RayBundle Filter Topology

abbrev LC (g q : Field) := leviCivita (smoothD 4) g q

/-- Initial values and the unprojected vector equations only. -/
structure Pencil (g q : Field) (p k : Pt) (s : Path) : Prop where
  start : Starts p k s
  motion : Moves g q (LC g q) s

theorem exists_pencil (g q : Field) (p : Pt) {k : Pt} (hk : IsLightRay k) (hn : k ≠ 0) :
    ∃ s, Pencil g q p k s := by
  obtain ⟨s, hs, hm⟩ := exists_bundle g q (LC g q) p hk hn
  exact ⟨s, hs, hm⟩

variable {g q : Field} {p k : Pt} {s : Path}

theorem symmetries (hg : gᵀ = g) (hi : g * q = 1) (x : Pt) :
    LightSheets.RiemannSymmetries (rm g (LC g q) x) :=
  LightSheets.atEvent_symmetries _ _ _ _ (smoothD_commuting 4)
    (leviCivita_torsion_free _ _ _ hg) hg (leviCivita_compatible _ _ _ hg hi)

theorem ricci_at (hi : g * q = 1) (hp : atPoint g p = eta) :
    ric (LC g q) p = ricciOf (rm g (LC g q) p) := by
  have hq : atPoint q p = eta := by
    have h := RayTransport.inverse hi p
    rw [hp] at h
    rw [← one_mul (atPoint q p), ← Raychaudhuri.eta_mul_eta, Matrix.mul_assoc, h, mul_one]
  unfold ric atPoint
  rw [← LightSheets.atEvent_contraction _ _ g q _ hi hq]
  change LightSheets.contraction (rm g (LC g q) p) = _
  ext i j
  simp [ricciOf, LightSheets.contraction, eta, Fin.sum_univ_four]

theorem ricci_symmetry (hg : gᵀ = g) (hi : g * q = 1) (p : Pt) :
    (ric (LC g q) p).IsSymm := by
  apply Matrix.ext
  intro i j
  exact congrArg (ev p) (ricci_symm _ _ _ _ (smoothD_commuting 4)
    (leviCivita_torsion_free _ _ _ hg) hg hi (leviCivita_compatible _ _ _ hg hi) j i)

theorem Pencil.deviation (h : Pencil g q p k s) (hg : gᵀ = g) (hi : g * q = 1)
    (hp : atPoint g p = eta) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Deviation (J g s) (V g s) (K g (LC g q) s) t :=
  h.motion.deviation (leviCivita_compatible _ _ _ hg hi) hi
    (symmetries hg hi) h.start hp

theorem Pencil.initial (h : Pencil g q p k s) (hp : atPoint g p = eta) :
    J g s 0 = 1 ∧ V g s 0 = 0 ∧
      ∃ l e, ScreenFrame k l e ∧ K g (LC g q) s 0 = screenTidal (rm g (LC g q) p) k e := by
  obtain ⟨hx,hv,hj,hw,l,e,hf,he⟩ := h.start.initial hp
  exact ⟨hj, hw, l, e, hf, by rw [K, hx, hv, he]⟩

theorem Pencil.tidal_trace (h : Pencil g q p k s) (hg : gᵀ = g) (hi : g * q = 1)
    (hp : atPoint g p = eta) :
    (K g (LC g q) s 0).trace = quad (ric (LC g q) p) k := by
  obtain ⟨l,e,hf,he⟩ := (h.initial hp).2.2
  have hs := symmetries hg hi p
  rw [he, ricci_at hi hp]
  apply screen_trace_eq_ricci _ (fun a b c d => hs.skew b a c d) _ hf
  intro a b c d
  rw [hs.pair a b d c, hs.skew d c, hs.pair c d]

/-- Existence with no bundle supplied. The screen remains regular and
the tangent remains null and nonzero throughout a neighborhood of zero. -/
theorem initial_focusing (hg : gᵀ = g) (hi : g * q = 1) (hp : atPoint g p = eta)
    (hk : IsLightRay k) (hn : k ≠ 0) :
    ∃ s, Pencil g q p k s ∧ J g s 0 = 1 ∧ V g s 0 = 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), vel s t ≠ 0 ∧
        pair (atPoint g (pos s t)) (vel s t) (vel s t) = 0 ∧
        0 < (J g s t).det ∧ Deviation (J g s) (V g s) (K g (LC g q) s) t) ∧
      HasDerivAt (expansion (J g s) (V g s)) (-quad (ric (LC g q) p) k) 0 ∧
      Tendsto (fun ε => (1 - (J g s (-ε)).det) / ε ^ 2) (𝓝[>] 0)
        (𝓝 (quad (ric (LC g q) p) k / 2)) := by
  obtain ⟨s,h⟩ := exists_pencil g q p hk hn
  obtain ⟨hj,hw,_⟩ := h.initial hp
  have ht := h.tidal_trace hg hi hp
  have hd := h.deviation hg hi hp
  have hdet : 0 < (J g s 0).det := by simp [hj]
  have hpar : deformation (J g s) (V g s) 0 = 0 := by simp [deformation, hw]
  have hc : ContinuousAt (fun t => (J g s t).det) 0 :=
    (Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_of_hasDerivAt hd.self_of_nhds.velocity)
  refine ⟨s,h,hj,hw,?_,?_,?_⟩
  · filter_upwards [hd, hc.eventually (lt_mem_nhds hdet),
        h.motion.calibrated (leviCivita_compatible _ _ _ hg hi) h.start hp] with t h₁ h₂ hf
    refine ⟨?_, hf 0 0, h₂, h₁⟩
    intro hz
    have ha : pair (atPoint g (pos s t)) (vel s t) (frame s 1 t) = -1 := hf 0 1
    simp [hz, pair] at ha
  · rw [← ht]
    exact focusing _ _ _ hd.self_of_nhds hdet.ne' hpar
  · simpa only [ht, hj, det_one, mul_one] using true_area_limit _ _ _ hd hdet.ne' hpar


/-- The residual physical input. The flux is identified at the event
and obeys the local heat law on a metric pencil in each null direction. -/
def LocalHeat (g q : Field) (p : Pt) (T : Mat) (hbar G κ : ℝ) :=
  ∀ k, IsLightRay k → k ≠ 0 →
    ∃ (s : Path) (F : ℝ → ℝ), Pencil g q p k s ∧ F 0 = quad T k ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt F t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), heat κ F ε = hbar * κ / (2 * Real.pi) *
        (1 / (4 * hbar * G) * areaChange (expansion (J g s) (V g s)) ε)

/-- The metric supplies all geometric hypotheses of the screen argument. -/
theorem jacobson_of_metric (hg : gᵀ = g) (hi : g * q = 1) (hp : atPoint g p = eta)
    (T : Mat) (hT : T.IsSymm) (hbar G κ : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0) (hκ : κ ≠ 0)
    (h : LocalHeat g q p T hbar G κ) :
    ∃ f : ℝ, ric (LC g q) p + f • eta = (8 * Real.pi * G) • T := by
  unfold LocalHeat at h
  choose! s F hs using h
  have hs' := symmetries hg hi p
  refine jacobson_geometric_half_of_riemann _ T (ricci_symmetry hg hi p) hT
    hbar G κ hh hG hκ (rm g (LC g q) p) (fun a b c d => hs'.skew b a c d)
    (fun a b c d => ?_) (ricci_at hi hp) (fun k => J g (s k)) (fun k => V g (s k))
    (fun k => K g (LC g q) (s k)) F
    (fun k hk hn => (hs k hk hn).1.deviation hg hi hp) ?_ ?_
    (fun k hk hn => ((hs k hk hn).1.initial hp).2.2)
    (fun k hk hn => (hs k hk hn).2.1) (fun k hk hn => (hs k hk hn).2.2.1)
    (fun k hk hn => (hs k hk hn).2.2.2)
  · rw [hs'.pair a b d c, hs'.skew d c, hs'.pair c d]
  · intro k hk hn
    simp [((hs k hk hn).1.initial hp).1]
  · intro k hk hn
    simp [deformation, ((hs k hk hn).1.initial hp).2.1]

/-- Non-vacuity for arbitrary metrics. A tensor satisfying the null
equation admits continuous scalar fluxes matching the actual pencils.
This is a witness for the hypotheses, not a derivation of physical heat. -/
theorem heat_witness (hg : gᵀ = g) (hi : g * q = 1) (hp : atPoint g p = eta)
    (T : Mat) (hbar G κ f : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0)
    (hE : ric (LC g q) p + f • eta = (8 * Real.pi * G) • T) :
    LocalHeat g q p T hbar G κ := by
  intro k hk hn
  obtain ⟨s, h, hj, hw, _, hd, _⟩ := initial_focusing hg hi hp hk hn
  let θ := expansion (J g s) (V g s)
  let C := 8 * Real.pi * G
  have hc : C ≠ 0 := by unfold C; exact mul_ne_zero (by positivity) hG
  have he : quad (ric (LC g q) p) k = C * quad T k := by
    refine light_ray_relation _ T C (-f) ?_ k hk
    unfold C
    rw [← hE, neg_smul]
    abel
  have hz : θ 0 = 0 := by simp [θ, expansion, deformation, hw]
  let F (t : ℝ) := if t = 0 then quad T k else -(θ t / t) / C
  have hf : F 0 = quad T k := ite_eq_left rfl
  have hF : ContinuousAt F 0 := by
    rw [continuousAt_iff_punctured_nhds, hf]
    have hd' : HasDerivAt θ (-(C * quad T k)) 0 := by rwa [← he]
    have ht := (hasDerivAt_iff_tendsto_slope.mp hd').neg.div_const C
    rw [neg_neg, mul_comm C, mul_div_cancel_right₀ _ hc] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [F, ite_eq_right (show t ≠ 0 from ht), slope_def_field, hz, sub_zero, sub_zero]
  refine ⟨s, F, h, hf, ?_, Eventually.of_forall fun ε => ?_⟩
  · have hn' : (J g s 0).det ≠ 0 := by simp [hj]
    filter_upwards [expansion_continuous_near _ _ _ (h.deviation hg hi hp) hn'] with t ht
    by_cases h₀ : t = 0
    · rwa [h₀]
    · have hc' : ContinuousAt θ t := ht
      refine ((hc'.div continuousAt_id h₀).neg.div_const C).congr ?_
      filter_upwards [eventually_ne_nhds h₀] with r hr
      exact (ite_eq_right hr).symm
  · have hm : (fun t => t * F t) = fun t => (-1 / C) * θ t := by
      funext t
      by_cases h₀ : t = 0
      · simp [h₀, hz]
      · simp only [F, ite_eq_right h₀]
        field_simp
    change heat κ F ε = _ * (_ * areaChange θ ε)
    rw [heat, hm, intervalIntegral.integral_const_mul, areaChange]
    unfold C
    field_simp
    ring

end
end Theory.Rays
