import math.EventLocalClocks

/-!
# Interpolation using the vertical tide

The index is arbitrary. Limits use neighborhoods of the observed
label. The reference label is 1 in the calibrated units and need
not itself occur in the data.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital

variable {I : Type*} (P : I → Snapshot)

def atTag (v : Snapshot → ℝ) (t : ℝ) :=
  limUnder (comap (fun i => tag (P i)) (𝓝 t)) (fun i => v (P i))
def change (t : ℝ) := (2*atTag P variation t)⁻¹
def relative (t : ℝ) := exp (∫ u in (1:ℝ)..t, change P u)

namespace Survey
variable {G : Exterior} {U : Factor G} {P : I → Snapshot} {t : ℝ}
  (f : Survey P U) (s : ContinuousOn G.J (Ioi G.p))
include f

theorem hits (p : 0 < t) {V : Set ℝ} (b : V ∈ 𝓝 t) :
    ∃ i, tag (P i) ∈ V := by
  obtain ⟨x,a,rfl⟩ := G.unlabel p
  have d := (G.grad a.le).continuousAt.preimage_mem_nhds b
  obtain ⟨_,u,m,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
  obtain ⟨i,l⟩ := f.dense x u a.le m.2
  refine ⟨i,?_⟩
  rw [f.label]
  exact k ⟨m.1.trans l.1,l.2⟩

theorem extend (p : 0 < t) {v : Snapshot → ℝ} {w : ℝ → ℝ}
    (h : ∀ i, v (P i) = w (tag (P i))) (c : ContinuousAt w t) : atTag P v t = w t := by
  have : (comap (fun i => tag (P i)) (𝓝 t)).NeBot :=
    comap_neBot_iff.mpr fun _ b => f.hits p b
  apply Tendsto.limUnder_eq
  exact (c.tendsto.comp (tendsto_comap (f:=fun i => tag (P i)))).congr'
    (Eventually.of_forall fun i => (h i).symm)

theorem values_at (p : 0 < t) :
    atTag P slope t = U.D (G.orbitAt t) * G.A (G.inverseLabel t) ∧
    atTag P intercept t = U.D (G.orbitAt t) * G.Q (G.inverseLabel t) := by
  have b := (G.hp.trans (G.inverse_values p).1).le
  have d := (U.deriv _ ((Optics.peak G).trans (G.beyond_photon p))).continuousAt.comp
    (G.orbit_deriv p).continuousAt
  have c := G.inverse_cont p
  constructor
  · apply f.extend p (w:=fun u => U.D (G.orbitAt u) * G.A (G.inverseLabel u))
    · intro i
      rw [f.label,G.orbit_at (f.outer i),G.at_label (f.outer i)]
      exact (f.values i).1
    exact d.mul ((G.second _ b).continuousAt.comp c)
  · apply f.extend p (w:=fun u => U.D (G.orbitAt u) * G.Q (G.inverseLabel u))
    · intro i
      rw [f.label,G.orbit_at (f.outer i),G.at_label (f.outer i)]
      exact (f.values i).2
    exact d.mul ((G.intercept_deriv b).continuousAt.comp c)

theorem continuous_slope (p : 0 < t) : ContinuousAt (atTag P slope) t := by
  have d := (U.deriv _ ((Optics.peak G).trans (G.beyond_photon p))).continuousAt.comp
    (G.orbit_deriv p).continuousAt
  have c := (G.second _ (G.hp.trans (G.inverse_values p).1).le).continuousAt.comp (G.inverse_cont p)
  exact (d.mul c).congr ((eventually_gt_nhds p).mono fun _ v => (f.values_at v).1.symm)

theorem continuous_intercept (p : 0 < t) : ContinuousAt (atTag P intercept) t := by
  have d := (U.deriv _ ((Optics.peak G).trans (G.beyond_photon p))).continuousAt.comp
    (G.orbit_deriv p).continuousAt
  have c := (G.intercept_deriv (G.hp.trans (G.inverse_values p).1).le).continuousAt.comp (G.inverse_cont p)
  exact (d.mul c).congr ((eventually_gt_nhds p).mono fun _ v => (f.values_at v).2.symm)

include s

theorem speed (p : 0 < t) : atTag P variation t = G.speed t :=
  f.extend p f.rate (G.smooth_speed s p)

theorem continuous_change (p : 0 < t) : ContinuousAt (change P) t := by
  have c := (G.smooth_speed s p).congr ((eventually_gt_nhds p).mono fun _ v => (f.speed s v).symm)
  have w : 0 < atTag P variation t := (f.speed s p).symm ▸ G.speed_pos p
  exact ((continuousAt_const (y:=(2:ℝ))).mul c).inv₀ (mul_pos (by norm_num) w).ne'

theorem ratios (p : 0 < t) : relative P t = G.orbitAt t / G.reference := by
  have a := (convex_Ioi (0:ℝ)).isPreconnected.ordConnected.uIcc_subset
    (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr one_pos) p
  have v (u : ℝ) (b : u ∈ uIcc 1 t) :
      HasDerivAt (fun x => log (G.orbitAt x)) (change P u) u := by
    rw [change,f.speed s (a b)]
    exact G.log_deriv (a b)
  have m : ContinuousOn (change P) (uIcc 1 t) :=
    fun _ b => (f.continuous_change s (a b)).continuousWithinAt
  rw [relative,intervalIntegral.integral_eq_sub_of_hasDerivAt v m.intervalIntegrable,
    exp_sub,exp_log (G.orbit_pos p),exp_log (G.orbit_pos one_pos)]
  rfl

theorem ratio (i j : I) :
    relative P (tag (P i))/relative P (tag (P j)) = √(f.x i) / √(f.x j) := by
  rw [f.label,f.label,f.ratios s (G.label_pos (f.outer i)),f.ratios s (G.label_pos (f.outer j)),
    G.orbit_at (f.outer i),G.orbit_at (f.outer j),div_div_div_cancel_right₀ G.ref_pos.ne']

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Clocks
