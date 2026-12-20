import math.EventEchoMetric

/-!
# A comparison between receivers tests the radial null inequality

Ordering by the crossing with the line through the photon sphere
orders the radii, even in a sparse survey. This comparison uses no
derivatives of observed functions. With dense sampling it is both
necessary and sufficient on the reconstructed region.
-/
namespace Theory.EventGeometry.Spherical.Radial.Echo
noncomputable section
open Real Set Filter Topology Optics

variable {G : Exterior} {U : Factor G} {F B : Flash G} {L M : Tables}
variable {I : Type*} {P : I → Tables}

def Ordered (P : I → Tables) := ∀ i j, rim (P i) < rim (P j) → weight (P j) ≤ weight (P i)

namespace Observed
variable (v : Observed L U F) (w : Observed M U B)
include v w

theorem increasing (p : F.x < B.x) : rim L < rim M := by
  have l := (G.hp.trans F.above).le
  have m := (G.hp.trans B.above).le
  have a := sub_pos.mpr (G.anti G.hp.le l F.above)
  have b := sub_pos.mpr (G.anti G.hp.le m B.above)
  have c := sub_pos.mpr (G.anti l m p)
  have d : rim L * (G.A G.p - G.A F.x) = G.Q F.x := (eq_div_iff a.ne').mp v.rim_eq
  have e := (G.strict_support l p).2
  rw [Exterior.line] at e
  have n := mul_lt_mul_of_pos_right v.bracket.2 c
  rw [w.rim_eq,lt_div_iff₀ b]
  unfold Exterior.Q at d e ⊢
  linarith only [n,d,e]

theorem order : rim L < rim M ↔ F.o < B.o := by
  rw [← sq_lt_sq₀ (radial_pos (F.inner.trans F.span)).le (radial_pos (B.inner.trans B.span)).le]
  change rim L < rim M ↔ F.x < B.x
  refine ⟨fun h => ?_,v.increasing w⟩
  rcases lt_trichotomy F.x B.x with l|e|l
  · exact l
  · rw [v.rim_eq,w.rim_eq,e] at h
    exact (lt_irrefl _ h).elim
  · exact False.elim (h.not_ge (w.increasing v l).le)

theorem comparison (k : AntitoneOn U.D (Ici (√G.p))) (a : rim L < rim M) :
    weight M ≤ weight L := by
  rw [v.scale,w.scale]
  exact mul_le_mul_of_nonneg_right (k F.outer.le B.outer.le ((v.order w).mp a).le)
    (G.rising _ G.hp.le).le

end Observed

theorem test :
    AntitoneOn U.D (Ici (√G.p)) ↔ ∀ r ≥ √G.p, 0 ≤ U.density r + U.pressure r := by
  have a (r : ℝ) (h : √G.p ≤ r) := U.deriv r ((Optics.peak G).trans_le h)
  constructor
  · intro k r b
    rw [U.radial_null ((Optics.peak G).trans_le b)]
    have e : derivWithin U.D (Ici (√G.p)) r ≤ 0 := k.derivWithin_nonpos
    rw [(a r b).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ b)] at e
    linarith only [e]
  · intro k
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun r h => (a r h).continuousAt.continuousWithinAt
    · exact fun r h => (a r (interior_subset h)).differentiableAt.differentiableWithinAt
    intro r h
    have b : √G.p ≤ r := interior_subset h
    rw [(a r b).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      ((U.radial_null ((Optics.peak G).trans_le b)).mp (k r b))

namespace Survey
variable (f : Survey P U)
include f

theorem antitone (h : Ordered P) : AntitoneOn U.D (Ici (√G.p)) := by
  intro x a y b v
  rcases v.eq_or_lt with rfl|t
  · exact le_rfl
  by_contra! m
  obtain ⟨z,l,r⟩ := exists_between m
  have c (x : ℝ) (h : √G.p ≤ x) := (U.deriv x ((Optics.peak G).trans_le h)).continuousAt
  obtain ⟨i,li,hi⟩ := f.near a (inter_mem ((c x a).preimage_mem_nhds (gt_mem_nhds l))
    (gt_mem_nhds t))
  obtain ⟨j,lj,hj⟩ := f.near b (inter_mem ((c y b).preimage_mem_nhds (lt_mem_nhds r))
    (lt_mem_nhds hi))
  have e : radius P i < radius P j := hj
  have k : U.D (radius P i) < U.D (radius P j) := lt_trans (show U.D _ < z from li) lj
  simp only [f.distance] at e k
  have d := h i j (((f.fits i).order (f.fits j)).mpr e)
  rw [(f.fits j).scale,(f.fits i).scale] at d
  exact (mul_lt_mul_of_pos_right k (G.rising _ G.hp.le)).not_ge d

theorem null_iff :
    Ordered P ↔ ∀ r ≥ √G.p, 0 ≤ U.density r + U.pressure r := by
  rw [← test]
  exact ⟨f.antitone,fun h i j => (f.fits i).comparison (f.fits j) h⟩

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Echo
