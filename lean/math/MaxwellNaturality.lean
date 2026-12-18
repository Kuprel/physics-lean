import math.MaxwellOrientation

/-!
# Naturality of the two Maxwell evolution equations
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
def LocalEvolution (F : Frame) (j D B : Triplet) (p : Event) :=
  RegularAt D p ∧ RegularAt B p ∧ EvolutionAt F j D B p

variable {F E : Frame} {φ : Transition} {p : Event} {σ : ℝ}
  {D B D' B' j j' u v : Triplet}

theorem RegularAt.scale (h : RegularAt u p) (r : ℝ) : RegularAt (r • u) p :=
  fun i => (h i).const_smul r

theorem diff_scale (h : RegularAt u p) (r : ℝ) (d) :
    eval3 (diff d (r • u)) p = r • eval3 (diff d u) p := by
  ext i
  change fderiv ℝ (r • u i) p d = _
  rw [fderiv_const_smul ((h i).differentiableAt (by simp))]
  rfl

theorem rot_scale (h : RegularAt u p) (r : ℝ) :
    eval3 (rot (r • u)) p = r • eval3 (rot u) p := by
  rw [eval_rot,eval_rot]
  simp_rw [diff_scale h,map_smul,Finset.smul_sum]

theorem component_eq (h : ∀ᶠ q in 𝓝 p, eval3 u q = eval3 v q) :
    ∀ i, u i =ᶠ[𝓝 p] v i := fun i => h.mono fun _ e => congrFun e i

theorem MetricChange.constitutive (h : MetricChange F E φ σ p) {x y : Space}
    (e : x = (jac φ p.2).adjugate *ᵥ y) :
    F.G p *ᵥ x = σ • (jac φ p.2)ᵀ *ᵥ (E.G (liftSpace φ p) *ᵥ y) := by
  rw [e,mulVec_mulVec,Frame.G,gram_change (F.inv _) (E.inv _) h.1 h.2,
    smul_mulVec,mulVec_mulVec]
  rfl

theorem MetricChange.electric (h : MetricChange F E φ σ p) {x y : Space}
    (e : x = σ • (jac φ p.2).adjugate *ᵥ y) :
    F.G p *ᵥ x = (jac φ p.2)ᵀ *ᵥ (E.G (liftSpace φ p) *ᵥ y) := by
  rw [e,mulVec_smul,h.constitutive rfl,smul_smul,
    sign_squared (metric_nonsingular (F.inv _) (E.inv _) h.1) h.2,one_smul]

theorem change_B (h : ∀ᶠ q in 𝓝 p, MetricChange F E φ σ q)
    (b : ∀ᶠ q in 𝓝 p, eval3 B q = (jac φ q.2).adjugate *ᵥ eval3 B' (liftSpace φ q)) :
    ∀ i, apply3 F.G B i =ᶠ[𝓝 p] (σ • pullForm φ (apply3 E.G B')) i := by
  apply component_eq
  filter_upwards [h,b] with q hq eq
  change _ = σ • eval3 (pullForm φ (apply3 E.G B')) q
  rw [eval_apply3,eval_form,eval_apply3,hq.constitutive eq]

theorem change_D (h : ∀ᶠ q in 𝓝 p, MetricChange F E φ σ q)
    (d : ∀ᶠ q in 𝓝 p, eval3 D q = σ • (jac φ q.2).adjugate *ᵥ eval3 D' (liftSpace φ q)) :
    ∀ i, apply3 F.G D i =ᶠ[𝓝 p] pullForm φ (apply3 E.G D') i := by
  apply component_eq
  filter_upwards [h,d] with q hq eq
  rw [eval_apply3,eval_form,eval_apply3,hq.electric eq]

/-- A pointwise implication on germs. The hypotheses on an overlap
concern only the metric and the values of flux and current densities. -/
theorem naturality (hφ : ContDiffAt ℝ ∞ φ p.2)
    (h : ∀ᶠ q in 𝓝 p, MetricChange F E φ σ q)
    (d : ∀ᶠ q in 𝓝 p, eval3 D q = σ • (jac φ q.2).adjugate *ᵥ eval3 D' (liftSpace φ q))
    (b : ∀ᶠ q in 𝓝 p, eval3 B q = (jac φ q.2).adjugate *ᵥ eval3 B' (liftSpace φ q))
    (s : eval3 j p = σ • (jac φ p.2).adjugate *ᵥ eval3 j' (liftSpace φ p))
    (e : LocalEvolution E j' D' B' (liftSpace φ p)) :
    LocalEvolution F j D B p := by
  obtain ⟨hd,hb,a,f⟩ := e
  have de : ∀ i, D i =ᶠ[𝓝 p] (σ • pullFlux φ D') i :=
    component_eq (d.mono fun q eq => by rw [eq,← eval_flux]; rfl)
  have be : ∀ i, B i =ᶠ[𝓝 p] pullFlux φ B' i :=
    component_eq (b.mono fun q eq => by rw [eq,eval_flux])
  have re := (E.smooth_G.at_point _).apply hd
  have rh := (E.smooth_G.at_point _).apply hb
  have rp : RegularAt (pullForm φ (apply3 E.G B')) p :=
    (coframe_smooth hφ).apply (compose3_smooth hφ rh)
  refine ⟨((regular_pull hφ hd).scale σ).congr de,(regular_pull hφ hb).congr be,?_,?_⟩
  · rw [diff_local de,diff_scale (regular_pull hφ hd),time_pull hφ hd,
      rot_local (change_B h b),rot_scale rp,curl_pull hφ rh,a,s,mulVec_sub,smul_sub]
  rw [diff_local be,time_pull hφ hb,rot_local (change_D h d),curl_pull hφ re,
    f,mulVec_neg]


end
end Theory.CurvedMaxwell
