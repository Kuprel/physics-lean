import FromAxioms.DiracCauchy

/-!
# Total Dirac current on spacelike Cauchy surfaces

Write the surface as a global graph in an inertial frame. We use just
the Cauchy property for complete null lines crossing the time axis.
Compactness of the sphere promotes escape along each ray to uniform
escape outside the support of a solution with localized initial data.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

/-- Each radial null line in either time direction meets the graph. -/
structure CauchyGraph (g : X → ℝ) : Prop where
  regular : ContDiff ℝ 1 g
  slope : Spacelike g
  null : ∀ u : X, ‖u‖ = 1 → ∀ a : ℝ,
    (∃ r : ℝ, g (r • u) = a + r) ∧ (∃ r : ℝ, g (r • u) = a - r)

namespace CauchyGraph
variable {g : X → ℝ} (h : CauchyGraph g)
include h

theorem ray {u : X} (hu : ‖u‖ = 1) {r s : ℝ} (hrs : r ≤ s) :
    |g (s • u) - g (r • u)| ≤ s - r := by
  have he := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.regular.differentiable one_ne_zero x)
    (fun x _ => (h.slope x).le) (mem_univ (r • u)) (mem_univ (s • u))
  rwa [one_mul,← sub_smul,norm_smul,hu,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr hrs),
    Real.norm_eq_abs] at he

theorem escape (R : ℝ) {u : X} (hu : ‖u‖ = 1) :
    ∃ r : ℝ, R + |g (r • u)| < r := by
  obtain ⟨r,hr⟩ := (h.null u hu (-R-1)).1
  obtain ⟨s,hs⟩ := (h.null u hu (R+1)).2
  have hp := (abs_le.mp (h.ray hu (le_max_left r s))).2
  have hn := (abs_le.mp (h.ray hu (le_max_right r s))).1
  refine ⟨max r s,?_⟩
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor <;> linarith

theorem uniform_escape (R : ℝ) :
    ∃ B : ℝ, ∀ x : X, B < ‖x‖ → R + |g x| < ‖x‖ := by
  let U := fun b : ℝ => {u : X | ∃ r ≤ b, R + |g (r • u)| < r}
  have ho (b : ℝ) : IsOpen (U b) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨r,hr,he⟩
    have hc : Continuous (fun x : X => R + |g (r • x)|) :=
      continuous_const.add (h.regular.continuous.comp (continuous_id.const_smul r)).abs
    exact mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds he)
      (fun v hv => ⟨r,hr,hv⟩)
  have hcov : Metric.sphere (0:X) 1 ⊆ ⋃ b, U b := by
    intro u hu
    rw [Metric.mem_sphere,dist_zero_right] at hu
    obtain ⟨r,hr⟩ := h.escape R hu
    exact mem_iUnion.mpr ⟨r,r,le_rfl,hr⟩
  have hm : Monotone U := by
    rintro a b hab u ⟨r,hr,he⟩
    exact ⟨r,hr.trans hab,he⟩
  obtain ⟨b,hb⟩ := (isCompact_sphere (0:X) 1).elim_directed_cover U ho hcov hm.directed_le
  refine ⟨max 0 b,fun x hx => ?_⟩
  have hp := (le_max_left _ _).trans_lt hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖x‖⁻¹ • x from rfl,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']
  obtain ⟨r,hr,he⟩ := hb (show u ∈ Metric.sphere (0:X) 1 by simpa [Metric.mem_sphere] using hu)
  have hv := h.ray hu (hr.trans ((le_max_right 0 b).trans hx.le))
  rw [show ‖x‖ • u = x from smul_inv_smul₀ hp.ne' x] at hv
  have := abs_sub_abs_le_abs_sub (g x) (g (r • u))
  linarith
end CauchyGraph


def flux (ψ : Field) (g : X → ℝ) := ∫ x, surface ψ g 1 x

namespace Solution
variable {m : ℝ} {ψ : Field} {g : X → ℝ} (h : Solution m ψ)
include h

theorem total_flux (hi : HasCompactSupport (fun x => ψ (0,x))) (hg : CauchyGraph g) :
    Integrable (surface ψ g 1) ∧ flux ψ g = ∫ x, ‖ψ (0,x)‖^2 := by
  obtain ⟨R,hR⟩ := hi.isCompact.isBounded.subset_closedBall 0
  have h0 : ∀ x, R < ‖x‖ → ψ (0,x) = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport (f := fun x => ψ (0,x))
    exact fun ha => hx.not_ge (by simpa [Metric.mem_closedBall] using hR ha)
  obtain ⟨B,hB⟩ := hg.uniform_escape R
  let K := Metric.closedBall (0:X) B
  have hk : IsCompact K := isCompact_closedBall _ _
  have hz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : X) (hx : x ∉ K) :
      ψ (stepTo g s x) = 0 := by
    have hle := hB x (by simpa [K,Metric.mem_closedBall] using hx)
    apply h.exterior h0 (t := s * g x)
    rw [abs_mul,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (by gcongr; exact mul_le_of_le_one_left (abs_nonneg _) hs.2) hle
  have hz1 (x : X) (hx : x ∉ K) : surface ψ g 1 x = 0 := by
    simp only [surface,rho,j,hz 1 (right_mem_Icc.mpr zero_le_one) x hx]
    simp [density]
  have hz0 (x : X) (hx : x ∉ K) : rho ψ (0,x) = 0 := by
    have he := hz 0 (left_mem_Icc.mpr zero_le_one) x hx
    simp only [stepTo,zero_mul] at he
    simp [rho,density,he]
  refine ⟨(h.surface_cont hg.regular 1).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hk hz1),?_⟩
  have he := h.graph_flux hg.regular hk (fun s hs i x hx => by
    simp [swept,j,hz s (Ioo_subset_Icc_self hs) x hx])
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz0] at he
  exact he

theorem surface_independence (hi : HasCompactSupport (fun x => ψ (0,x)))
    {f : X → ℝ} (hf : CauchyGraph f) (hg : CauchyGraph g) : flux ψ f = flux ψ g :=
  (h.total_flux hi hf).2.trans (h.total_flux hi hg).2.symm
end Solution


end
end FromAxioms.DiracHamiltonian
