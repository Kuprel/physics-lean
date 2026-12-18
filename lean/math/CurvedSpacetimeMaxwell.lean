import math.MaxwellFieldStrength

/-!
# The Maxwell Cauchy theorem on an orthogonally sliced spacetime
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
open CauchyEvolution
/-- The scalar gauge change may live on a smaller open set than the chart. -/
theorem gauge_at {p : Event} {A : OneForm} {χ : Scalar}
    (h : ∀ i, ContDiffAt ℝ ∞ (A i) p) (k : ContDiffAt ℝ ∞ χ p) :
    curvature (shift A χ) p = curvature A p := by
  have d (i) : ContDiffAt ℝ ∞ (der4 i χ) p :=
    (k.fderiv_right (by simp)).clm_apply contDiffAt_const
  have t (i j) : der4 i (der4 j χ) p =
      fderiv ℝ (fderiv ℝ χ) p (basis4 i) (basis4 j) := by
    have r := ((k.fderiv_right (show ∞ + 1 ≤ (∞:ℕ∞ω) by simp)).differentiableAt
      (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (basis4 j) p)
    unfold der4 dir
    rw [r.fderiv]
    simp
  have e (i j) : der4 i (shift A χ j) p = der4 i (A j) p + der4 i (der4 j χ) p := by
    rw [shift,der4,dir,fderiv_add ((h j).differentiableAt (by simp))
      ((d j).differentiableAt (by simp))]
    rfl
  ext i j
  simp only [curvature,of_apply,e,t]
  rw [(k.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq (basis4 i) (basis4 j)]
  ring

def GaugeInvariant (U : TensorField) :=
  ∀ p A χ, (∀ i, ContDiffAt ℝ ∞ (A i) p) → ContDiffAt ℝ ∞ χ p →
    U p = curvature A p → U p = curvature (shift A χ) p

theorem gauge_invariant (U : TensorField) : GaugeInvariant U :=
  fun _ _ _ h k e => e.trans (gauge_at h k).symm

variable {X : Type} [MetricSpace X]

namespace Geometry
variable (G : Geometry X) {s r : G.Current} {a : ℝ} {d c : X → Flux}
  {u v : ℝ × X → Flux}

/-- The field is unique among all coordinate-compatible alternating
tensors. Its value depends only on the initial fluxes on the base
of the causal shadow and the spatial current inside the shadow. -/
theorem curved_spacetime_maxwell (H : G.Cauchy) (hd : G.Admissible s a d) :
    ∃ U, G.FieldStrength s a d U ∧
      (∀ V, G.FieldStrength s a d V → V = U) ∧
      (∀ i, div (G.D i (G.decode U)) = s.ρ i ∧ div (G.B i (G.decode U)) = 0) ∧
      (∀ i, GaugeInvariant (U i)) ∧
      ∀ (p : ℝ × X) (r : G.Current) c V, G.FieldStrength r a c V →
        (∀ q ∈ H.S.shadow a p, G.CurrentEqual s r q) →
        (∀ x, (a,x) ∈ H.S.shadow a p → d x = c x) →
        ∀ i, p ∈ (G.patch i).e.source → U i ((G.patch i).e p) = V i ((G.patch i).e p) := by
  obtain ⟨U,h,uniq⟩ := (G.unique_tensor H s a d).mp hd
  exact ⟨U,h,uniq,G.constraints h,fun _ => gauge_invariant _,
    fun p _ _ _ hv => G.tensor_speed H p h hv⟩

end Geometry

end
end Theory.CurvedMaxwell
