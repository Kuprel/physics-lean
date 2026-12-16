import FromAxioms.MovingGraph
import FromAxioms.EntropyResolvent

/-!
# Relative entropy as an integral of projection deficits

At parameter r the scaled graph is the closed real span of
(√r BΩ, B*ψ) for B in the complementary algebra. The evaluation
vector v is (ψ,0). Projecting v onto the graph and dividing the
squared norm by r gives the variational resolvent. The identity in
the opposite algebra supplies the orthogonal vector (ψ,-√r Ω).
Its two scalar products give a state-independent upper bound.

When the right algebra shrinks its complement grows. The graph
then grows and the deficit decreases pointwise in r.
-/
namespace FromAxioms.CutEntropy
open Topology Filter Set Real
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]

theorem projected_le {K : Submodule ℝ E} [K.HasOrthogonalProjection] {v z : E}
    (hz : v-z ∈ Kᗮ) : ‖K.starProjection v‖ ≤ ‖z‖ := by
  have e := (K.starProjection_apply_eq_zero_iff).mpr hz
  rw [map_sub,sub_eq_zero] at e
  rw [e]
  exact K.norm_starProjection_apply_le _

theorem projected_mono {K L : Submodule ℝ E} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (h : K ≤ L) (v : E) :
    ‖K.starProjection v‖ ≤ ‖L.starProjection v‖ := by
  apply projected_le
  exact (Submodule.mem_orthogonal K _).mpr fun y hy =>
    (Submodule.mem_orthogonal L _).mp (Submodule.sub_starProjection_mem_orthogonal v) y (h hy)

theorem projected_max {K : Submodule ℝ E} [K.HasOrthogonalProjection]
    {v z : E} {r : ℝ} (hr : 0 < r) (hv : ‖v‖ = 1)
    (hz : z ∈ Kᗮ) (vz : ⟪v,z⟫ = 1) (zz : ‖z‖^2 = 1+r) :
    ‖K.starProjection v‖^2/r ≤ 1/(1+r) := by
  let c := 1/(1+r)
  have e : v-(v-c • z) ∈ Kᗮ := by rw [sub_sub_cancel];exact Submodule.smul_mem _ _ hz
  have h := pow_le_pow_left₀ (norm_nonneg _) (projected_le e) 2
  rw [norm_sub_sq_real,hv,real_inner_smul_right,vz,norm_smul,mul_pow,zz,
    Real.norm_of_nonneg (show 0 ≤ c by unfold c;positivity)] at h
  rw [div_le_iff₀ hr]
  apply h.trans
  unfold c
  exact le_of_eq (by field_simp;ring)

structure Graphs (X E : Type*) [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  v : X → E
  fixed : Continuous v
  unit : ∀ x, ‖v x‖ = 1
  K : ℝ → Param → X → Submodule ℝ E
  project : ∀ t r x, (K t r x).HasOrthogonalProjection
  direct : ∀ t r, Core (K t r)
  dual : ∀ t r, Core (fun x => (K t r x)ᗮ)
  nested : ∀ t u, t ≤ u → ∀ r x, K t r x ≤ K u r x
  identity : ∀ t r x, ∃ z ∈ (K t r x)ᗮ, ⟪v x,z⟫ = 1 ∧ ‖z‖^2 = 1+(r:ℝ)

namespace Graphs
attribute [local instance] project
variable (G : Graphs X E)

def deficit (x : X) (t : ℝ) (r : Param) :=
  1/(1+(r:ℝ)) - ‖(G.K t r x).starProjection (G.v x)‖^2/(r:ℝ)

theorem nonneg (x : X) (t : ℝ) (r : Param) : 0 ≤ G.deficit x t r := by
  obtain ⟨z,hz,vz,zz⟩ := G.identity t r x
  exact sub_nonneg.mpr (projected_max r.property (G.unit x) hz vz zz)

theorem decreasing (x : X) {t u : ℝ} (h : t ≤ u) (r : Param) :
    G.deficit x u r ≤ G.deficit x t r :=
  sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (projected_mono (G.nested t u h r x) _) _) r.property.le)

theorem continuous (t : ℝ) (r : Param) : Continuous (fun x => G.deficit x t r) :=
  continuous_const.sub ((((G.direct t r).evaluate (G.dual t r) G.fixed).norm.pow 2).div_const _)
end Graphs
end
end FromAxioms.CutEntropy
