import math.OpticalLocal
import math.OpticalComponents

/-!
# Uniform error control on compact causal regions in a wave chart
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

namespace Chart
variable (C : Chart) {S : Fn} {A : ℕ → Two} {D : Set Event} {m : ℕ}

/-- The portion of D reached from the initial slice within the chart. -/
def Reached (D : Set Event) (a : ℝ) (b : Event) : Prop :=
  b ∈ D ∧ (b.1 ≠ a → Nonempty (Cut C.frame.cone a b D))

theorem reached_normal {a : ℝ} {b : Event} (hb : b ∈ D)
    (h : b.1 ≠ a → Nonempty (NormalCone C.frame.cone a b D)) : C.Reached D a b :=
  ⟨hb,fun hba => (h hba).map fun v => v.cut C.frame.scaling hba.symm⟩

def Trace (D : Set Event) (a : ℝ) (U V : TensorField) :=
  ∀ p ∈ D, p.1 = a → U p = V p

/-- Compare the long packet with the exact field. Three powers of
wavelength pay for the three spatial derivatives in the energy estimate. -/
theorem comparison (hk : IsCompact D) (a : ℝ) (h : C.Hierarchy D S A (m+3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ V, C.VacuumOn D V →
      Trace D a (tensor (packet S A (m+3) ε θ)) V →
      ∀ b, C.Reached D a b → ∀ i j,
        |tensor (packet S A (m+3) ε θ) b i j - V b i j| ≤ M*ε^m := by
  let χ := cutoff hk isOpen_univ (subset_univ D)
  have hl (p) := (C.pos p).ne'
  let u := defect C.frame C.l (tensor (A (m+3)))
  have hu : ∀ i, ContDiff ℝ ∞ (u i) :=
    defect_smooth _ _ _ hl (tensor_smooth _) (tensor_skew (h.skew _ le_rfl))
  obtain ⟨R,hr⟩ := hk.exists_bound_of_continuousOn
    (continuous_fst.sub (continuous_const (y:=a))).continuousOn
  obtain ⟨B,hB,src⟩ := carrier_cap S χ hu a R m 3
  obtain ⟨L,hL,response⟩ := local_stability C.frame.smooth_operator
    (fun p _ => C.frame.causal p) a R χ
  obtain ⟨P,hP,tens⟩ := component_bound C.frame hk
  refine ⟨P*(L*B),by positivity,fun ε he h1 θ V hv h0 b hb i j => ?_⟩
  let U := tensor (packet S A (m+3) ε θ)
  have hs := tensor_skew (C.packet_alternating h ε θ)
  have eq := energy_equation C.frame C.l U hl (tensor_smooth _) hs
  let f : Sextet := fun i => realize (oscillation S ε θ (m+3)) * u i
  have hf (i) : ContDiff ℝ ∞ (f i) := (regular _).mul (hu i)
  have heq (p) (hp : p ∈ D) : EvolvesAt C.frame.operator f (state C.frame U) p := by
    intro k
    rw [eq,Pi.add_apply]
    exact congrArg (_ + ·) (C.defect_at h hp he.ne' θ k)
  have he0 (p) (hp : p ∈ D) (ht : p.1 = a) := state_congr C.frame (h0 p hp ht)
  have hr' : |b.1-a| ≤ R := by simpa [Real.norm_eq_abs] using hr b hb.1
  have e := response (mul_nonneg hB (pow_nonneg he.le m)) hf
    (state_smooth _ _ (tensor_smooth _) hs) (state_smooth _ _ hv.smooth hv.skew)
    (src ε he h1 θ) heq (fun _ hp => C.vacuum_evolves hv hp) he0 b hb.1 hr' hb.2
  rw [mul_assoc P,mul_assoc L]
  exact tens b hb.1 (by positivity) hs hv.skew e i j

end Chart

end
end Theory.WKB
