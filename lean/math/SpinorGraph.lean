import math.SpinorCutoff

/-!
# The graph on smooth compactly supported spinors

Extend the adjoint identity from compactly supported packets to all
Schwartz packets by pairing with L² vectors before passing to the limit.
-/
namespace Theory.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv
open Submodule

def embed : Packet →L[ℂ] Space := toLpCLM ℂ S 2 volume

theorem embed_ae (φ : Packet) : (embed φ : X → S) =ᵐ[volume] φ :=
  φ.coeFn_toLp two_ne_zero volume

def operator (A : Coeff) : Packet →L[ℂ] Packet :=
  postcompCLM A.mass + ∑ i, (-I) •
    ((postcompCLM (A.velocity i)).comp (lineDerivOpCLM ℂ Packet (basis i)))

theorem op_eq (A : Coeff) (φ : Packet) : operator A φ = h A φ := by
  simp [operator,h]

def graph (A : Coeff) : Submodule ℂ (Space × Space) where
  carrier := {p | ∃ φ : Packet, HasCompactSupport (φ : X → S) ∧ (embed φ,embed (operator A φ)) = p}
  zero_mem' := ⟨0,by exact HasCompactSupport.zero,by simp⟩
  add_mem' := by
    rintro _ _ ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
    exact ⟨φ+ψ,hφ.add hψ,by simp⟩
  smul_mem' := by
    rintro c _ ⟨φ,hφ,rfl⟩
    exact ⟨c • φ,hφ.smul_left (f := fun _ => c),by simp⟩

theorem member (A : Coeff) (φ : Packet) (hp : HasCompactSupport (φ : X → S)) :
    (embed φ,embed (h A φ)) ∈ graph A := ⟨φ,hp,by rw [op_eq]⟩

theorem dense_graph (A : Coeff) : Dense {x | ∃ y, (x,y) ∈ graph A} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨g,hg,hs,he⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (by norm_num) (Lp.memLp f) hε
  let φ := hg.toSchwartzMap hs
  refine ⟨embed φ,⟨_,member A φ hg⟩,?_⟩
  have h : (f : X → S) - (embed φ : X → S) =ᵐ[volume] (f : X → S) - g :=
    EventuallyEq.rfl.sub (embed_ae φ)
  rw [Metric.mem_closedBall',Lp.dist_def,eLpNorm_congr_ae h]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hε.le)

theorem pairing (φ : Packet) (x : Space) :
    ⟪embed φ,x⟫_ℂ = ∫ q, ⟪φ q,x q⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae φ] with q hq
  rw [hq]

theorem weak_limit (φ : Packet) (ψ : ℕ → Packet) (x : Space)
    {b : X → ℝ} (hb : MemLp b 2 volume) (he : ∀ n q, ‖ψ n q‖ ≤ b q)
    (hl : ∀ q, ∀ᶠ n in atTop, ψ n q = φ q) :
    Tendsto (fun n => ⟪embed (ψ n),x⟫_ℂ) atTop (𝓝 ⟪embed φ,x⟫_ℂ) := by
  simp_rw [pairing]
  refine tendsto_integral_of_dominated_convergence (fun q => b q * ‖x q‖) ?_
    (hb.integrable_mul (Lp.memLp x).norm) ?_ ?_
  · exact fun n => (ψ n).continuous.aestronglyMeasurable.inner (Lp.stronglyMeasurable x).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun q => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (he n q) (norm_nonneg _))
  · exact ae_of_all _ fun q => tendsto_const_nhds.congr'
      ((hl q).mono fun n hn => by simp only [hn])


theorem test_all {A : Coeff} {x y : Space} (hp : (x,y) ∈ (graph A).adjoint)
    (φ : Packet) : ⟪embed (h A φ),x⟫_ℂ = ⟪embed φ,y⟫_ℂ := by
  have he (n : ℕ) := sub_eq_zero.mp ((mem_adjoint_iff _ _).mp hp _ _
    (member A (cut φ n) (compact_cut φ n)))
  have hy := weak_limit φ (cut φ) y (φ.memLp 2 two_ne_zero volume).norm (cut_le φ)
    (fun q => (stable φ q).mono fun _ hn => hn.eq_of_nhds)
  obtain ⟨M,hM⟩ := h_le A
  have hx := weak_limit (h A φ) (fun n => h A (cut φ n)) x
    (((h A φ).memLp 2 two_ne_zero volume).norm.add ((φ.memLp 2 two_ne_zero volume).norm.const_mul M))
    (hM φ) (stable_h A φ)
  exact tendsto_nhds_unique (hx.congr' (Eventually.of_forall he)) hy


end
end Theory.DiracHamiltonian
