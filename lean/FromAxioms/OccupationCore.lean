import FromAxioms.CompletedFock

/-!
# Finite occupation vectors are a graph core

Truncate both the state and its image by exactly the same finite list
of occupation patterns. Convergence in the graph norm then follows
from the two square-summable coefficient families.
-/
namespace FromAxioms.LatticeSpectrum
noncomputable section
open DiagonalEnergy CompletedFock QuantumField Filter Topology
open scoped InnerProductSpace
open MvPolynomial

variable {M : Type*} [Fintype M] (ω : M → ℝ)

def polynomialGraph : Fock M →ₗ[ℂ] Hilbert M × Hilbert M :=
  embed.prod (embed.comp (algebraic ω))

theorem graph_subset :
    LinearMap.range (polynomialGraph ω) ≤ (H ω).graph := by
  rintro _ ⟨f,rfl⟩
  apply (H ω).mem_graph_iff.mpr
  exact ⟨⟨embed f,finite_energy ω f⟩,rfl,extends_polynomials ω f⟩

theorem coordinate_pair [DecidableEq M] (s : M →₀ ℕ) (z : ℂ) :
    (ket s z,ket s (level ω s * z)) ∈ LinearMap.range (polynomialGraph ω) := by
  let f := monomial s (z / (Real.sqrt (weight s) : ℂ))
  have he : embed f = ket s z := by
    rw [show f = _ from rfl,monomial_ket,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (weight_pos s)).ne')]
  refine ⟨f,Prod.ext he ?_⟩
  change embed (algebraic ω f) = ket s _
  rw [← extends_polynomials]
  exact (congrArg (fun x : (H ω).domain => H ω x)
    (show (⟨embed f,finite_energy ω f⟩ : (H ω).domain) =
      ⟨ket s z,ket_mem _ s z⟩ from Subtype.ext he)).trans (energy_ket _ _ _)

theorem core : closure (LinearMap.range (polynomialGraph ω) : Set (Hilbert M × Hilbert M)) =
    ((H ω).graph : Set (Hilbert M × Hilbert M)) := by
  classical
  refine Set.Subset.antisymm (closure_minimal (graph_subset ω) (self_adjoint _).isClosed) ?_
  intro y hy
  obtain ⟨x,hx,he⟩ := (H ω).mem_graph_iff.mp hy
  have hy' : (x.val,H ω x) = y := Prod.ext hx he
  rw [← hy']
  have h := (lp.hasSum_single (by simp) x.val).prodMk_nhds
    (lp.hasSum_single (by simp) (H ω x))
  apply mem_closure_of_tendsto h
  refine Eventually.of_forall fun s => ?_
  change (∑ i ∈ s, ket i (x.val i),∑ i ∈ s, ket i (H ω x i)) ∈
    LinearMap.range (polynomialGraph ω)
  have hmem := (LinearMap.range (polynomialGraph ω)).sum_mem (t := s)
    (fun i _ => coordinate_pair ω i (x.val i))
  convert hmem using 1
  apply Prod.ext
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum]
    rfl


end
end FromAxioms.LatticeSpectrum
