import math.WeylProjection
import math.CyclicIsometry

/-!
# Stone–von Neumann uniqueness in a finite-dimensional phase space

An irreducible unitary Weyl system on a nonzero Hilbert space is cyclic at
any nonzero vector. Its Gaussian vector identifies a common Gram matrix.
-/
namespace Theory.Weyl.System
open Submodule CyclicIsometry
open scoped InnerProductSpace
noncomputable section

variable {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {F : Frame V} (S : System F H) (T : System F K)

def Irreducible := ∀ L : Submodule ℂ H, IsClosed (L : Set H) →
  (∀ a : V, ∀ v ∈ L, S.W a v ∈ L) → L = ⊥ ∨ L = ⊤

theorem cyclic (h : S.Irreducible) {u : H} (hu : u ≠ 0) :
    Total (fun a => S.W a u) := by
  let A := span ℂ (Set.range fun a => S.W a u)
  let L := A.topologicalClosure
  have closed : IsClosed (L : Set H) := A.isClosed_topologicalClosure
  have incl (a : V) : S.W a u ∈ L := A.le_topologicalClosure (subset_span ⟨a,rfl⟩)
  have stable (a : V) : ∀ v ∈ L, S.W a v ∈ L := by
    let M := L.comap (S.W a).toLinearEquiv.toLinearMap
    suffices L ≤ M from fun _ hv => this hv
    apply A.topologicalClosure_minimal _ (closed.preimage (S.W a).continuous)
    apply span_le.mpr
    rintro _ ⟨b,rfl⟩
    change S.W a (S.W b u) ∈ L
    rw [S.mul]
    exact L.smul_mem _ (incl _)
  have top : L = ⊤ := (h L closed stable).resolve_left (by
    intro e
    have j := incl 0
    rw [e,S.zero,mem_bot] at j
    exact hu j)
  intro x hx
  have sub : L ≤ LinearMap.ker (innerSL ℂ x).toLinearMap := by
    apply A.topologicalClosure_minimal _ (innerSL ℂ x).isClosed_ker
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    change ⟪x,S.W a u⟫_ℂ = 0
    rw [← inner_conj_symm,hx a,map_zero]
  exact inner_self_eq_zero.mp (show ⟪x,x⟫_ℂ = 0 from sub (top.symm ▸ mem_top))

theorem gram {u : H} (h : ∀ a, ⟪u,S.W a u⟫_ℂ = gaussian a) (a b : V) :
    ⟪S.W a u,S.W b u⟫_ℂ = phase F (-a) b * gaussian (-a+b) := by
  rw [S.move,S.mul,inner_smul_right,h]

variable [CompleteSpace H] [CompleteSpace K]

/-- A cyclic Gaussian vector determines every Weyl operator. -/
theorem intertwine {u : H} {v : K}
    (hu : Total (fun a => S.W a u)) (hv : Total (fun a => T.W a v))
    (gu : ∀ a, ⟪u,S.W a u⟫_ℂ = gaussian a)
    (gv : ∀ a, ⟪v,T.W a v⟫_ℂ = gaussian a) :
    ∃ U : H ≃ₗᵢ[ℂ] K, U u = v ∧ ∀ a x, U (S.W a x) = T.W a (U x) := by
  obtain ⟨A,e⟩ := extension _ (fun a => T.W a v) hu
    (fun a b => (S.gram gu a b).trans (T.gram gv a b).symm)
  have onto : Function.Surjective A := by
    apply (LinearMap.range_eq_top (f := A.toLinearMap)).mp
    exact full hv A.isometry.isClosedEmbedding.isClosed_range (fun a => ⟨_,e a⟩)
  refine ⟨LinearIsometryEquiv.ofSurjective A onto,?_,fun a => ?_⟩
  · change A u = v
    simpa only [S.zero,T.zero] using e 0
  · apply determine hu (A := A.comp (S.W a).toLinearIsometry)
      (B := (T.W a).toLinearIsometry.comp A)
    intro b
    change A (S.W a (S.W b u)) = T.W a (A (S.W b u))
    rw [e,S.mul,T.mul,map_smul,e]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial H]

omit [CompleteSpace K] in
theorem cyclic_gaussian (h : S.Regular) (hi : S.Irreducible) :
    ∃ u : H, Total (fun a => S.W a u) ∧ ∀ a, ⟪u,S.W a u⟫_ℂ = gaussian a := by
  obtain ⟨u,n,g⟩ := S.gaussian_vector h
  exact ⟨u,S.cyclic hi (by intro e; simp [e] at n),g⟩

theorem unique [Nontrivial K] (h : S.Regular) (hi : S.Irreducible)
    (k : T.Regular) (ki : T.Irreducible) :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ a x, U (S.W a x) = T.W a (U x) := by
  obtain ⟨u,hu,gu⟩ := S.cyclic_gaussian h hi
  obtain ⟨v,hv,gv⟩ := T.cyclic_gaussian k ki
  obtain ⟨U,_,e⟩ := S.intertwine T hu hv gu gv
  exact ⟨U,e⟩

end
end Theory.Weyl.System
