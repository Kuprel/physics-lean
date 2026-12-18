import math.FieldDictionary
import math.HamiltonianDictionary

/-!
# Exact comparison of cyclic field theories

Represent each closed field by its four bounded graph blocks. We identify
the exact time and observable dictionary with transport of the graphs of
all fields and of the Hamiltonian. Two routes to a scalar test are given.
The first uses ordered words of bounded probes at rational times. The
second uses the original fields if time translations act covariantly
on the common labels. Both routes require actual convergence of the
source prescriptions on each side.
-/

namespace Theory.FieldGraph
noncomputable section
open CyclicDictionary CyclicIsometry HamiltonianDictionary Filter Topology

variable {H K I S R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {v : List I → H} {w : List I → K} {j : I → I}
  {F : Stone.Flow H} {G : Stone.Flow K} {T : H ≃ₗᵢ[ℂ] K} {Z W : S → ℂ}

/-- The unitary matches all field graphs and the Hamiltonian graph. -/
def Implements (v : List I → H) (w : List I → K) (F : Stone.Flow H) (G : Stone.Flow K)
    (T : H ≃ₗᵢ[ℂ] K) : Prop :=
  Corresponds v w T ∧ Conjugates (Stone.generator F) (Stone.generator G) T

theorem Implements.field_domains (e : Implements v w F G T) (i : I) (x : H) :
    x ∈ (field v i).domain ↔ T x ∈ (field w i).domain :=
  Conjugates.domain (show Conjugates (field v i) (field w i) T from e.1.2 i) x

theorem Implements.energy_domain (e : Implements v w F G T) (x : H) :
    x ∈ Stone.domain F ↔ T x ∈ Stone.domain G := e.2.domain x

variable [CompleteSpace H] [CompleteSpace K]

/-- This is the exact predicate used by the bulk–boundary target, specialized
to the graph representation of the fields. -/
theorem graph_duality (h : Core v j) (g : Core w j) :
    Duality (v []) (w []) (action F) (action G) (probe v) (probe w) Z W ↔
      (∃! U : H ≃ₗᵢ[ℂ] K, Implements v w F G U) ∧ ∀ s, Z s = W s := by
  constructor
  · rintro ⟨U,ev,et,ep,eq⟩
    have m := (corresponds_iff h g (T := U)).mpr ⟨ev,ep⟩
    refine ⟨⟨U,⟨m,transport et⟩,fun V f => ?_⟩,eq⟩
    exact CyclicDictionary.unique h.probe_total ((corresponds_iff h g).mp f.1)
      ((corresponds_iff h g).mp m)
  rintro ⟨⟨U,⟨m,k⟩,_⟩,eq⟩
  exact ⟨U,m.1,iff_generator.mpr k,((corresponds_iff h g).mp m).2,eq⟩

variable {l : Filter R} [l.NeBot]

theorem rational_probes (h : Core v j) (g : Core w j)
    {p : S → R → List (ℂ × List (ℝ ⊕ Probe I))}
    (z : Generates l p (v []) (action F) (probe v) Z)
    (y : Generates l p (w []) (action G) (probe w) W) :
    ((∃! U : H ≃ₗᵢ[ℂ] K, Implements v w F G U) ∧ ∀ s, Z s = W s) ↔
      Matches (v []) (w []) (action F) (action G) (probe v) (probe w) := by
  rw [← graph_duality h g]
  exact duality_iff (h.regular (paired F) F.strong) (g.regular (paired G) G.strong) z y

/-- Source approximation directly in unbounded-field correlations. -/
def GeneratesFromFields (l : Filter R) (p : S → R → List (ℂ × List I))
    (v : List I → H) (Z : S → ℂ) : Prop :=
  ∀ s, Tendsto (fun r => ((p s r).map (fun x => x.1 * value v x.2)).sum) l (𝓝 (Z s))

omit [CompleteSpace K] in
theorem Corresponds.time (e : Corresponds v w T) (h : Core v j) (g : Core w j)
    (τ : ℝ → List I → List I) (a : ∀ t u, F.U t (v u) = v (τ t u))
    (b : ∀ t u, G.U t (w u) = w (τ t u)) :
    ∀ t x, T (F.U t x) = G.U t (T x) := by
  intro t
  apply determine h.cyclic
    (A := T.toLinearIsometry.comp (F.U t).toLinearIsometry)
    (B := (G.U t).toLinearIsometry.comp T.toLinearIsometry)
  intro u
  change T (F.U t (v u)) = G.U t (T (v u))
  rw [a,e.words h g,e.words h g,b]

theorem field_duality (h : Core v j) (g : Core w j)
    (τ : ℝ → List I → List I) (a : ∀ t u, F.U t (v u) = v (τ t u))
    (b : ∀ t u, G.U t (w u) = w (τ t u)) {p : S → R → List (ℂ × List I)}
    (z : GeneratesFromFields l p v Z) (y : GeneratesFromFields l p w W) :
    Duality (v []) (w []) (action F) (action G) (probe v) (probe w) Z W ↔
      ∀ u, value v u = value w u := by
  rw [graph_duality h g]
  constructor
  · rintro ⟨⟨U,e,_⟩,_⟩ u
    rw [value,value,← U.inner_map_map,e.1.1,e.1.words h g]
  intro eq
  obtain ⟨U,m,uniq⟩ := (reconstruction h g).mpr eq
  refine ⟨⟨U,⟨m,transport (m.time h g τ a b)⟩,fun V f => uniq V f.1⟩,?_⟩
  intro s
  have r := z s
  rw [funext eq] at r
  exact tendsto_nhds_unique r (y s)

end
end Theory.FieldGraph
