import math.FieldGraph

/-!
# A dictionary for fields with domains

Equality of all vacuum correlations identifies the closed fields generated
by the vacuum words. Conversely a vacuum-preserving unitary matching these
operators, including domains, matches all correlations. The same dictionary
can be stated using four bounded probes per field.
-/

namespace Theory.FieldGraph
noncomputable section
open DoubleCommutant GraphDictionary CyclicDictionary CyclicIsometry Submodule
open RelativeGraph (vec)
open scoped InnerProductSpace

variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {v : List I → H} {w : List I → K} {j : I → I} {T : H ≃ₗᵢ[ℂ] K}

def value (v : List I → H) (l : List I) : ℂ := ⟪v [],v l⟫_ℂ

theorem Core.gram (h : Core v j) (l r : List I) :
    ⟪v l,v r⟫_ℂ = value v (l.reverse.map j ++ r) := by
  induction l generalizing r with
  | nil => simp [value]
  | cons i l ih =>
    rw [h.adjoint,ih]
    simp

def Corresponds (v : List I → H) (w : List I → K) (T : H ≃ₗᵢ[ℂ] K) : Prop :=
  T (v []) = w [] ∧
  ∀ i x y, (x,y) ∈ (field v i).graph ↔ (T x,T y) ∈ (field w i).graph

theorem Corresponds.words (e : Corresponds v w T) (h : Core v j) (g : Core w j) :
    ∀ l, T (v l) = w l := by
  intro l
  induction l with
  | nil => exact e.1
  | cons i l ih =>
    have f := (e.2 i _ _).mp ((h.field_graph i _ _).mpr (generator v i l))
    rw [g.field_graph,ih] at f
    exact unique_value _ (g.single i) f (generator w i l)

theorem graph_map (e : ∀ l, T (v l) = w l) (i : I) {x : Pair H} (hx : x ∈ graph v i) :
    transport T x ∈ graph w i := by
  suffices (graph v i : Set _) ⊆ transport T ⁻¹' (graph w i : Set _) from this hx
  apply closure_minimal (s := (inputs v i : Set (Pair H))) _
    ((inputs w i).isClosed_topologicalClosure.preimage (transport T).continuous)
  change inputs v i ≤ (graph w i).comap (transport T).toLinearMap
  apply span_le.mpr
  rintro _ ⟨l,rfl⟩
  change vec (T (v l)) (T (v (i :: l))) ∈ graph w i
  rw [e,e]
  exact generator w i l

theorem of_words (h : Core v j) (g : Core w j) (e : ∀ l, T (v l) = w l) :
    Corresponds v w T := by
  refine ⟨e [],fun i x y => ?_⟩
  rw [h.field_graph,g.field_graph]
  refine ⟨fun a => graph_map e i a,fun b => ?_⟩
  have f (l) : T.symm (w l) = v l := T.symm_apply_eq.mpr (e l).symm
  have z : vec (T.symm (T x)) (T.symm (T y)) ∈ graph v i := graph_map f i b
  simpa using z

variable [CompleteSpace H] [CompleteSpace K]

theorem corresponds_iff (h : Core v j) (g : Core w j) :
    Corresponds v w T ↔ Dictionary (probe v) (probe w) (v []) (w []) T := by
  apply and_congr_right
  intro _
  constructor
  · intro maps
    rintro ⟨i,b,c⟩
    apply (equivalence (graph v i) (graph w i) T).mpr
    intro z
    exact (h.field_graph _ _ _).symm.trans
      ((maps i z.ofLp.1 z.ofLp.2).trans (g.field_graph _ _ _))
  intro maps i x y
  rw [h.field_graph,g.field_graph]
  exact (equivalence (graph v i) (graph w i) T).mp
    (fun b c => maps (i,b,c)) (vec x y)

/-- Matching correlations constructs the unique unitary. The two ambient
Hilbert spaces and the densely defined operators can differ. -/
theorem reconstruction (h : Core v j) (g : Core w j) :
    (∃! U : H ≃ₗᵢ[ℂ] K, Corresponds v w U) ↔ ∀ l, value v l = value w l := by
  constructor
  · rintro ⟨U,e,_⟩ l
    rw [value,value,← U.inner_map_map,e.1,e.words h g]
  intro eq
  obtain ⟨A,m⟩ := extension v w h.cyclic (fun l r => by rw [h.gram,g.gram,eq])
  have onto : Function.Surjective A := LinearMap.range_eq_top.mp
    (full g.cyclic (S := LinearMap.range A.toLinearMap) A.isometry.isClosedEmbedding.isClosed_range
      (fun l => ⟨_,m l⟩))
  let U := LinearIsometryEquiv.ofSurjective A onto
  refine ⟨U,of_words h g (T := U) m,?_⟩
  intro V f
  ext x
  exact determine h.cyclic (A := V.toLinearIsometry) (B := U.toLinearIsometry)
    (fun l => (f.words h g l).trans (m l).symm) x

/-- All word tests for the bounded probes and all word tests for the
original vacuum fields have identical discriminating power. -/
theorem equivalence_of_tests (h : Core v j) (g : Core w j) :
    (∀ l, response (probe v) (v []) l = response (probe w) (w []) l) ↔
      ∀ l, value v l = value w l := by
  rw [← reconstruction h g]
  exact (show (∃! U : H ≃ₗᵢ[ℂ] K, Dictionary (probe v) (probe w) (v []) (w []) U) ↔
      ∀ l, response (probe v) (v []) l = response (probe w) (w []) l from
    ⟨fun ⟨_,e,_⟩ => e.responses,
      of_responses h.probe_total g.probe_total (adjoints v) (adjoints w)⟩).symm.trans
        (existsUnique_congr fun _ => (corresponds_iff h g).symm)


omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- For continuous correlations, a dense set of labels suffices. -/
theorem enlarge [TopologicalSpace I] {D : Type*} {a : D → I} (d : DenseRange a)
    {u z : List I → ℂ}
    (cu : ∀ n : ℕ, Continuous (fun f : Fin n → I => u (List.ofFn f)))
    (cz : ∀ n : ℕ, Continuous (fun f : Fin n → I => z (List.ofFn f)))
    (agree : ∀ l : List D, u (l.map a) = z (l.map a)) : ∀ l : List I, u l = z l := by
  intro l
  have hd : DenseRange (fun f : Fin l.length → D => a ∘ f) :=
    DenseRange.piMap (f := fun _ : Fin l.length => a) (fun _ => d)
  have e := hd.equalizer (cu _) (cz _) (funext fun f => by
    simpa only [List.map_ofFn,Function.comp_apply] using agree (List.ofFn f))
  simpa only [List.ofFn_get] using congrFun e l.get

theorem dense_reconstruction [TopologicalSpace I] {D : Type*} {a : D → I}
    (h : Core v j) (g : Core w j) (d : DenseRange a)
    (cv : ∀ n : ℕ, Continuous (fun f : Fin n → I => value v (List.ofFn f)))
    (cw : ∀ n : ℕ, Continuous (fun f : Fin n → I => value w (List.ofFn f))) :
    (∃! U : H ≃ₗᵢ[ℂ] K, Corresponds v w U) ↔
      ∀ l : List D, value v (l.map a) = value w (l.map a) := by
  rw [reconstruction h g]
  exact ⟨fun e _ => e _,enlarge d cv cw⟩

end
end Theory.FieldGraph
