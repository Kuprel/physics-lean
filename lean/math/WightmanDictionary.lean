import math.FieldDuality
import math.WightmanSchwartz

/-!
# Closed fields from Wightman distributions

The general graph construction agrees with the closure of the actual
densely defined field on the reconstructed Hilbert space. Positive
normalized moments provide the cyclicity and adjoint identities. For
tempered data it suffices to test a dense set of real Schwartz functions.
-/

namespace Theory.WightmanDictionary
noncomputable section
open GramCompletion WightmanDomain DoubleCommutant
open RelativeGraph (vec)
open scoped InnerProductSpace

variable {I : Type*} {p q : Moments I} (M : Model p.core) (N : Model q.core)

def states (l : List I) := M.j (ket l)

theorem core : FieldGraph.Core (states M) id where
  cyclic := by
    intro x hx
    apply word_ext M
    intro l
    rw [inner_zero_right]
    exact hx l
  adjoint := by
    intro i u v
    simp only [states,id_eq,correlation,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem value : FieldGraph.value (states M) = p.W :=
  funext fun l => correlation M [] l

def raw (f : I) : domain M →ₗ[ℂ] Pair M.F :=
  flat.symm.toLinearEquiv.toLinearMap.comp
    ((domain M).subtype.prod ((domain M).subtype.comp (field M f)))

theorem raw_apply (f : I) (x : domain M) :
    raw M f x = vec x.val (field M f x).val := rfl

theorem raw_word (f : I) (l : List I) :
    raw M f (vector M (ket l)) = vec (states M l) (states M (f :: l)) := by
  rw [raw_apply,field_vector,prepend_ket]
  rfl

theorem raw_range (f : I) : LinearMap.range (raw M f) = FieldGraph.inputs (states M) f := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := onto M x
    induction u using WightmanDomain.induction with
    | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
    | add u v hu hv => rw [map_add,map_add]; exact Submodule.add_mem _ hu hv
    | smul a u hu => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hu
    | word l => rw [raw_word]; exact Submodule.subset_span ⟨l,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact ⟨_,raw_word M f l⟩

abbrev closedField (f : I) := FieldGraph.field (states M) f

/-- The closure of the actual field graph, including linear combinations
and any identifications of null vectors, is a single-valued graph. -/
theorem closure_graph (f : I) :
    closure (Set.range fun x : domain M => (x.val,(field M f x).val)) =
      ((closedField M f).graph : Set (M.F × M.F)) := by
  let e : Pair M.F ≃ₜ M.F × M.F := flat.toHomeomorph
  have eq : Set.range (fun x : domain M => (x.val,(field M f x).val)) =
      e '' (FieldGraph.inputs (states M) f : Set _) := by
    rw [← raw_range,LinearMap.coe_range,← Set.range_comp]
    rfl
  rw [eq,← e.image_closure]
  ext z
  rw [e.image_eq_preimage_symm]
  exact ((core M).field_graph f z.1 z.2).symm

theorem closed (f : I) : IsClosed ((closedField M f).graph : Set (M.F × M.F)) :=
  (core M).closed f

theorem densely_defined (f : I) : Dense ((closedField M f).domain : Set M.F) :=
  (core M).dense f

/-- The representations can be chosen independently. -/
theorem match_iff :
    (∃! U : M.F ≃ₗᵢ[ℂ] N.F, FieldGraph.Corresponds (states M) (states N) U) ↔
    ∀ l, p.W l = q.W l := by
  rw [FieldGraph.reconstruction (core M) (core N),value,value]

open WightmanSchwartz in
theorem dense_match {p q : Moments Test} (M : Model p.core) (N : Model q.core)
    (hp : Distributions p) (hq : Distributions q) {D : Type*} {a : D → Test} (d : DenseRange a) :
    (∃! U : M.F ≃ₗᵢ[ℂ] N.F, FieldGraph.Corresponds (states M) (states N) U) ↔
    ∀ l : List D, p.W (l.map a) = q.W (l.map a) := by
  rw [match_iff]
  exact ⟨fun h _ => h _,FieldGraph.enlarge d hp.tempered hq.tempered⟩

variable {G : Type*} [Group G] [MulAction G I]
  (P : Motion M G) (Q : Motion N G)

/-- Every common spacetime symmetry is transported by the same unitary. -/
theorem symmetries {U : M.F ≃ₗᵢ[ℂ] N.F}
    (h : FieldGraph.Corresponds (states M) (states N) U) (g : G) (x : M.F) :
    U (P.U g x) = Q.U g (U x) := by
  refine CyclicIsometry.determine (core M).cyclic
    (A := U.toLinearIsometry.comp (P.U g).toLinearIsometry)
    (B := (Q.U g).toLinearIsometry.comp U.toLinearIsometry) ?_ x
  intro l
  change U (P.U g (states M l)) = Q.U g (U (states M l))
  rw [h.words (core M) (core N),states,states,P.acts,Q.acts,transform_ket]
  exact h.words (core M) (core N) _


section Time
open WightmanSchwartz
variable {u v : Moments Test} {A : Model u.core} {B : Model v.core}
    {L : Type*} [Group L] [TopologicalSpace L] [MulAction L Test] [ContinuousSMul L Test]
    (h : Distributions u) (k : Distributions v)
    (U : Motion A L) (V : Motion B L) (γ : Multiplicative ℝ →* L)
    (c : Continuous (fun t => γ (Multiplicative.ofAdd t)))

include h in
theorem motion_continuous (x : A.F) : Continuous (fun g => U.U g x) := by
  apply U.strong_continuity
  intro l r
  let move (f : Test) : C(L,Test) := ⟨fun g => g • f,continuous_id.smul continuous_const⟩
  simpa [move,List.map_map,Function.comp_def] using families h
    (l.map (ContinuousMap.const L) ++ r.map move)

/-- Restriction of the spacetime representation to a one-parameter subgroup. -/
def dynamics (h : Distributions u) (U : Motion A L) (γ : Multiplicative ℝ →* L)
    (c : Continuous (fun t => γ (Multiplicative.ofAdd t))) : Stone.Flow A.F where
  U t := U.U (γ (Multiplicative.ofAdd t))
  zero := by intro x; simp
  add := by
    intro t s x
    change U.U (γ (Multiplicative.ofAdd t * Multiplicative.ofAdd s)) x = _
    rw [map_mul,map_mul]
    rfl
  strong x := (motion_continuous h U x).comp c

include h k c in
theorem generators {T : A.F ≃ₗᵢ[ℂ] B.F}
    (m : FieldGraph.Corresponds (states A) (states B) T) :
    HamiltonianDictionary.Conjugates (Stone.generator (dynamics h U γ c))
      (Stone.generator (dynamics k V γ c)) T :=
  HamiltonianDictionary.transport fun t => symmetries A B U V m (γ (Multiplicative.ofAdd t))

/-- The same unitary identifies the closed fields and the Hamiltonian.
The source condition is checked independently for both moment families. -/
theorem duality {D R S : Type*} {a : D → Test} (d : DenseRange a)
    {l : Filter R} [l.NeBot] {p : S → R → List (ℂ × List Test)} {Z W : S → ℂ}
    (z : FieldGraph.GeneratesFromFields l p (states A) Z)
    (y : FieldGraph.GeneratesFromFields l p (states B) W) :
    CyclicDictionary.Duality (Ω A).val (Ω B).val
      (HamiltonianDictionary.action (dynamics h U γ c))
      (HamiltonianDictionary.action (dynamics k V γ c))
      (FieldGraph.probe (states A)) (FieldGraph.probe (states B)) Z W ↔
      ∀ w : List D, u.W (w.map a) = v.W (w.map a) := by
  let τ := fun t : ℝ => List.map (fun x : Test => γ (Multiplicative.ofAdd t) • x)
  have ma (t : ℝ) (w : List Test) : (dynamics h U γ c).U t (states A w) = states A (τ t w) := by
    simp [dynamics,states,τ,U.acts,transform_ket]
  have mb (t : ℝ) (w : List Test) : (dynamics k V γ c).U t (states B w) = states B (τ t w) := by
    simp [dynamics,states,τ,V.acts,transform_ket]
  exact (FieldGraph.field_duality (core A) (core B) τ ma mb z y).trans
    ((FieldGraph.reconstruction (core A) (core B)).symm.trans (dense_match A B h k d))

end Time

end
end Theory.WightmanDictionary
