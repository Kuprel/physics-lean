import checks.CheckSparsePhases

/-!
# A countable family of probes, including all field labels

Every raw coordinate space is finite dimensional. A separate
basis in each slot suffices, even when the projections onto the
two physical label spaces are different.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology YangMills Wilson Wilson.ObservablePhases
open scoped Classical

open Hierarchy Reconstruction
variable {g : GaugeGroup} {C : WilsonFamily g} {M : Maxwell.Reference g}
  {T U : Hierarchy C} {δ : ℕ → ℝ} {S : Set Space} {n : ℕ}

theorem count_sites (δ : ℕ → ℝ) (c : S.Countable) :
    {x | admitted δ S x}.Countable := by
  have := c.to_subtype
  let f := fun p : S × ℤ × ℕ × Bool =>
    site p.1.val ((p.2.1 : ℝ) + if p.2.2.2 then δ p.2.2.1 else -δ p.2.2.1)
  refine (countable_range f).mono ?_
  intro x hx
  obtain ⟨⟨j,k,h⟩,u⟩ := hx
  have e : site (spatial x) (time x) = x := by
    exact congrArg (WithLp.toLp 2) (Fin.snoc_init_self x.ofLp)
  rcases h with h|h
  · refine ⟨(⟨spatial x,u⟩,j,k,true),?_⟩
    rw [h] at e
    exact e
  refine ⟨(⟨spatial x,u⟩,j,k,false),?_⟩
  rw [h,sub_eq_add_neg] at e
  exact e

abbrev Locations (δ : ℕ → ℝ) (S : Set Space) (n : ℕ) :=
  {q : Points n // (∀ i, admitted δ S (q i)) ∧ ∀ i j : Fin n, i < j → spaced (q i) (q j)}

theorem separated (q : Locations δ S n) : q.val ∈ WilsonFamily.separated n := by
  refine strict_separated (fun i j h => ?_)
  exact (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/3)).trans_le (q.property.2 i j h)

theorem count_locations (δ : ℕ → ℝ) (c : S.Countable) (n : ℕ) :
    Countable (Locations δ S n) := by
  have := (count_sites δ c).to_subtype
  let f (q : Locations δ S n) (i : Fin n) : ↥{x | admitted δ S x} :=
    ⟨q.val i,q.property.1 i⟩
  have h : Function.Injective f := by
    intro q r e
    apply Subtype.ext
    exact WithLp.ofLp_injective 2 (funext fun i => congrArg Subtype.val (congrFun e i))
  exact h.countable

variable (D : WilsonData M C)

abbrev Atom := Σ d : ℕ, Fin (D.raw.width d)

def token (p : Atom D) : C.Token := D.raw.token ⟨p.1,Pi.basisFun ℂ _ p.2⟩

abbrev Sample (δ : ℕ → ℝ) (S : Set Space) :=
  Σ k : ℕ, (Fin k → Atom D) × Locations δ S k

theorem count_samples (δ : ℕ → ℝ) (c : S.Countable) : Countable (Sample D δ S) := by
  have : ∀ k, Countable (Locations δ S k) := count_locations δ c
  unfold Sample
  infer_instance

theorem raw_form {q : Points n} (hq : q ∈ WilsonFamily.separated n)
    (a : D.AdjointOn T) (m : TableLaws T) (d : Fin n → ℕ) :
    ∃ f : MultilinearMap (RingHom.id ℂ) (fun i => RawSpace (D.raw.width (d i))) ℂ,
      ∀ v, T.correlation none (fun i => T.project (D.raw.token ⟨d i,v i⟩)) q = f v := by
  choose π hπ using a.quotient
  obtain ⟨p,hp⟩ := m.multilinear none n q hq
  refine ⟨p.compLinearMap fun i => (T.toLabel (d i)).comp (π (d i)),?_⟩
  intro v
  have eq : (fun i => T.project (D.raw.token ⟨d i,v i⟩)) =
      (fun i => (⟨d i,π (d i) (v i)⟩ : T.Tag)) := funext fun i => hπ (d i) (v i)
  rw [eq,hp]
  rfl

theorem from_atoms {q : Points n} (hq : q ∈ WilsonFamily.separated n)
    (a : D.AdjointOn T) (b : D.AdjointOn U) (m : TableLaws T) (l : TableLaws U)
    (e : ∀ u : Fin n → Atom D, T.correlation none (T.project ∘ token D ∘ u) q =
      U.correlation none (U.project ∘ token D ∘ u) q) (v : Fin n → C.Token) :
    T.correlation none (T.project ∘ v) q = U.correlation none (U.project ∘ v) q := by
  choose w hw using fun i => D.raw.onto (v i)
  let d := fun i => (w i).1
  obtain ⟨f,hf⟩ := raw_form D hq a m d
  obtain ⟨p,hp⟩ := raw_form D hq b l d
  have h : f = p := by
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ _)
    intro j
    rw [← hf,← hp]
    exact e (fun i => ⟨d i,j i⟩)
  have k := (hf fun i => (w i).2).trans ((congrFun (congrArg DFunLike.coe h) _).trans
    (hp fun i => (w i).2).symm)
  have eq : v = fun i => D.raw.token ⟨d i,(w i).2⟩ := funext fun i => (hw i).symm
  rw [eq]
  exact k

def locations (w : Probe C δ S) : Locations δ S w.val.val.length :=
  ⟨listPoints w.val.val,fun i => w.property.1 _ (List.get_mem _ i),
    fun _ _ ij => List.pairwise_iff_get.mp (List.pairwise_map.mp w.property.2) _ _ ij⟩

theorem from_samples
    (a : D.AdjointOn T) (b : D.AdjointOn U) (m : TableLaws T) (l : TableLaws U)
    (e : ∀ r : Sample D δ S,
      T.correlation none (T.project ∘ token D ∘ r.2.1) r.2.2.val =
        U.correlation none (U.project ∘ token D ∘ r.2.1) r.2.2.val) :
    Agree δ S T U :=
  fun w => from_atoms D (separated (locations w)) a b m l
    (fun u => e ⟨_,u,locations w⟩) (fun i => (w.val.val.get i).2)

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.count_sites
#print axioms WilsonPublicCheck.Sparse.Locations
#print axioms WilsonPublicCheck.Sparse.separated
#print axioms WilsonPublicCheck.Sparse.count_locations
#print axioms WilsonPublicCheck.Sparse.Atom
#print axioms WilsonPublicCheck.Sparse.token
#print axioms WilsonPublicCheck.Sparse.Sample
#print axioms WilsonPublicCheck.Sparse.count_samples
#print axioms WilsonPublicCheck.Sparse.raw_form
#print axioms WilsonPublicCheck.Sparse.from_atoms
#print axioms WilsonPublicCheck.Sparse.locations
#print axioms WilsonPublicCheck.Sparse.from_samples
