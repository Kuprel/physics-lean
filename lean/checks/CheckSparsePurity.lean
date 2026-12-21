import checks.CheckSparseGrades
import checks.CheckSparseBasis
import math.PhaseVariance

/-!
# A countable two-copy criterion for a single Wilson phase

After the two continuum limits, move a word far from its reflected
copy. Factorization for just the basis samples forces every phase to
have the same separated correlations. No uniformity across words or
rate in the final separation limit is required.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Wilson Wilson.ObservablePhases Reconstruction Set MeasureTheory Filter Topology
open scoped ComplexConjugate

variable {g : GaugeGroup} {C : WilsonFamily g} {M : Maxwell.Reference g} {D : WilsonData M C}
  {T : Hierarchy C} {δ : ℕ → ℝ} {S : Set Space}

def sampleWord (w : Sample D δ S) : SeparatedWord C :=
  pack C (token D ∘ w.2.1) w.2.2.val (separated w.2.2)

theorem atom_phase (a : D.AdjointOn T) (m : TableLaws T)
    (x y : T.Character) (e : ∀ w : Sample D δ S,
      signature T x (sampleWord w) = signature T y (sampleWord w))
    {n : ℕ} (q : Locations δ S n) (v : Fin n → C.Token) :
    T.correlation (some x) (T.project ∘ v) q.val =
      T.correlation (some y) (T.project ∘ v) q.val := by
  choose z hz using fun i => D.raw.onto (v i)
  let d := fun i => (z i).1
  let A := fun i => (T.toLabel (d i)).comp (quotient a (d i))
  choose F hF using fun j => m.multilinear (some j) n q.val (separated q)
  have c (j) (u : ∀ i, RawSpace (D.raw.width (d i))) :
      T.correlation (some j) (T.project ∘ fun i => D.raw.token ⟨d i,u i⟩) q.val =
        (F j).compLinearMap A u := by
    have r : (T.project ∘ fun i => D.raw.token ⟨d i,u i⟩) =
        (fun i => (⟨d i,quotient a (d i) (u i)⟩ : T.Tag)) := funext fun i => projected a _ _
    rw [r,hF]
    rfl
  have k : (F x).compLinearMap A = (F y).compLinearMap A := by
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ _)
    intro b
    rw [← c,← c]
    have u := e ⟨n,fun i => ⟨d i,b i⟩,q⟩
    rw [sampleWord,signature_pack,signature_pack] at u
    exact u
  have l : v = fun i => D.raw.token ⟨d i,(z i).2⟩ := funext fun i => (hz i).symm
  rw [l,c,c,k]

theorem atom_separates (A : Phases T) (r : SparseTube.Sampling δ) (s : Dense S)
    (p : T.Reconstructed) (a : D.AdjointOn T) (m : TableLaws T) (l : Law D T)
    (x y : T.Character) (e : ∀ w : Sample D δ S,
      signature T x (sampleWord w) = signature T y (sampleWord w)) : x = y := by
  apply separates A r s p l
  funext w
  exact atom_phase a m x y e (locations w) (fun i => (w.val.val.get i).2)

def pairRead (D : WilsonData M C) (T : Hierarchy C) (w : SeparatedWord C) (n : ℕ) :=
  read T none (train D (fun _ : Fin 2 => w) (fun j => decide (j = 0)) n)

theorem pair_limit (l : Law D T) (w : SeparatedWord C) :
    Tendsto (pairRead D T w) atTop
      (𝓝 (∫ x, conj (signature T x w) * signature T x w ∂T.phaseMeasure)) := by
  have e := l.trains 2 (fun _ => w) (fun j => decide (j = 0))
  unfold pairRead
  simpa [Fin.prod_univ_two,Complex.star_def] using e

theorem mean (p : T.Reconstructed) (w : SeparatedWord C) :
    (∫ x, signature T x w ∂T.phaseMeasure) = read T none w.val :=
  p.mixture _ _ (separated_list w.property)

def factorizes (D : WilsonData M C) (T : Hierarchy C) (δ : ℕ → ℝ) (S : Set Space) : Prop :=
  ∀ u : Sample D δ S,
    let w := sampleWord u
    Tendsto (pairRead D T w) atTop (𝓝 (conj (read T none w.val) * read T none w.val))

theorem factorization_iff (A : Phases T) (r : SparseTube.Sampling δ) (s : Dense S)
    (p : T.Reconstructed) (a : D.AdjointOn T) (m : TableLaws T) (l : Law D T) :
    factorizes D T δ S ↔ Subsingleton T.Character := by
  have := p.normalized
  have := p.fullSupport
  constructor
  · intro f
    have k (u : Sample D δ S) (x : T.Character) :
        signature T x (sampleWord u) = read T none (sampleWord u).val := by
      have h := tendsto_nhds_unique (pair_limit l (sampleWord u)) (f u)
      rw [← mean p] at h ⊢
      exact PhaseVariance.constant (signature_continuous p (sampleWord u)) h x
    exact ⟨fun x y => atom_separates A r s p a m l x y fun w => (k w x).trans (k w y).symm⟩
  intro h u
  let w := sampleWord u
  have g (x : T.Character) : signature T x w = signature T T.selected w :=
    congrArg (fun z => signature T z w) (h.elim x T.selected)
  have d : read T none w.val = signature T T.selected w := by
    rw [← mean p]
    simp_rw [g]
    simp
  have k := pair_limit l w
  simp_rw [g] at k
  change Tendsto (pairRead D T w) atTop (𝓝 (conj (read T none w.val) * read T none w.val))
  rw [d]
  simpa using k

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.sampleWord
#print axioms WilsonPublicCheck.Sparse.atom_phase
#print axioms WilsonPublicCheck.Sparse.atom_separates
#print axioms WilsonPublicCheck.Sparse.pairRead
#print axioms WilsonPublicCheck.Sparse.pair_limit
#print axioms WilsonPublicCheck.Sparse.mean
#print axioms WilsonPublicCheck.Sparse.factorizes
#print axioms WilsonPublicCheck.Sparse.factorization_iff
