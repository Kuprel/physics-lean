import checks.CheckSparseContinuation

/-!
# Separated Euclidean points and arbitrary boundary test functions

Resolve ties in time by a vanishing ordered displacement, after
sorting all insertions by time. The real-time boundary is determined
on all joint Schwartz tests, even those meeting the diagonals.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology YangMills Wilson Wilson.ObservablePhases
open scoped Classical

open Hierarchy Reconstruction
variable {g : GaugeGroup} {C : WilsonFamily g} {δ : ℕ → ℝ} {S : Set Space} {n : ℕ}
  {T U : Hierarchy C} {x : T.Character} {y : U.Character}

def heights (n : ℕ) (i : Fin n) : ℝ := i.val

theorem increasing (n : ℕ) : StrictMono (heights n) := by
  intro i j h
  exact Nat.cast_lt.mpr (show i.val < j.val from h)

theorem displace {q : Points n} (h : Monotone fun i => time (q i)) {t : ℝ} (a : 0 < t) :
    StrictMono fun i => time ((q + t • velocities (heights n)) i) := by
  simp_rw [shifted_time]
  exact fun _ _ ij => add_lt_add_of_le_of_lt (h ij.le)
    (mul_lt_mul_of_pos_left (increasing n ij) a)

theorem limit {q : Points n} (h : Monotone fun i => time (q i)) :
    Tendsto (fun t : ℝ => q + t • velocities (heights n)) (𝓝[>] 0)
      (𝓝[WilsonFamily.separated n] q) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
        Continuous fun t : ℝ => a + t • b := by fun_prop
    have c : Continuous fun t : ℝ => q + t • velocities (heights n) := line q _
    simpa using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact strict_separated (displace h ht)

variable (A : Phases T) (B : Phases U) (a : SparseTube.Sampling δ) (d : Dense S)
  (e : reading δ S T x = reading δ S U y)
include A B a d e

theorem boundary (v : Fin n → C.Token) (f : JointTest n) :
    (A.source x).surface n (fields T v) f = (B.source y).surface n (fields U v) f := by
  have p := (A.source x).boundary n (fields T v) _ (increasing n) f
  have q := (B.source y).boundary n (fields U v) _ (increasing n) f
  refine tendsto_nhds_unique (p.congr' ?_) q
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_congr_ae (Eventually.of_forall fun z => congrArg (· * f z)
    (continuation A B a d e v (shifted_tube t ht _ (increasing n) z) (spatialPoints z)))

theorem minkowski (v : Fin n → C.Token) (f : Fin n → TestFunction) :
    (A.phaseTheory x).2.fields.vacuumExpectation (fields T v) f =
      (B.phaseTheory y).2.fields.vacuumExpectation (fields U v) f := by
  obtain ⟨u,hu,pu⟩ := (A.source x).tensor n (fields T v) f
  obtain ⟨w,hw,pw⟩ := (B.source y).tensor n (fields U v) f
  have b : u = w := by ext z; rw [hu,hw]
  rw [← pu,← pw,b]
  exact boundary A B a d e v w

variable (hT : T.Reconstructed) (hU : U.Reconstructed)
include hT hU

theorem sorted (v : Fin n → C.Token) {q : Points n} (hq : q ∈ WilsonFamily.separated n)
    (h : Monotone fun i => time (q i)) :
    T.correlation (some x) (T.project ∘ v) q = U.correlation (some y) (U.project ∘ v) q := by
  have p := ((hT.smooth (some x) (T.project ∘ v)).continuousOn q hq).tendsto.comp (limit h)
  have u := ((hU.smooth (some y) (U.project ∘ v)).continuousOn q hq).tendsto.comp (limit h)
  refine tendsto_nhds_unique (p.congr' ?_) u
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ordered A B a d e v (displace h ht)

theorem euclidean (v : Fin n → C.Token) {q : Points n} (hq : q ∈ WilsonFamily.separated n) :
    T.correlation (some x) (T.project ∘ v) q = U.correlation (some y) (U.project ∘ v) q := by
  let σ := Tuple.sort (fun i => time (q i))
  let r : Points n := WithLp.toLp 2 (q.ofLp ∘ σ)
  have hr : r ∈ WilsonFamily.separated n := fun _ _ h => σ.injective (hq h)
  rw [← hT.permutation (some x) _ q hq σ,← hU.permutation (some y) _ q hq σ]
  exact sorted A B a d e hT hU (v ∘ σ) hr (Tuple.monotone_sort (fun i => time (q i)))

theorem all_words : signature T x = signature U y := by
  funext w
  exact euclidean A B a d e hT hU (fun i => (w.val.get i).2) (separated_list w.property)

omit B e hU in
theorem separates {M : Maxwell.Reference g} {D : WilsonData M C} (l : Law D T) :
    Function.Injective (reading δ S T) :=
  fun _ _ h => l.separates (all_words A A a d h hT hT)

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.heights
#print axioms WilsonPublicCheck.Sparse.increasing
#print axioms WilsonPublicCheck.Sparse.displace
#print axioms WilsonPublicCheck.Sparse.limit
#print axioms WilsonPublicCheck.Sparse.boundary
#print axioms WilsonPublicCheck.Sparse.minkowski
#print axioms WilsonPublicCheck.Sparse.sorted
#print axioms WilsonPublicCheck.Sparse.euclidean
#print axioms WilsonPublicCheck.Sparse.all_words
#print axioms WilsonPublicCheck.Sparse.separates
