import checks.CheckSparseSites

/-!
# Recovering the full complex-time functions in a Wilson phase

The continuation is applied separately in each phase. The two
hierarchies may have different character and field spaces.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology YangMills Wilson Wilson.ObservablePhases
open scoped Classical

open Hierarchy Reconstruction
variable {g : GaugeGroup} {C : WilsonFamily g} {δ : ℕ → ℝ} {S : Set Space} {n : ℕ}
  {T U : Hierarchy C}

def reading (δ : ℕ → ℝ) (S : Set Space) (T : Hierarchy C) (x : T.Character)
    (w : Probe C δ S) := signature T x w.val

theorem reading_continuous (δ : ℕ → ℝ) (S : Set Space) (h : T.Reconstructed) :
    Continuous (reading δ S T) := continuous_pi fun w => signature_continuous h w.val

def fields (T : Hierarchy C) (v : Fin n → C.Token) : Fin n → T.labels.carrier :=
  fun i => T.toLabel (T.project (v i)).1 (T.project (v i)).2

def wave (A : Phases T) (x : T.Character) (v : Fin n → C.Token)
    (z : ComplexTimes n) (s : SpatialPoints n) :=
  (A.source x).wave n z s (fields T v)

variable (A : Phases T) (B : Phases U) {x : T.Character} {y : U.Character}

theorem wave_regular (v : Fin n → C.Token) {z : ComplexTimes n}
    (h : z ∈ orderedTube n) : Continuous (wave A x v z) := by
  exact ((A.source x).continuous n (fields T v)).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨h,mem_univ _⟩)

theorem restriction (v : Fin n → C.Token) (q : Points n)
    (h : StrictMono fun i => time (q i)) :
    wave A x v (imaginaryTimes q) (spatialPoints q) =
    T.correlation (some x) (T.project ∘ v) q :=
  (A.source x).euclidean n (T.project ∘ v) q h

variable (a : SparseTube.Sampling δ)
include a

theorem measured (v : Fin n → C.Token) (k : Fin n → ℕ) (u : Fin n → Space)
    (h : ∀ i, u i ∈ S) :
    wave A x v (SparseTube.grid (δ ∘ k)) u =
      reading δ S T x (probe a v k u h) := by
  have r := restriction A (x := x) v (sample δ k u) (sample_order a k u)
  rw [sample_grid,sample_space] at r
  exact r.trans (signature_pack T x v _ (sample_good a k u)).symm

variable (d : Dense S) (e : reading δ S T x = reading δ S U y)
include d e

theorem continuation (v : Fin n → C.Token) {z : ComplexTimes n} (hz : z ∈ orderedTube n)
    (s : SpatialPoints n) : wave A x v z s = wave B y v z s := by
  refine SparseTube.determine (f := fun u => wave A x v u s)
    (g := fun u => wave B y v u s) ((A.source x).holomorphic n (fields T v) s)
    ((B.source y).holomorphic n (fields U v) s) a ?_ hz
  intro k
  have h := SparseTube.inside (SparseTube.grid_in (r := δ ∘ k) (fun i => a.small (k i)))
  apply congrFun _ s
  apply Continuous.ext_on (dense_pi (s := fun _ : Fin n => S) univ (fun _ _ => d))
    (wave_regular A v h) (wave_regular B v h)
  intro u hu
  have p : ∀ i, u i ∈ S := fun i => hu i (mem_univ _)
  rw [measured A a v k u p,measured B a v k u p,e]

include A B in
theorem ordered (v : Fin n → C.Token) {q : Points n}
    (h : StrictMono fun i => time (q i)) :
    T.correlation (some x) (T.project ∘ v) q = U.correlation (some y) (U.project ∘ v) q := by
  rw [← restriction A v q h,← restriction B v q h]
  apply continuation A B a d e
  simpa only [orderedTube,mem_ofPred_eq,imaginaryTimes,Complex.mul_I_im,Complex.ofReal_re] using h

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.reading
#print axioms WilsonPublicCheck.Sparse.reading_continuous
#print axioms WilsonPublicCheck.Sparse.fields
#print axioms WilsonPublicCheck.Sparse.wave
#print axioms WilsonPublicCheck.Sparse.wave_regular
#print axioms WilsonPublicCheck.Sparse.restriction
#print axioms WilsonPublicCheck.Sparse.measured
#print axioms WilsonPublicCheck.Sparse.continuation
#print axioms WilsonPublicCheck.Sparse.ordered
