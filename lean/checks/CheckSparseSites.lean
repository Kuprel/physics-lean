import math.SparseIdentity
import CheckCopies

/-!
# Sparse probes of a Wilson hierarchy

Every sampled word uses times separated by at least a third of
one time unit. The set of possible sites can be countable, even
though the allowed times are far from dense.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology YangMills Wilson Wilson.ObservablePhases
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g} {δ : ℕ → ℝ} {S : Set Space} {n : ℕ}

def clock (δ : ℕ → ℝ) (t : ℝ) := ∃ j : ℤ, ∃ k, t = (j:ℝ) + δ k ∨ t = (j:ℝ) - δ k

def admitted (δ : ℕ → ℝ) (S : Set Space) (x : Spacetime) :=
  clock δ (time x) ∧ spatial x ∈ S

def spaced (x y : Spacetime) := time x + 1/3 ≤ time y

def allowed (δ : ℕ → ℝ) (S : Set Space) (w : ObservablePhases.Word C) :=
  (∀ p ∈ w, admitted δ S p.1) ∧ (w.map Prod.fst).Pairwise spaced

theorem distinct {w : ObservablePhases.Word C} (h : allowed δ S w) : (w.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact h.2.imp fun a v => by subst_vars; unfold spaced at a; linarith

abbrev Probe (C : WilsonFamily g) (δ : ℕ → ℝ) (S : Set Space) :=
  {w : SeparatedWord C // allowed δ S w.val}

def site (x : Space) (r : ℝ) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => x i) r)

theorem site_time (x : Space) (r : ℝ) : time (site x r) = r := by
  simp only [time,site,timeAxis,Fin.snoc_last]

theorem site_space (x : Space) (r : ℝ) : spatial (site x r) = x := by
  ext i
  simp [site,spatial]

def sample (δ : ℕ → ℝ) (k : Fin n → ℕ) (u : Fin n → Space) : Points n :=
  WithLp.toLp 2 fun i => site (u i) ((i.val:ℝ) + δ (k i))

theorem sample_time (k : Fin n → ℕ) (u : Fin n → Space) (i : Fin n) :
    time (sample δ k u i) = (i.val:ℝ) + δ (k i) := site_time _ _

theorem sample_space (k : Fin n → ℕ) (u : Fin n → Space) :
    Hierarchy.spatialPoints (sample δ k u) = u := funext fun _ => site_space _ _

theorem sample_grid (k : Fin n → ℕ) (u : Fin n → Space) :
    Hierarchy.imaginaryTimes (sample δ k u) = SparseTube.grid (δ ∘ k) := by
  funext i
  change (time (sample δ k u i) : ℂ) * Complex.I = _
  rw [sample_time,Complex.ofReal_add,Complex.ofReal_natCast]
  rfl

variable (a : SparseTube.Sampling δ)
include a

theorem sample_gap (k : Fin n → ℕ) (u : Fin n → Space) {i j : Fin n} (h : i < j) :
    spaced (sample δ k u i) (sample δ k u j) := by
  unfold spaced
  rw [sample_time,sample_time]
  have e : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  linarith [(abs_lt.mp (a.small (k i))).2,(abs_lt.mp (a.small (k j))).1]

theorem sample_order (k : Fin n → ℕ) (u : Fin n → Space) :
    StrictMono fun i => time (sample δ k u i) := by
  intro i j h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/3)) (sample_gap a k u h)

theorem sample_good (k : Fin n → ℕ) (u : Fin n → Space) :
    sample δ k u ∈ WilsonFamily.separated n :=
  fun _ _ e => (sample_order a k u).injective (congrArg time e)

def probe (v : Fin n → C.Token) (k : Fin n → ℕ) (u : Fin n → Space)
    (h : ∀ i, u i ∈ S) : Probe C δ S :=
  ⟨pack C v (sample δ k u) (sample_good a k u),by
    constructor
    · intro p e
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
      change admitted δ S (sample δ k u i)
      refine ⟨⟨i.val,k i,Or.inl ?_⟩,?_⟩
      · simpa using sample_time (δ := δ) k u i
      change spatial (site (u i) ((i.val:ℝ) + δ (k i))) ∈ S
      rw [site_space]
      exact h i
    · simp only [pack,List.map_ofFn,List.pairwise_ofFn,Function.comp_apply]
      exact fun _ _ e => sample_gap a k u e⟩

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.clock
#print axioms WilsonPublicCheck.Sparse.admitted
#print axioms WilsonPublicCheck.Sparse.spaced
#print axioms WilsonPublicCheck.Sparse.allowed
#print axioms WilsonPublicCheck.Sparse.distinct
#print axioms WilsonPublicCheck.Sparse.Probe
#print axioms WilsonPublicCheck.Sparse.site
#print axioms WilsonPublicCheck.Sparse.site_time
#print axioms WilsonPublicCheck.Sparse.site_space
#print axioms WilsonPublicCheck.Sparse.sample
#print axioms WilsonPublicCheck.Sparse.sample_time
#print axioms WilsonPublicCheck.Sparse.sample_space
#print axioms WilsonPublicCheck.Sparse.sample_grid
#print axioms WilsonPublicCheck.Sparse.sample_gap
#print axioms WilsonPublicCheck.Sparse.sample_order
#print axioms WilsonPublicCheck.Sparse.sample_good
#print axioms WilsonPublicCheck.Sparse.probe
