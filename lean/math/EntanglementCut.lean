import math.BranchEntropy
import math.GraphFlux

/-!
# Entropy bounds across cuts of arbitrary interaction graphs

For a fixed measurement branch, a two-site gate crossing a cut multiplies
the number of product terms by at most four. Internal operations do not
increase the count. A matching uses each vertex at most once. The orientation
chosen for an edge only affects its signed flux, never this bound.
-/

noncomputable section
namespace Theory.BranchEntropy.Circuit

variable {V : Type*} [DecidableEq V]
abbrev Word (V : Type*) := V → Bool
abbrev Wave (V : Type*) := Word V → ℂ
abbrev Pair := Bool × Bool

structure Gate (V : Type*) where
  u : V
  v : V
  mat : Matrix Pair Pair ℂ

def put (s : Word V) (u : V) (a : Bool) : Word V :=
  fun w => if w = u then a else s w

/-- Matrix multiplication on the ordered pair of sites `(u,v)`. -/
def Gate.act (g : Gate V) (ψ : Wave V) (s : Word V) : ℂ :=
  ∑ z : Pair, g.mat (s g.u, s g.v) z * ψ (put (put s g.u z.1) g.v z.2)

/-- The bit string taking its coordinates in `R` from `s` and all others from `t`. -/
def paste (R : Finset V) (s t : Word V) : Word V :=
  fun w => if w ∈ R then s w else t w

/-- A sum of at most `2 ^ q` product amplitudes across the specified cut. -/
def Split (R : Finset V) (ψ : Wave V) (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K ≤ 2 ^ q ∧
    ∃ f h : K → Wave V, ∀ s t, ψ (paste R s t) = ∑ k, f k s * h k t

variable {R : Finset V} {ψ : Wave V} {q : ℕ} {g : Gate V}

theorem Split.mono (h : Split R ψ q) {p : ℕ} (hle : q ≤ p) : Split R ψ p := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  exact ⟨K, inst, hk.trans (Nat.pow_le_pow_right (by decide) hle), f, j, hf⟩

theorem Split.compl [Fintype V] (h : Split R ψ q) : Split Rᶜ ψ q := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  refine ⟨K, inst, hk, j, f, fun s t => ?_⟩
  have he : paste Rᶜ s t = paste R t s := by ext; simp [paste, ite_not]
  rw [he, hf]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem put_left {u : V} (hu : u ∈ R) (s t : Word V) (a : Bool) :
    put (paste R s t) u a = paste R (put s u a) t := by
  funext w
  by_cases hw : w = u
  · simp [hw, put, paste, hu]
  · simp [put, paste, hw]

theorem put_right {v : V} (hv : v ∉ R) (s t : Word V) (b : Bool) :
    put (paste R s t) v b = paste R s (put t v b) := by
  funext w
  by_cases hw : w = v
  · simp [hw, put, paste, hv]
  · simp [put, paste, hw]

/-- A gate internal to one side changes only the factors on that side. -/
theorem Split.inside (h : Split R ψ q) (hu : g.u ∈ R) (hv : g.v ∈ R) :
    Split R (g.act ψ) q := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  refine ⟨K, inst, hk, fun k => g.act (f k), j, fun s t => ?_⟩
  simp only [Gate.act, put_left hu, put_left hv, hf, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [paste, hu, hv, mul_assoc]

/-- Across the cut one expands over the output and input bits on the first
site of the gate. Four terms per old summand suffice, at a cost of two bits. -/
theorem Split.cross (h : Split R ψ q) (hu : g.u ∈ R) (hv : g.v ∉ R) :
    Split R (g.act ψ) (q + 2) := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  refine ⟨Pair × K, inferInstance, ?_, fun p s =>
    if p.1.1 = s g.u then f p.2 (put s g.u p.1.2) else 0,
    fun p t => ∑ b : Bool, g.mat (p.1.1, t g.v) (p.1.2, b) * j p.2 (put t g.v b),
    fun s t => ?_⟩
  · simp only [Pair, Fintype.card_prod, Fintype.card_bool, pow_add]
    omega
  simp only [Gate.act, put_left hu, put_right hv, hf, Fintype.sum_prod_type, ite_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp [paste, hu, hv, mul_left_comm]

/-- The computational basis input with all bits zero. -/
def vacuum [Fintype V] : Wave V := fun w => if w = (fun _ => false) then 1 else 0

theorem vacuum_split [Fintype V] (R : Finset V) : Split R vacuum 0 := by
  let z : Word V := fun _ => false
  refine ⟨Unit, inferInstance, by simp, fun _ s => vacuum (paste R s z),
    fun _ t => vacuum (paste R z t), fun s t => ?_⟩
  have hh : paste R s t = z ↔ paste R s z = z ∧ paste R z t = z := by
    simp only [funext_iff, paste]
    constructor
    · intro he
      constructor <;> intro w <;> specialize he w <;> split <;> simp_all
    · rintro ⟨hs, ht⟩ w
      specialize hs w
      specialize ht w
      split <;> simp_all
  simp only [vacuum, ← show z = (fun _ : V => false) from rfl, hh, Fintype.sum_unique]
  split_ifs <;> simp_all

def Gate.touches (g : Gate V) (w : V) : Prop := w = g.u ∨ w = g.v

def Gate.crosses (R : Finset V) (g : Gate V) : Bool :=
  decide ((g.u ∈ R ∧ g.v ∉ R) ∨ (g.u ∉ R ∧ g.v ∈ R))

def Gate.innerSite (R : Finset V) (g : Gate V) : V := if g.u ∈ R then g.u else g.v

theorem Gate.touches_innerSite (R : Finset V) (g : Gate V) : g.touches (g.innerSite R) := by
  unfold Gate.touches Gate.innerSite
  split <;> simp

def run (gs : List (Gate V)) (ψ : Wave V) : Wave V :=
  gs.foldl (fun φ g => g.act φ) ψ

variable [Fintype V]

theorem Split.one_gate (h : Split R ψ q) (g : Gate V) :
    Split R (g.act ψ) (if g.crosses R then q + 2 else q) := by
  by_cases hu : g.u ∈ R <;> by_cases hv : g.v ∈ R
  · simpa [Gate.crosses, hu, hv] using h.inside hu hv
  · simpa [Gate.crosses, hu, hv] using h.cross hu hv
  · have hc := h.compl.cross (g := g) (Finset.mem_compl.mpr hu) (by simpa using hv)
    simpa [Gate.crosses, hu, hv] using hc.compl
  · have hc := h.compl.inside (g := g) (Finset.mem_compl.mpr hu) (Finset.mem_compl.mpr hv)
    simpa [Gate.crosses, hu, hv] using hc.compl

theorem Split.run (h : Split R ψ q) (gs : List (Gate V)) :
    Split R (run gs ψ) (q + 2 * (gs.filter (Gate.crosses R)).length) := by
  induction gs generalizing ψ q with
  | nil => simpa [run] using h
  | cons g gs ih =>
    have hs := ih (h.one_gate g)
    change Split R (Circuit.run gs (g.act ψ)) _
    apply hs.mono
    cases hx : g.crosses R <;> simp [List.filter, hx]
    omega

variable {E : Type*}

/-- Either orientation is allowed for an interacting pair. -/
def linked (G : FluxGraph V E) (u v : V) : Prop :=
  ∃ e, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

omit [DecidableEq V] [Fintype V] in
theorem flip_link {G : FluxGraph V E} {u v : V} (h : linked G u v) : linked G v u := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

open Classical in
def boundary (G : FluxGraph V E) (R : Finset V) : Finset V :=
  R.filter fun u => ∃ v, v ∉ R ∧ linked G u v

/-- Each layer is an arbitrary matching of the graph. The order recorded
in the list is the order in which its gates are applied. -/
structure Layer (G : FluxGraph V E) where
  gates : List (Gate V)
  adjacent : ∀ g ∈ gates, linked G g.u g.v
  matching : gates.Pairwise (fun g h => ∀ v, g.touches v → h.touches v → False)

variable {G : FluxGraph V E}

theorem Layer.crossings_le (l : Layer G) (S : Finset V) :
    (l.gates.filter (Gate.crosses S)).length ≤ (boundary G S).card := by
  classical
  let hits := (l.gates.filter (Gate.crosses S)).map (Gate.innerSite S)
  have hn : hits.Nodup := by
    unfold hits List.Nodup
    rw [List.pairwise_map, List.pairwise_filter]
    apply l.matching.imp
    intro g h hdis _ _ he
    exact hdis _ (g.touches_innerSite S) (he.symm ▸ h.touches_innerSite S)
  have hsub : hits.toFinset ⊆ boundary G S := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨hmem, hcross⟩ := List.mem_filter.mp hg
    have hadj := l.adjacent g hmem
    apply Finset.mem_filter.mpr
    rcases of_decide_eq_true hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [Gate.innerSite, ite_eq_left hu]
      exact ⟨hu, g.v, hv, hadj⟩
    · rw [Gate.innerSite, ite_eq_right hu]
      refine ⟨hv, g.u, hu, ?_⟩
      exact flip_link hadj
  simpa [List.toFinset_card_of_nodup hn, hits] using Finset.card_le_card hsub

/-- Execute layers in list order, starting at a specified wavefunction. -/
def evolve (ls : List (Layer G)) (φ : Wave V) : Wave V :=
  ls.foldl (fun ψ l => run l.gates ψ) φ

theorem Split.evolve {S : Finset V} {φ : Wave V}
    (h : Split S φ q) (ls : List (Layer G)) :
    Split S (evolve ls φ) (q + 2 * ls.length * (boundary G S).card) := by
  induction ls generalizing φ q with
  | nil => simpa [evolve] using h
  | cons l ls ih =>
    apply (ih (h.run l.gates)).mono
    have hle := l.crossings_le S
    simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega

/-- A full string `x` specifies the outcome on the measured sites only.
The remaining entries are overwritten by the row and column indices. -/
def pin (P : Finset V) (i : ↥P → Bool) (x : Word V) : Word V :=
  fun v => if h : v ∈ P then i ⟨v, h⟩ else x v

def branch (P Q : Finset V) (ψ : Wave V) (x : Word V) :
    Matrix (↥P → Bool) (↥Q → Bool) ℂ :=
  Matrix.of fun i j => ψ (pin P i (pin Q j x))

omit [Fintype V] in
/-- No normalization factor is used in the rank bound. It remains true for
every postselection, including ones of probability zero. -/
theorem Split.branch_rank {P Q : Finset V} (h : Split R ψ q)
    (hp : P ⊆ R) (hq : Disjoint Q R) (x : Word V) :
    (branch P Q ψ x).rank ≤ 2 ^ q := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  let F : Matrix (↥P → Bool) K ℂ := Matrix.of fun i k => f k (pin P i x)
  let G : Matrix K (↥Q → Bool) ℂ := Matrix.of fun k i => j k (pin Q i x)
  have he : branch P Q ψ x = F * G := by
    ext i l
    have hpaste : pin P i (pin Q l x) = paste R (pin P i x) (pin Q l x) := by
      funext v
      by_cases hv : v ∈ R
      · have hn : v ∉ Q := fun h' => Finset.disjoint_left.mp hq h' hv
        simp [pin, paste, hv, hn]
      · have hn : v ∉ P := fun h' => hv (hp h')
        simp [pin, paste, hv, hn]
    simp only [branch, F, G, Matrix.of_apply, Matrix.mul_apply, hpaste, hf]
  rw [he]
  exact (Matrix.rank_mul_le_left F G).trans (F.rank_le_card_width.trans hk)

/-- For every region S containing P and avoiding Q, the conditional entropy
on P after measuring the remaining sites outside P and Q is at most twice
the depth times the internal boundary size of S. -/
theorem entropy_cut {P Q S : Finset V} (hp : P ⊆ S) (hq : Disjoint Q S)
    (ls : List (Layer G)) (x : Word V)
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑(2 * ls.length * (boundary G S).card) := by
  have h := (vacuum_split S).evolve ls
  rw [zero_add] at h
  exact entropy_le_of_rank _ hw _ (h.branch_rank hp hq x)

/-- Reversing the cut gives an immediate bound in terms of the boundary of Q,
even for regions for which counting the sites in a thickened boundary is loose. -/
theorem entropy_other_boundary {P Q : Finset V} (h : Disjoint P Q)
    (ls : List (Layer G)) (x : Word V)
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑(2 * ls.length * (boundary G Q).card) := by
  have hs := ((vacuum_split Q).evolve ls).compl
  rw [zero_add] at hs
  exact entropy_le_of_rank _ hw _ (hs.branch_rank
    (fun _ hv => Finset.mem_compl.mpr (Finset.disjoint_left.mp h hv)) disjoint_compl_right x)

/-- An exact gate count gives a bound even without a layering, adjacency
assumptions or unitarity of the gates. -/
theorem entropy_crossings {P Q S : Finset V} (hp : P ⊆ S) (hq : Disjoint Q S)
    (gs : List (Gate V)) (x : Word V)
    (hw : 0 < weight (branch P Q (run gs vacuum) x)) :
    minEntropy (background (branch P Q (run gs vacuum) x)) ≤
      ↑(2 * (gs.filter (Gate.crosses S)).length) := by
  have h := (vacuum_split S).run gs
  rw [zero_add] at h
  exact entropy_le_of_rank _ hw _ (h.branch_rank hp hq x)

end Theory.BranchEntropy.Circuit
