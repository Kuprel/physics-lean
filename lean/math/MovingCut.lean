import math.EntanglementCut
import Mathlib.Data.List.Pairwise

/-!
# Entropy bounds from cuts that change between layers

For each matching, put both ends of every gate on the same side. Only
sites that change sides between consecutive cuts need new binary indices.
A measured vertex separator lets both endpoint cuts be chosen freely.
-/

noncomputable section
namespace Theory.BranchEntropy.Circuit

variable {V : Type*} [DecidableEq V] {R S D : Finset V} {ψ : Wave V} {q : ℕ}

/-- The count of products is independent of the universe of the labels. -/
theorem split_of_products (K : Type*) [Fintype K] (hk : Fintype.card K ≤ 2 ^ q)
    (f j : K → Wave V) (hf : ∀ s t, ψ (paste R s t) = ∑ k, f k s * j k t) : Split R ψ q := by
  let e := (Fintype.equivFin K).symm
  refine ⟨Fin (Fintype.card K), inferInstance, by simpa using hk, f ∘ e, j ∘ e, ?_⟩
  exact fun s t => (hf s t).trans (Equiv.sum_comp e (fun k => f k s * j k t)).symm

/-- Pass from one cut to another by recording the bits on a set D
containing their symmetric difference. Each such bit costs at most one. -/
theorem Split.move (h : Split R ψ q)
    (agree : ∀ v, v ∉ D → (v ∈ R ↔ v ∈ S)) : Split S ψ (q + D.card) := by
  classical
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  let left (a : ↥D → Bool) (s : Word V) := ∀ v : ↥D, v.val ∈ S → a v = s v
  let right (a : ↥D → Bool) (t : Word V) := ∀ v : ↥D, v.val ∉ S → a v = t v
  refine split_of_products ((↥D → Bool) × K) ?_ (
    fun p s => if left p.1 s then f p.2 (pin D p.1 s) else 0)
    (fun p t => if right p.1 t then j p.2 (pin D p.1 t) else 0)
    (fun s t => ?_)
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, pow_add,
      Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hk
  let a : ↥D → Bool := fun v => paste S s t v
  have ha : left a s := fun v hv => by simp [a, paste, hv]
  have hb : right a t := fun v hv => by simp [a, paste, hv]
  have hp : paste S s t = paste R (pin D a s) (pin D a t) := by
    funext v
    by_cases hv : v ∈ D
    · simp [pin, hv, a, paste]
    · simp [pin, hv, paste, agree v hv]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [ite_eq_left ha, ite_eq_left hb]
    rw [← hf, ← hp]
  · intro b _ hne
    apply Finset.sum_eq_zero
    intro k _
    by_cases hl : left b s
    · have hr : ¬ right b t := by
        intro hr
        apply hne
        funext v
        by_cases hv : v.val ∈ S
        · exact (hl v hv).trans (ha v hv).symm
        · exact (hr v hv).trans (hb v hv).symm
      simp [hr]
    · simp [hl]
  · simp

/-- A matching is compatible with a cut if it has no crossing gate. -/
def Closed (R : Finset V) (gs : List (Gate V)) : Prop :=
  ∀ g ∈ gs, g.u ∈ R ↔ g.v ∈ R

/-- No gate in this list jumps directly from the fixed left region L
to the fixed right region outside H. -/
def Respects (L H : Finset V) (gs : List (Gate V)) : Prop :=
  ∀ g ∈ gs, (g.u ∈ L → g.v ∈ H) ∧ (g.v ∈ L → g.u ∈ H)

def Matching (gs : List (Gate V)) : Prop :=
  gs.Pairwise (fun g h => ∀ v, g.touches v → h.touches v → False)

variable {L H : Finset V} {gs : List (Gate V)}

/-- Assign each gate touching the fixed left region to the left. All
remaining gates can be assigned to the right because the layer is disjoint. -/
theorem exists_closed_cut (lh : L ⊆ H) (hm : Matching gs) (hr : Respects L H gs) :
    ∃ S, L ⊆ S ∧ S ⊆ H ∧ Closed S gs := by
  classical
  let active (g : Gate V) := g.u ∈ L ∨ g.v ∈ L
  let S := H.filter fun v => v ∈ L ∨ ∃ g ∈ gs, g.touches v ∧ active g
  refine ⟨S, fun v hv => Finset.mem_filter.mpr ⟨lh hv, Or.inl hv⟩,
    Finset.filter_subset _ _, ?_⟩
  have : Std.Symm (fun g h : Gate V => ∀ v, g.touches v → h.touches v → False) :=
    ⟨fun _ _ h v hv hv' => h v hv' hv⟩
  have same (g : Gate V) (hg : g ∈ gs) (v : V) (hv : g.touches v) :
      v ∈ S ↔ active g := by
    constructor
    · intro hs
      rcases (Finset.mem_filter.mp hs).2 with h | ⟨g', hg', hv', ha⟩
      · rcases hv with rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
      · have he : g = g' := by
          by_contra hne
          exact List.Pairwise.forall hm hg hg' hne v hv hv'
        exact he.symm ▸ ha
    · intro ha
      obtain ⟨hu, hw⟩ := hr g hg
      have hH : v ∈ H := by
        rcases hv with rfl | rfl
        · exact ha.elim (fun h => lh h) hw
        · exact ha.elim hu (fun h => lh h)
      exact Finset.mem_filter.mpr ⟨hH, Or.inr ⟨g,hg,hv,ha⟩⟩
  exact fun g hg => (same g hg _ (Or.inl rfl)).trans (same g hg _ (Or.inr rfl)).symm

/-- Move the cut between two choices of side for the same separator. -/
theorem Split.transfer (h : Split R ψ q) (lr : L ⊆ R) (rh : R ⊆ H)
    (ls : L ⊆ S) (sh : S ⊆ H) : Split S ψ (q + (H \ L).card) := by
  apply h.move
  intro v hv
  by_cases hl : v ∈ L
  · exact iff_of_true (lr hl) (ls hl)
  · have hn : v ∉ H := fun h => hv (Finset.mem_sdiff.mpr ⟨h, hl⟩)
    exact iff_of_false (fun h => hn (rh h)) (fun h => hn (sh h))

/-- Apply the gate lists in order. The representation is independent of
any geometry, so it also covers different interaction graphs at each step. -/
def layers (ls : List (List (Gate V))) (φ : Wave V) : Wave V :=
  ls.foldl (fun α l => run l α) φ

def Separated (L H : Finset V) (ls : List (List (Gate V))) : Prop :=
  ∀ gs ∈ ls, Matching gs ∧ Respects L H gs

variable [Fintype V] {ls : List (List (Gate V))}

theorem Split.closed_run (h : Split R ψ q) (hc : Closed R gs) : Split R (Circuit.run gs ψ) q := by
  induction gs generalizing ψ with
  | nil => exact h
  | cons g gs ih =>
    apply ih _ (fun e he => hc e (List.mem_cons_of_mem _ he))
    have he := hc g (List.mem_cons_self ..)
    have hno : g.crosses R = false := by simp [Gate.crosses, he]
    simpa only [hno, Bool.false_eq_true, ↓reduceIte] using h.one_gate g

/-- From an existing cut, change sides at most once per separator qubit
at each subsequent layer. The terminal cut is allowed to vary. -/
theorem Split.follow (h : Split R ψ q) (lr : L ⊆ R) (rh : R ⊆ H)
    (sep : Separated L H ls) :
    ∃ S, L ⊆ S ∧ S ⊆ H ∧ Split S (layers ls ψ) (q + ls.length * (H \ L).card) := by
  induction ls generalizing R ψ q with
  | nil => exact ⟨R, lr, rh, by simpa [layers] using h⟩
  | cons g ls ih =>
    obtain ⟨hm,hr⟩ := sep g (List.mem_cons_self ..)
    obtain ⟨S,hls,hsh,hc⟩ := exists_closed_cut (lr.trans rh) hm hr
    obtain ⟨T,hlt,hth,ht⟩ := ih ((h.transfer lr rh hls hsh).closed_run hc) hls hsh
      (fun e he => sep e (List.mem_cons_of_mem _ he))
    refine ⟨T,hlt,hth,?_⟩
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (ls.length * _), ← Nat.add_assoc]
    exact ht

/-- If the input has a uniform bound across all eligible cuts, the first
layer is free. For a product state take q = 0. The empty list is included. -/
theorem moving_split (lh : L ⊆ H) (sep : Separated L H ls)
    (input : ∀ S, L ⊆ S → S ⊆ H → Split S ψ q) :
    ∃ S, L ⊆ S ∧ S ⊆ H ∧
      Split S (layers ls ψ) (q + (ls.length - 1) * (H \ L).card) := by
  cases ls with
  | nil => exact ⟨L, Finset.Subset.refl _, lh, by simpa [layers] using input L (by simp) lh⟩
  | cons g ls =>
    obtain ⟨hm,hr⟩ := sep g (List.mem_cons_self ..)
    obtain ⟨S,hls,hsh,hc⟩ := exists_closed_cut lh hm hr
    exact ((input S hls hsh).closed_run hc).follow hls hsh
      (ls := ls) (fun e he => sep e (List.mem_cons_of_mem _ he))

variable {P Q : Finset V}

/-- The separator H ∖ L is entirely measured. Postselection costs nothing
because every terminal cut contains P and avoids Q. -/
theorem rank_separator (lh : L ⊆ H) (hp : P ⊆ L) (hq : Disjoint Q H)
    (sep : Separated L H ls) (input : ∀ S, L ⊆ S → S ⊆ H → Split S ψ q)
    (x : Word V) :
    (branch P Q (layers ls ψ) x).rank ≤ 2 ^ (q + (ls.length - 1) * (H \ L).card) := by
  obtain ⟨_, hls, hsh, h⟩ := moving_split lh sep input
  exact h.branch_rank (hp.trans hls) (hq.mono_right hsh) x

theorem entropy_separator (lh : L ⊆ H) (hp : P ⊆ L) (hq : Disjoint Q H)
    (sep : Separated L H ls) (input : ∀ S, L ⊆ S → S ⊆ H → Split S ψ q)
    (x : Word V) (hw : 0 < weight (branch P Q (layers ls ψ) x)) :
    minEntropy (background (branch P Q (layers ls ψ) x)) ≤
      ↑(q + (ls.length - 1) * (H \ L).card) :=
  entropy_le_of_rank _ hw _ (rank_separator lh hp hq sep input x)

/-- If the separator also contains output sites, close the cut at a
prescribed final set. No move is necessary at depth zero. -/
theorem entropy_terminal (lr : L ⊆ R) (rh : R ⊆ H) (hp : P ⊆ R) (hq : Disjoint Q R)
    (sep : Separated L H ls) (input : ∀ S, L ⊆ S → S ⊆ H → Split S ψ q)
    (x : Word V) (hw : 0 < weight (branch P Q (layers ls ψ) x)) :
    minEntropy (background (branch P Q (layers ls ψ) x)) ≤
      ↑(q + ls.length * (H \ L).card) := by
  apply entropy_le_of_rank _ hw
  suffices h : Split R (layers ls ψ) (q + ls.length * (H \ L).card) from
    h.branch_rank hp hq x
  by_cases he : ls = []
  · subst ls
    simpa [layers] using input R lr rh
  obtain ⟨S,hls,hsh,h⟩ := moving_split (lr.trans rh) sep input
  have ht := h.transfer hls hsh lr rh
  rw [Nat.add_assoc, ← Nat.succ_mul, show (ls.length - 1).succ = ls.length by
    have := List.length_pos_iff.mpr he
    omega] at ht
  exact ht

variable {E : Type*} {G : FluxGraph V E}

omit [Fintype V] in
theorem layers_eq (ls : List (Layer G)) (ψ : Wave V) :
    layers (ls.map Layer.gates) ψ = evolve ls ψ := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons l ls ih => exact ih (run l.gates ψ)

omit [DecidableEq V] [Fintype V] in
theorem graph_separated (h : ∀ u ∈ L, ∀ v, linked G u v → v ∈ H)
    (ls : List (Layer G)) : Separated L H (ls.map Layer.gates) := by
  intro gs hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hg
  refine ⟨l.matching, fun g hg => ⟨fun hu => h _ hu _ (l.adjacent g hg), fun hv => h _ hv _ ?_⟩⟩
  exact flip_link (l.adjacent g hg)

/-- Only the changes of cut between layers contribute when the sites
of the separator all lie in the measured region. -/
theorem entropy_graph_separator (lh : L ⊆ H)
    (h : ∀ u ∈ L, ∀ v, linked G u v → v ∈ H) (hp : P ⊆ L) (hq : Disjoint Q H)
    (ls : List (Layer G)) (x : Word V)
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑((ls.length - 1) * (H \ L).card) := by
  rw [← layers_eq] at hw ⊢
  simpa only [Nat.zero_add, List.length_map] using entropy_separator lh hp hq
    (graph_separated h ls) (fun S _ _ => vacuum_split S) x hw

/-- A fixed final cut incurs at most one bit per internal boundary
site per layer, including the final return to the prescribed cut. -/
theorem entropy_moving_cut (hp : P ⊆ R) (hq : Disjoint Q R)
    (ls : List (Layer G)) (x : Word V)
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑(ls.length * (boundary G R).card) := by
  have h : ∀ u ∈ R \ boundary G R, ∀ v, linked G u v → v ∈ R := by
    intro u hu v hv
    obtain ⟨hr,hb⟩ := Finset.mem_sdiff.mp hu
    by_contra hn
    classical
    exact hb (Finset.mem_filter.mpr ⟨hr, v, hn, hv⟩)
  rw [← layers_eq] at hw ⊢
  have hb : R \ (R \ boundary G R) ⊆ boundary G R := by
    intro v hv
    obtain ⟨hr,hd⟩ := Finset.mem_sdiff.mp hv
    exact of_not_not (fun hn => hd (Finset.mem_sdiff.mpr ⟨hr,hn⟩))
  have he := entropy_terminal (show R \ boundary G R ⊆ R from Finset.sdiff_subset)
    (Finset.Subset.refl R) hp hq (graph_separated h ls) (fun S _ _ => vacuum_split S) x hw
  simp only [Nat.zero_add, List.length_map] at he
  exact he.trans (by exact_mod_cast Nat.mul_le_mul_left ls.length (Finset.card_le_card hb))

end Theory.BranchEntropy.Circuit
