import math.EventLaunchPair

/-!
# The launch limit on an unordered set of pairs

The observer keeps any set of pairs with nonzero dial readings
arbitrarily close to zero. On a single increasing branch through
launch this suffices. No timestamps, numbering or regular spacing
of the individual observations is supplied.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open JacobiEvolution Coupled

abbrev Batch := Set Pair

def near (p : Batch) : Filter Pair := comap dial (𝓝[≠] 0) ⊓ 𝓟 p

def tide (p : Batch) : ℝ := limUnder (near p) estimate

variable {m : ℕ} [NeZero m] {F : Tidal m} {i : Fin m} {p : Batch}

structure Records (p : Batch) (F : Tidal m) (i : Fin m) : Prop where
  populated : (near p).NeBot
  branch : ∃ I : Set ℝ, Describes i (fun e : I => sample F e.val) F (fun e => e.val) ∧
    p ⊆ measure F i '' I

theorem approaches (p : Batch) : Tendsto dial (near p) (𝓝[≠] 0) :=
  tendsto_comap.mono_left inf_le_left

theorem Records.limit (h : Records p F i) :
    Tendsto estimate (near p) (𝓝 (F.K 0 i i)) := by
  obtain ⟨I,b,sub⟩ := h.branch
  let J := range (fun e : I => e.val)
  have je : I = J := by ext; simp [J]
  let g := Function.invFunOn (coordinate i F) J
  have left : LeftInvOn g (coordinate i F) J := b.ordered.injOn.leftInvOn_invFunOn
  have gz : g 0 = 0 := (congrArg g (start i F).1.symm).trans (left b.launch)
  have c : ContinuousAt g 0 := b.inverse_cont ⟨0,b.launch,(start i F).1⟩
  have e : ∀ᶠ q in near p, measure F i (g (dial q)) = q ∧
      coordinate i F (g (dial q)) = dial q := by
    have mem : ∀ᶠ q in near p, q ∈ p := eventually_mem_set.mpr
      (mem_of_superset (inter_mem_inf (univ_mem) (mem_principal_self p)) inter_subset_right)
    filter_upwards [mem] with q hq
    obtain ⟨t,ht,rfl⟩ := sub hq
    rw [show dial (measure F i t) = coordinate i F t from (reads F i t).1,
      left (je ▸ ht : t ∈ J)]
    exact ⟨rfl,rfl⟩
  have a : Tendsto (g ∘ dial) (near p) (𝓝[≠] 0) := by
    obtain ⟨a,v⟩ := tendsto_nhdsWithin_iff.mp (approaches p)
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [gz] using (c.tendsto.comp a),?_⟩
    filter_upwards [e,v] with q k hn
    intro hz
    apply hn
    exact k.2.symm.trans ((congrArg (coordinate i F) hz).trans (start i F).1)
  apply ((launch F i).comp a).congr'
  filter_upwards [e] with q k using congrArg estimate k.1

theorem Records.recover (h : Records p F i) : tide p = F.K 0 i i := by
  let := h.populated
  exact h.limit.limUnder_eq

theorem possible (F : Tidal m) (i : Fin m) : ∃ p, Records p F i := by
  obtain ⟨I,h⟩ := some_branch i F
  refine ⟨measure F i '' I,?_,I,h,Subset.rfl⟩
  have je : range (fun e : I => e.val) = I := by ext; simp
  have mem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ range (fun e : I => e.val) :=
    mem_nhdsWithin_of_mem_nhds (h.domain.mem_nhds h.launch)
  have d : Tendsto (measure F i) (𝓝[≠] 0) (near (measure F i '' I)) := by
    apply tendsto_inf.mpr
    constructor
    · rw [tendsto_comap_iff]
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have c := ((coordinate_cont i F).continuousAt (x:=0)).tendsto
        rw [(start i F).1] at c
        apply (c.mono_left nhdsWithin_le_nhds).congr'
        exact Eventually.of_forall fun t => (reads F i t).1.symm
      · filter_upwards [mem,self_mem_nhdsWithin] with t ht ne
        intro eq
        exact ne (h.ordered.injOn ht h.launch
          (((reads F i t).1.symm.trans eq).trans (start i F).1.symm))
    · apply tendsto_principal.mpr
      filter_upwards [mem] with t ht using mem_image_of_mem _ (je ▸ ht : t ∈ I)
  exact d.neBot

/-- Only the launch value is fixed. The nearby matrix history is arbitrary. -/
def Shows (p : Batch) (k : ℝ) : Prop :=
  ∃ (F : Tidal 3) (i : Fin 3), F.K 0 i i = k ∧ Records p F i

theorem Shows.value {k : ℝ} (h : Shows p k) : tide p = k := by
  obtain ⟨_,_,e,b⟩ := h
  exact b.recover.trans e

theorem realizable (k : ℝ) : ∃ p, Shows p k := by
  let F : Tidal 3 := ⟨fun _ => k • (1 : Screen 3),continuous_const,
    fun _ => by simp [Matrix.IsSymm]⟩
  obtain ⟨p,b⟩ := possible F 0
  exact ⟨p,F,0,by simp [F],b⟩

end
end Theory.EventGeometry.Crossing
