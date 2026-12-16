import FromAxioms.CausalPatches

/-!
# A compactness failure forces escape along a causal chain

At each bad point pick a bad predecessor whose distance, capped at
one, is at least half the supremum of the possible capped distances.
If this chain converged, a single compact patch at its limit would
give a uniform positive lower bound on the late steps.
-/
namespace FromAxioms.CausalPatches
open Set Filter Topology Metric
noncomputable section
variable {M : Type*} [MetricSpace M] {J : M → M → Prop} {F : Set M}

def Ends (J : M → M → Prop) (F : Set M) : Prop :=
  ∀ c : ℕ → M, (∀ n, c n ∈ F) → (∀ n, J (c (n+1)) (c n)) →
    ∃ p, Tendsto c atTop (𝓝 p)

theorem bad_mem (hf : IsClosed F) (up : ∀ {x y}, x ∈ F → J x y → y ∈ F)
    {x : M} (hx : x ∉ good J F) : x ∈ F := by
  by_contra h
  obtain ⟨s,hs,hc,sub⟩ := exists_mem_nhds_isClosed_subset (hf.isOpen_compl.mem_nhds h)
  have e : pairs J F s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun _ he => sub he.2.1 (up he.1 he.2.2)
  apply hx
  exact ⟨s,hs,by rw [hc.closure_eq,e]; exact isCompact_empty⟩

theorem long_step (cover : ∀ x : M, ∃ P : Patch J, x ∈ interior P.K)
    (hj : ∀ {x y z}, J x y → J y z → J x z) (hf : IsClosed F)
    (x : {y : M // y ∉ good J F}) :
    ∃ y : {y : M // y ∉ good J F}, J y x ∧
      ∀ z : M, z ∉ good J F → J z x → min 1 (dist z x.val) ≤ 2 * dist y.val x.val := by
  let s := {d : ℝ | ∃ z : M, z ∉ good J F ∧ J z x ∧ d = min 1 (dist z x.val)}
  have hb : BddAbove s := ⟨1,by rintro _ ⟨z,_,_,rfl⟩; exact min_le_left _ _⟩
  obtain ⟨P,hp⟩ := cover x
  obtain ⟨z,hz,hb',hj'⟩ := P.escape hj hf hp x.property
  have ne : z ≠ x.val := by rintro rfl; exact hz.2 hp
  have hd : min 1 (dist z x.val) ∈ s := ⟨z,hb',hj',rfl⟩
  have hs := lt_of_lt_of_le (lt_min zero_lt_one (dist_pos.mpr ne)) (le_csSup hb hd)
  obtain ⟨d,⟨y,hy,he,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup ⟨_,hd⟩ (half_lt_self hs)
  refine ⟨⟨y,hy⟩,he,fun w hw hjw => ?_⟩
  refine (le_csSup hb (show min 1 (dist w x.val) ∈ s from ⟨w,hw,hjw,rfl⟩)).trans ?_
  exact (div_lt_iff₀' zero_lt_two).mp (hlt.trans_le (min_le_right _ _)) |>.le

theorem compact_past (cover : ∀ x : M, ∃ P : Patch J, x ∈ interior P.K)
    (hj : ∀ {x y z}, J x y → J y z → J x z) (hf : IsClosed F)
    (up : ∀ {x y}, x ∈ F → J x y → y ∈ F) (ends : Ends J F)
    {s : Set M} (hs : IsCompact s) : IsCompact (pairs J F s) := by
  apply compact_pairs hs
  intro x _
  by_contra hx
  choose step rule using long_step cover hj hf
  let seq : ℕ → {y : M // y ∉ good J F} := fun n => step^[n] ⟨x,hx⟩
  let c : ℕ → M := fun n => (seq n).val
  have eq (n : ℕ) : seq (n+1) = step (seq n) := Function.iterate_succ_apply' step n _
  have chain (n : ℕ) : J (c (n+1)) (c n) := by
    unfold c
    rw [eq]
    exact (rule _).1
  obtain ⟨p,hp⟩ := ends c (fun n => bad_mem hf up (seq n).property) chain
  obtain ⟨P,hP⟩ := cover p
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hP)
  have hnear : ∀ᶠ n in atTop, dist (c n) p < min 1 r / 8 := (Metric.tendsto_nhds.mp hp (min 1 r / 8) (by positivity))
  have hnear' : ∀ᶠ n in atTop, dist (c (n+1)) p < min 1 r / 8 :=
    Metric.tendsto_nhds.mp (hp.comp (tendsto_add_atTop_nat 1)) _ (by positivity)
  obtain ⟨n,hn,hn'⟩ := (hnear.and hnear').exists
  change dist (c (n+1)) p < min 1 r / 8 at hn'
  have hsmall : dist (c n) p < r := by linarith [min_le_right (1:ℝ) r]
  obtain ⟨z,hz,hb,hjz⟩ := P.escape hj hf (sub (mem_ball.mpr hsmall)) (seq n).property
  have hout : r ≤ dist z p := not_lt.mp (fun h => hz.2 (sub (mem_ball.mpr h)))
  have he : min 1 (dist z (c n)) ≤ 2 * dist (c (n+1)) (c n) := by
    unfold c
    rw [eq]
    exact (rule (seq n)).2 z hb hjz
  have t := dist_triangle (c (n+1)) p (c n)
  rw [dist_comm p (c n)] at t
  rcases le_total (1:ℝ) (dist z (c n)) with l|l
  · rw [min_eq_left l] at he
    linarith [min_le_left (1:ℝ) r]
  rw [min_eq_right l] at he
  linarith [dist_triangle z (c n) p,min_le_right (1:ℝ) r]
end
end FromAxioms.CausalPatches
