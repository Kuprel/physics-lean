import FromAxioms.CausalLinks
import FromAxioms.CausalEscape

/-!
# From Cauchy crossing to endpoints of causal chains

Interpolate consecutive terms by causal arcs on consecutive unit
intervals. This gives a continuous half-line whose integer samples are
the original chain. The Cauchy assumption concerns continuous curves:
every past-inextendible causal curve starting on or above the surface
must meet the surface. On an acausal surface any further past motion
that stays on or above it is constant.
-/
namespace FromAxioms.CausalPatches
open Set Topology Filter
noncomputable section
variable {M : Type*} [MetricSpace M] {J : M → M → Prop} {F G : Set M}

theorem Arc.glue {c : ℝ → M} {a b d : ℝ} (h : Arc J c a b) (k : Arc J c b d)
    (hab : a ≤ b) (hbd : b ≤ d) (tr : ∀ {x y z}, J x y → J y z → J x z) :
    Arc J c a d := by
  have hc := h.1.union_of_isClosed k.1 isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc hab hbd] at hc
  refine ⟨hc,?_⟩
  intro x y ax xy yd
  rcases le_total y b with h'|h'
  · exact h.2 x y ax xy h'
  rcases le_total b x with k'|k'
  · exact k.2 x y k' xy yd
  exact tr (h.2 x b ax k' le_rfl) (k.2 b y le_rfl h' yd)

def Past (J : M → M → Prop) (c : ℝ → M) :=
  ContinuousOn c (Ici 0) ∧ ∀ s t, 0 ≤ s → s ≤ t → J (c t) (c s)

theorem interpolate (paths : Paths J) (tr : ∀ {x y z}, J x y → J y z → J x z)
    (x : ℕ → M) (chain : ∀ n, J (x (n+1)) (x n)) :
    ∃ c : ℝ → M, Past J c ∧ ∀ n : ℕ, c n = x n := by
  choose f arc start stop using fun n => paths.reverse (x n) (x (n+1)) (chain n)
  let c (t : ℝ) := f ⌊t⌋₊ (t - ⌊t⌋₊)
  have sample (n : ℕ) : c n = x n := by simp [c,start]
  have piece (n : ℕ) : Arc (rev J) c n (n+1) := by
    have e : EqOn c (fun t => f n (t-n)) (Icc (n:ℝ) (n+1)) := by
      intro t ht
      rcases ht.2.eq_or_lt with h|h
      · rw [h,← Nat.cast_add_one,sample]
        simp [stop]
      have he := (Nat.floor_eq_iff (by exact (Nat.cast_nonneg n).trans ht.1)).mpr ⟨ht.1,h⟩
      simp only [c,he]
    constructor
    · apply ContinuousOn.congr _ e
      exact (arc n).1.comp (f:=fun t : ℝ => t - n) (by fun_prop)
        (fun t ht => ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩)
    intro a b ha h hb
    rw [e ⟨ha,h.trans hb⟩,e ⟨ha.trans h,hb⟩]
    exact (arc n).2 _ _ (sub_nonneg.mpr ha) (by linarith) (by linarith)
  have all (n : ℕ) : Arc (rev J) c 0 n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      refine ⟨(piece 0).1.mono (by simp),?_⟩
      intro s t hs h ht
      exact (piece 0).2 s t (by simpa using hs) h (by simp; linarith)
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.glue (piece n) (by positivity) (by linarith) (fun h k => tr k h)
  refine ⟨c,⟨?_,?_⟩,sample⟩
  · intro s hs
    obtain ⟨n,hn⟩ := exists_nat_gt s
    apply (continuousWithinAt_inter (Iic_mem_nhds hn)).mp
    rw [Ici_inter_Iic]
    exact (all n).1 s ⟨hs,hn.le⟩
  intro s t hs ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact (all n).2 _ _ hs ht hn.le

def Crossing (J : M → M → Prop) (F G : Set M) : Prop :=
  ∀ c, Past J c → c 0 ∈ F → (¬ ∃ p, Tendsto c atTop (𝓝 p)) → ∃ t, 0 ≤ t ∧ c t ∈ F ∩ G

theorem Crossing.ends (h : Crossing J F G) (paths : Paths J)
    (tr : ∀ {x y z}, J x y → J y z → J x z)
    (up : ∀ {x y}, x ∈ F → J x y → y ∈ F)
    (down : ∀ {x y}, y ∈ G → J x y → x ∈ G)
    (acausal : ∀ {x y}, x ∈ F ∩ G → y ∈ F ∩ G → J x y → x = y) : Ends J F := by
  intro x hx hj
  obtain ⟨c,hc,sample⟩ := interpolate paths tr x hj
  suffices ∃ p, Tendsto c atTop (𝓝 p) by
    obtain ⟨p,hp⟩ := this
    exact ⟨p,(hp.comp tendsto_natCast_atTop_atTop).congr (fun n => sample n)⟩
  by_contra no
  have he : c 0 = x 0 := by simpa using sample 0
  obtain ⟨t,ht,hit⟩ := h c hc (by rw [he]; exact hx 0) no
  apply no
  refine ⟨c t,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  obtain ⟨n,hn⟩ := exists_nat_gt s
  have hf : c s ∈ F := up (by rw [sample]; exact hx n : c n ∈ F) (hc.2 s n (ht.trans hs) hn.le)
  have j := hc.2 t s ht hs
  exact (acausal ⟨hf,down hit.2 j⟩ hit j).symm
end
end FromAxioms.CausalPatches
