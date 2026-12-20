import math.EventLaunchBranch

/-!
# Countable forward measurements at prescribed internal displacements

The prescription is a sequence of target values of the signed dial.
Every sufficiently small positive prescription can be realized on
a forward branch of any continuous symmetric tidal history.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open JacobiEvolution Coupled

variable {m : ℕ} [NeZero m] {F : Tidal m} {i : Fin m}

structure Forward (p : Stream) (F : Tidal m) (i : Fin m) : Prop where
  runs : Records (range p) F i
  positive : ∀ n, 0 < dial (p n)
  small : Tendsto (fun n => dial (p n)) atTop (𝓝 0)
  future : ∀ n, ∃ t > 0, p n = measure F i t

theorem follows {p : Stream} {d : ℕ → ℝ}
    (e : ∀ n, dial (p n) = d n) (g : ∀ n, 0 < d n)
    (s : Tendsto d atTop (𝓝 0)) : Tendsto p atTop (near (range p)) := by
  apply tendsto_inf.mpr
  constructor
  · rw [tendsto_comap_iff,show dial ∘ p = d from funext e]
    exact tendsto_nhdsWithin_iff.mpr ⟨s,Eventually.of_forall fun n => (g n).ne'⟩
  exact tendsto_principal.mpr (Eventually.of_forall (fun n => mem_range_self n))

theorem Forward.limit {p : Stream} (h : Forward p F i) :
    Tendsto (fun n => estimate (p n)) atTop (𝓝 (F.K 0 i i)) :=
  h.runs.limit.comp (follows (fun _ => rfl) h.positive h.small)

theorem schedule (F : Tidal m) (i : Fin m) :
    ∃ δ > 0, ∀ d : ℕ → ℝ, (∀ n, d n ∈ Ioo 0 δ) → Tendsto d atTop (𝓝 0) →
      ∃ p : Stream, Forward p F i ∧ ∀ n, dial (p n) = d n := by
  obtain ⟨I,h⟩ := some_branch i F
  have je : range (fun e : I => e.val) = I := by ext; simp
  have z := h.image_open.mem_nhds ⟨0,h.launch,(start i F).1⟩
  obtain ⟨δ,a,c⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds z)
  refine ⟨δ,a,fun d g s => ?_⟩
  choose τ mτ k using fun n => c (g n)
  let p : Stream := fun n => measure F i (τ n)
  have e (n) : dial (p n) = d n := (reads F i (τ n)).1.trans (k n)
  have f := follows e (fun n => (g n).1) s
  refine ⟨p,⟨⟨f.neBot,I,h,?_⟩,fun n => (g n).1.trans_eq (e n).symm,
    s.congr (fun n => (e n).symm),?_⟩,e⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨τ n,je ▸ mτ n,rfl⟩
  intro n
  refine ⟨τ n,(h.ordered.lt_iff_lt h.launch (mτ n)).mp ?_,rfl⟩
  rw [(start i F).1,k]
  exact (g n).1

theorem aligned (F G : Tidal m) (i j : Fin m) :
    ∃ p q : Stream, Forward p F i ∧ Forward q G j ∧ (∀ n, dial (p n) = dial (q n)) := by
  obtain ⟨a,ha,b⟩ := schedule F i
  obtain ⟨c,hc,e⟩ := schedule G j
  let t := min a c / 2
  have tp : 0 < t := by unfold t; positivity
  let d (n : ℕ) := t*(1/((n:ℝ)+1))
  have u (n) : 0 < d n ∧ d n ≤ t := by
    have v : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact ⟨by unfold d; positivity,mul_le_of_le_one_right tp.le v⟩
  have l : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
  obtain ⟨p,hp,pd⟩ := b d (fun n => ⟨(u n).1,(u n).2.trans_lt
    (by unfold t; linarith [min_le_left a c])⟩) l
  obtain ⟨q,hq,qd⟩ := e d (fun n => ⟨(u n).1,(u n).2.trans_lt
    (by unfold t; linarith [min_le_right a c])⟩) l
  exact ⟨p,q,hp,hq,fun n => (pd n).trans (qd n).symm⟩

end
end Theory.EventGeometry.Crossing
