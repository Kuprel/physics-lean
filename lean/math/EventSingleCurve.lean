import math.EventLaunchSequences

/-!
# Untimed traces of one probability

A probability that starts with the same value and locally decreases
strictly in two descriptions gives indistinguishable ordered traces
if the durations can be chosen separately. This holds for whole
nondegenerate intervals, however short one requires them to be.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

def Coincide (f g : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ a ∈ Ioc 0 ε, ∃ b ∈ Ioc 0 ε,
    StrictAntiOn f (Icc 0 a) ∧ StrictAntiOn g (Icc 0 b) ∧
    f '' Icc 0 a = g '' Icc 0 b

def Rises (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ᶠ t in 𝓝[>] 0, 0 < deriv f t

def probability (f : ℝ → ℝ) (t : ℝ) := exp (-π*f t)

theorem Rises.interval {f : ℝ → ℝ} (h : Rises f) {ε : ℝ} (e : 0 < ε) :
    ∃ a ∈ Ioc 0 ε, StrictMonoOn f (Icc 0 a) := by
  obtain ⟨δ,d,r⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.2
  refine ⟨min δ ε,⟨lt_min d e,min_le_right _ _⟩,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) h.1.continuousOn ?_⟩
  rw [interior_Icc]
  exact fun _ ht => r ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩

theorem decline {f : ℝ → ℝ} {s : Set ℝ} (v : StrictMonoOn f s) :
    StrictAntiOn (probability f) s := by
  intro a ha b hb h
  exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left (v ha hb h) (neg_neg_of_pos pi_pos))

theorem Rises.stop {f : ℝ → ℝ} (h : Rises f) {a ε r : ℝ} (u : a ∈ Ioc 0 ε)
    (m : StrictMonoOn f (Icc 0 a)) (k : r ∈ Ioc (f 0) (f a)) :
    ∃ t ∈ Ioc 0 ε, StrictAntiOn (probability f) (Icc 0 t) ∧
      probability f '' Icc 0 t = (fun z => exp (-π*z)) '' Icc (f 0) r := by
  obtain ⟨t,v,g⟩ := intermediate_value_Icc u.1.le h.1.continuousOn (Ioc_subset_Icc_self k)
  have p : 0 < t := lt_of_le_of_ne v.1 (by
    rintro rfl
    exact k.1.ne g)
  have s := m.mono (Icc_subset_Icc_right v.2)
  refine ⟨t,⟨p,v.2.trans u.2⟩,decline s,?_⟩
  have w := h.1.continuousOn.image_Icc_of_monotoneOn p.le s.monotoneOn
  rw [g] at w
  rw [← w,image_image]
  rfl

theorem coincide {f g : ℝ → ℝ} (h : Rises f) (v : Rises g) (e : f 0 = g 0) :
    Coincide (probability f) (probability g) := by
  intro ε c
  obtain ⟨s,p,m⟩ := h.interval c
  obtain ⟨t,q,l⟩ := v.interval c
  have a := m (left_mem_Icc.mpr p.1.le) (right_mem_Icc.mpr p.1.le) p.1
  have b := l (left_mem_Icc.mpr q.1.le) (right_mem_Icc.mpr q.1.le) q.1
  have k := lt_min a (e.trans_lt b)
  obtain ⟨x,j,d,i⟩ := h.stop p m ⟨k,min_le_left _ _⟩
  obtain ⟨y,o,z,w⟩ := v.stop q l ⟨e.symm.trans_lt k,min_le_right _ _⟩
  exact ⟨x,j,y,o,d,z,by rw [i,w,e]⟩

end
end Theory.EventGeometry.Crossing
