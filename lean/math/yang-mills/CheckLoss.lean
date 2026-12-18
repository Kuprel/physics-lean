import CheckUnit

/-!
# An obstruction to a gap in terms of the two wall losses

A zero energy decay rate forces an arbitrarily small net loss on the
entire late part of each sufficiently large box. We distinguish the
effect of the far wall by itself from its contribution when the other
wall is also available.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
open Mirror WilsonResampling
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

def near := nearLoss M.data.lattice M.data.periods 1 M.probe

def far (b : ℕ × ℕ) (i : ℕ) : ℝ := by
  let C := M.run.family
  let N := b.2
  let m := M.data.periods b.1
  let l := C.period m * C.denominator N
  let A := front l (half C N m)
  let B := displaced C N m 1
  have := C.probability
  exact wallLoss (productLaw l C.haar) (density (action G.val l (C.beta N m))) (density_pos _)
    B (A ∪ B) (insertionDelta M.data.lattice N m 1 i M.probe)

def remoteSignal := remoteVariance M.data.lattice M.data.periods 1 M.probe

theorem loss_balance (b : ℕ × ℕ) (i : ℕ) :
    M.near b i - M.far b i = M.reading b i - M.reading b (i+1) := by
  let C := M.run.family
  let N := b.2
  let m := M.data.periods b.1
  let l := C.period m * C.denominator N
  let A := front l (half C N m)
  let B := displaced C N m 1
  have := C.probability
  have := C.invariantHaar
  let μ := productLaw l C.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  let D := density (action G.val l (C.beta N m))
  let y := insertionDelta M.data.lattice N m 1 i M.probe
  let V := wallVariance μ D (density_pos _)
  let L := wallLoss μ D (density_pos _)
  rw [reading,measured_add M.data.lattice M.data.periods 1 i 1 M.probe_future b]
  change L A (A ∪ B) y - L B (A ∪ B) y = V A y - V B y
  unfold L V
  rw [wallLoss_eq μ _ _ subset_union_left,wallLoss_eq μ _ _ subset_union_right]
  ring

theorem near_bounds (b : ℕ × ℕ) (i : ℕ) :
    0 ≤ M.near b i ∧ M.near b i ≤ M.reading b i := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let l := M.run.family.period (M.data.periods b.1) * M.run.family.denominator b.2
  let μ := productLaw l M.run.family.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  exact ⟨wallLoss_nonneg μ _ _ _ _ _,wallLoss_le μ _ _ subset_union_left _⟩

theorem far_bounds (b : ℕ × ℕ) (i : ℕ) :
    0 ≤ M.far b i ∧ M.far b i ≤ M.reading b (i+1) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let l := M.run.family.period (M.data.periods b.1) * M.run.family.denominator b.2
  let μ := productLaw l M.run.family.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  exact ⟨wallLoss_nonneg μ _ _ _ _ _,by linarith only [M.loss_balance b i,(M.near_bounds b i).2]⟩

theorem nonnegative (b : ℕ × ℕ) (i : ℕ) : 0 ≤ M.reading b i :=
  (M.near_bounds b i).1.trans (M.near_bounds b i).2

/-- The threshold n is independent of both lattice indices. Every
subsequent admissible unit step has small net loss. -/
def Slow : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ᶠ b in latticeLimit, ∀ i, n ≤ i → i+1 ≤ M.room b →
    M.near b i < M.far b i + ε * M.reading b i

theorem slow_iff : M.Slow ↔ M.energyRate = 0 := by
  constructor
  · intro s
    by_contra a
    have p := M.energyRate_nonneg.lt_of_ne (Ne.symm a)
    have r : 0 < 1 - exp (-2*M.energyRate) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    obtain ⟨n,v⟩ := s _ r
    have t := ((M.probe_iff _).mpr (le_refl M.energyRate)) n
    obtain ⟨b,⟨i,u,w,d⟩,l⟩ := (t.and_eventually v).exists
    linarith only [l i u w,d,M.loss_balance b i]
  intro a ε p
  have r : ¬M.ProbeTest (exp (-2*(ε/2))) := by rw [M.probe_iff,a]; linarith
  unfold ProbeTest LateRatio at r
  push Not at r
  obtain ⟨n,b⟩ := r
  refine ⟨n,?_⟩
  filter_upwards [b] with x h
  intro i u w
  have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-2*(ε/2))) (M.nonnegative x i)
  linarith only [h i u w,t,M.loss_balance x i]

theorem slow_of_no_gap (a : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ)) : M.Slow := by
  apply M.slow_iff.mpr
  apply le_antisymm _ M.energyRate_nonneg
  by_contra! p
  exact a ⟨_,by positivity,M.probe_gap p ((M.probe_iff _).mpr le_rfl)⟩

theorem sampleSignal_limit :
    Tendsto (fun i : ℕ => secondDiff M.samplesAt (2*i)) atTop (𝓝 0) :=
  (second_limit M.samples_limit).comp (tendsto_atTop_mono (f:=id)
    (fun n => show n ≤ 2*n by omega) tendsto_id)

theorem remote_limit (i : ℕ) :
    Tendsto (fun b => M.remoteSignal b i) latticeLimit (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun _ => hx.trans_le (remote_nonneg ..)
  intro x hx
  obtain ⟨n,ni,v⟩ := ((eventually_ge_atTop i).and
    (M.sampleSignal_limit.eventually (gt_mem_nhds hx))).exists
  filter_upwards [M.room_limit.eventually (eventually_gt_atTop n),
    (M.reading_limit n).eventually (gt_mem_nhds v)] with b h t
  have d : 2*(1*(n-i)) < (M.run.family.period (M.data.periods b.1)).val := by
    unfold room horizon at h
    omega
  have a := remote_le M.data.lattice M.data.trajectory M.data.periods 1 M.probe_future b i (n-i) d
  rw [Nat.add_sub_of_le ni] at a
  exact a.trans_lt t

theorem remote_fraction (i : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, M.remoteSignal b i < ε * M.reading b i :=
  (M.remote_limit i).eventually_lt ((M.reading_limit i).const_mul ε) (mul_pos p (M.second_pos _))

theorem loss_limit (i : ℕ) :
    Tendsto (fun b => M.near b i - M.far b i) latticeLimit
      (𝓝 (secondDiff M.samplesAt (2*i) - secondDiff M.samplesAt (2*(i+1)))) := by
  simp only [M.loss_balance]
  exact (M.reading_limit i).sub (M.reading_limit _)

theorem strict_net_loss (i : ℕ) :
    ∀ᶠ b in latticeLimit, (1-exp (-2*M.energyRate)) * M.reading b i <
      M.near b i - M.far b i := by
  have a := M.samples_hankel.strict M.samples_limit (exp_pos _) (M.samples_contract le_rfl)
  apply ((M.reading_limit i).const_mul _).eventually_lt (M.loss_limit i)
  rw [show -2*M.energyRate = -M.energyRate + -M.energyRate by ring,exp_add,Nat.mul_succ]
  linarith only [a (2*i+1),mul_lt_mul_of_pos_left (a (2*i)) (exp_pos (-M.energyRate))]

theorem late_net_loss (a : M.energyRate < α) :
    ∃ n, ∀ᶠ b in latticeLimit, ∀ i, n ≤ i → i+1 ≤ M.room b →
      M.near b i - M.far b i < (1-exp (-2*α)) * M.reading b i := by
  have r := mt (M.probe_iff α).mp a.not_ge
  unfold ProbeTest LateRatio at r
  push Not at r
  obtain ⟨n,h⟩ := r
  refine ⟨n,?_⟩
  filter_upwards [h] with b u
  intro i e d
  linarith only [M.loss_balance b i,u i e d]

/-- Send the cutoff to infinity first, the physical period next, and
the distance of the local probe last. -/
def lateBoxes := (atTop : Filter ℕ).curry latticeLimit

instance : lateBoxes.NeBot := by
  refine ⟨fun h => ?_⟩
  have b : ∀ᶠ _ in lateBoxes, False := by rw [h]; simp
  exact ((eventually_curry_iff.mp b).exists.choose_spec).exists.choose_spec

def signal (x : ℕ × ℕ × ℕ) := M.reading x.2 x.1
def nearPart (x : ℕ × ℕ × ℕ) := M.near x.2 x.1 / M.signal x
def farPart (x : ℕ × ℕ × ℕ) := M.far x.2 x.1 / M.signal x
def remotePart (x : ℕ × ℕ × ℕ) := M.remoteSignal x.2 x.1 / M.signal x

theorem signal_pos : ∀ᶠ x in lateBoxes, 0 < M.signal x :=
  eventually_curry_iff.mpr (Eventually.of_forall fun i =>
    (M.reading_limit i).eventually (lt_mem_nhds (M.second_pos _)))

theorem remote_negligible : Tendsto M.remotePart lateBoxes (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [M.signal_pos] with a e
    exact hx.trans_le (div_nonneg (remote_nonneg ..) e.le)
  intro x hx
  apply eventually_curry_iff.mpr
  exact Eventually.of_forall fun i => by
    filter_upwards [M.remote_fraction i hx,(M.reading_limit i).eventually
      (lt_mem_nhds (M.second_pos _))] with b h e
    exact (div_lt_iff₀ e).mpr h

theorem normalized_loss :
    Tendsto (fun x => M.nearPart x - M.farPart x) lateBoxes (𝓝 (1-exp (-2*M.energyRate))) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    apply eventually_curry_iff.mpr
    exact Eventually.of_forall fun i => by
      filter_upwards [M.strict_net_loss i,
        (M.reading_limit i).eventually (lt_mem_nhds (M.second_pos _))] with b u v
      simp only [nearPart,farPart,← sub_div,signal]
      exact hx.trans ((lt_div_iff₀ v).mpr u)
  intro x hx
  have c : Continuous (fun α : ℝ => 1-exp (-2*α)) := by fun_prop
  have u : ∀ᶠ α in 𝓝[>] M.energyRate, M.energyRate < α := self_mem_nhdsWithin
  obtain ⟨α,a,f⟩ := (u.and
    (c.continuousWithinAt.eventually (gt_mem_nhds hx))).exists
  obtain ⟨n,d⟩ := M.late_net_loss a
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop n] with i hi
  filter_upwards [d,(M.reading_limit i).eventually (lt_mem_nhds (M.second_pos _)),
    M.room_limit.eventually (eventually_ge_atTop (i+1))] with b u v w
  simp only [nearPart,farPart,← sub_div,signal]
  exact ((div_lt_iff₀ v).mpr (u _ hi w)).trans f

/-- When the spectrum accumulates at zero, either both effects
disappear or both keep matching to arbitrary absolute accuracy as
fractions of the signal. The far wall by itself still disappears. -/
theorem balanced_of_no_gap (a : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ)) :
    Tendsto (fun x => M.nearPart x - M.farPart x) lateBoxes (𝓝 0) ∧
      Tendsto M.remotePart lateBoxes (𝓝 0) := by
  have b := M.normalized_loss
  rw [M.slow_iff.mp (M.slow_of_no_gap a),mul_zero,exp_zero,sub_self] at b
  exact ⟨b,M.remote_negligible⟩

/-- A sufficient estimate only on a cofinal family. The constant C
multiplying the signal seen by the far wall alone may be large. -/
def Dominance : Prop :=
  ∃ a r C : ℝ, 0 < a ∧ r < 1 ∧ ∃ᶠ x in lateBoxes,
    a ≤ M.nearPart x ∧ M.farPart x ≤ r * M.nearPart x + C * M.remotePart x

theorem gap_of_dominance (h : M.Dominance) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  by_contra e
  obtain ⟨a,r,C,p,q,f⟩ := h
  obtain ⟨u,v⟩ := M.balanced_of_no_gap e
  have b : 0 + C * 0 < (1-r)*a := by
    rw [mul_zero,zero_add]
    exact mul_pos (sub_pos.mpr q) p
  obtain ⟨x,⟨w,t⟩,j⟩ := (f.and_eventually
    ((u.add (v.const_mul C)).eventually (gt_mem_nhds b))).exists
  linarith only [j,t,mul_le_mul_of_nonneg_left w (sub_pos.mpr q).le]

end MatchedModel

theorem matched_of_dominance
    (h : ∀ G, ∃ M : MatchedModel G, M.Dominance) : MatchedGap :=
  matched_gap_iff.mpr fun G => by
    obtain ⟨M,e⟩ := h G
    exact ⟨M,M.gap_of_dominance e⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.loss_balance
#print axioms WilsonPublicCheck.MatchedModel.slow_iff
#print axioms WilsonPublicCheck.MatchedModel.normalized_loss
#print axioms WilsonPublicCheck.MatchedModel.balanced_of_no_gap
#print axioms WilsonPublicCheck.matched_of_dominance
