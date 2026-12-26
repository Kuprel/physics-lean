import math.OperationalEntropy

/-!
# Best possible decoding in a finite memory

A readout may have arbitrarily many outcomes and an arbitrary decoder.
The sum over messages of their conditional probabilities of correct
decoding is at most the dimension. Therefore the best success probability
for any prior is the total probability of the most likely N messages.
A basis code attains the optimum without needing entangled states.
-/
namespace Theory.MessagePacking
noncomputable section
open Matrix Finset ModelOperations StateAutomorphisms OperationalEntropy
open scoped ComplexOrder
variable {I Y V : Type*} [Fintype I] [DecidableEq I] [Fintype Y] {N : ℕ}

/-- Select a set of the requested size with all ties allowed. -/
theorem largest (p : I → ℝ) (h : N ≤ Fintype.card I) :
    ∃ t : Finset I, t.card = N ∧ ∀ i ∈ t, ∀ j ∉ t, p j ≤ p i := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show N ≤ (univ : Finset I).card by simpa using h)
  let family := (univ : Finset I).powersetCard N
  have mem (u : Finset I) : u ∈ family ↔ u.card = N := by simp [family]
  obtain ⟨t,ht,best⟩ := family.exists_max_image (fun u => ∑ i ∈ u, p i) ⟨s,(mem s).mpr hs⟩
  have size := (mem t).mp ht
  refine ⟨t,size,?_⟩
  intro i hi j hj
  have miss : j ∉ t.erase i := fun h => hj (mem_of_mem_erase h)
  have sz : (insert j (t.erase i)).card = N := by
    rw [card_insert_of_notMem miss,card_erase_add_one hi,size]
  have cmp := best _ ((mem _).mpr sz)
  rw [sum_insert miss,← sum_erase_add _ _ hi] at cmp
  linarith only [cmp]

/-- A fractional allocation never beats a set of the largest weights. -/
theorem fractional {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) {t : Finset I}
    (best : ∀ i ∈ t, ∀ j ∉ t, p j ≤ p i)
    (s : I → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (mass : ∑ i, s i ≤ t.card) :
    ∑ i, p i * s i ≤ ∑ i ∈ t, p i := by
  by_cases h : tᶜ.Nonempty
  · obtain ⟨j,hj,hi⟩ := exists_max_image _ p h
    have inside : ∑ i ∈ t, (p i - p j) * s i ≤ ∑ i ∈ t, (p i - p j) :=
      sum_le_sum fun i hmem => mul_le_of_le_one_right
        (sub_nonneg.mpr (best i hmem _ (mem_compl.mp hj))) (hs i).2
    have outside : ∑ i ∈ tᶜ, (p i - p j) * s i ≤ 0 := sum_nonpos fun i him =>
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hi _ him)) (hs i).1
    have gap := add_le_add inside outside
    rw [sum_add_sum_compl,add_zero,sum_sub_distrib,sum_const,nsmul_eq_mul] at gap
    simp_rw [sub_mul] at gap
    rw [sum_sub_distrib,← mul_sum] at gap
    linarith only [gap,mul_le_mul_of_nonneg_left mass (hp j)]
  · have eq : t = univ := by simpa using not_nonempty_iff_eq_empty.mp h
    rw [eq]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hs i).2

variable [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {L : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ}

/-- The preparations can be mixed, the detector can have more outputs
than states, and the decoder need not be one-to-one. -/
structure Reader (O : Operations V) (I Y : Type*) [Fintype Y] where
  prepare : I → V
  legal : ∀ i, prepare i ∈ O.states
  read : Y → Module.Dual ℝ V
  allowed : ∀ y, read y ∈ O.effects
  one : ∀ x ∈ O.states, ∑ y, read y x = 1
  guess : Y → I

namespace Reader
variable (r : Reader O I Y)

def correct (i : I) : ℝ := ∑ y with r.guess y = i, r.read y (r.prepare i)
def success (p : I → ℝ) : ℝ := ∑ i, p i * r.correct i

omit [Fintype I] in
theorem interval (i : I) : r.correct i ∈ Set.Icc (0:ℝ) 1 := by
  have pos (y : Y) := (O.valid _ (r.allowed y) (r.legal i)).1
  exact ⟨sum_nonneg fun y _ => pos y,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => pos y).trans_eq
      (r.one _ (r.legal i))⟩

theorem success_eq (p : I → ℝ) :
    r.success p = ∑ y, p (r.guess y) * r.read y (r.prepare (r.guess y)) := by
  rw [← sum_fiberwise univ r.guess (fun y => p (r.guess y) * r.read y (r.prepare (r.guess y)))]
  refine sum_congr rfl fun i _ => ?_
  rw [correct,mul_sum]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

theorem error_eq (p : I → ℝ) (hp : ∑ i, p i = 1) :
    1 - Fano.error p (fun i y => r.read y (r.prepare i)) r.guess = r.success p := by
  rw [r.success_eq]
  symm
  apply eq_sub_of_add_eq
  rw [Fano.error,← sum_add_distrib,← Fano.output_sum (P := fun i y => r.read y (r.prepare i))
    hp (fun i => r.one _ (r.legal i))]
  exact sum_congr rfl fun y _ =>
    add_sum_erase _ (fun i => p i * r.read y (r.prepare i)) (mem_univ (r.guess y))

/-- The dimension bound on conditional successes uses positivity and the
trace of the identity. No probability distribution on messages is needed. -/
theorem packing (h : Identifies O L) : ∑ i, r.correct i ≤ (N:ℝ) := by
  obtain ⟨P,hp,tot,read⟩ := measured h r.read r.allowed r.one
  have bound (y : Y) : r.read y (r.prepare (r.guess y)) ≤ (P y).trace.re := by
    have st := r.legal (r.guess y)
    rw [read y _ st]
    have z := (Capacity.trace_mul_posSemidef_nonneg _ _
      (complement_density (h.states.mapsTo st)) (hp y).1).1
    rwa [Matrix.sub_mul,one_mul,trace_sub,Complex.sub_re,sub_nonneg] at z
  calc
    _ = r.success (fun _ => 1) := by simp [success]
    _ ≤ ∑ y, (P y).trace.re := by simpa [success_eq] using sum_le_sum (s := univ) (fun y _ => bound y)
    _ = N := by rw [← Complex.re_sum,← trace_sum,tot]; simp

theorem mass (h : Identifies O L) :
    ∑ i, r.correct i ≤ (min N (Fintype.card I) : ℕ) := by
  rw [Nat.cast_min]
  exact le_min (r.packing h) ((sum_le_sum (s := univ) (fun i _ => (r.interval i).2)).trans_eq
    (by simp))

end Reader

omit [Fintype I] in
/-- A perfectly readable list can be chosen inside a larger alphabet. -/
theorem realize (h : Identifies O L) (hn : 0 < N) (t : Finset I) (ht : t.Nonempty)
    (size : t.card ≤ N) :
    ∃ r : Reader O I (Fin N), ∀ i ∈ t, r.correct i = 1 := by
  obtain ⟨c⟩ := RegisterRegion.full h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥t ≤ Fintype.card (Fin N) by simpa using size)
  obtain ⟨a,_⟩ := ht
  let enc (i : I) : Fin N := if hi : i ∈ t then e ⟨i,hi⟩ else ⟨0,hn⟩
  let dec := Function.extend e (fun i : ↥t => i.val) (fun _ => a)
  let r : Reader O I (Fin N) := ⟨c.x ∘ enc,fun i => c.prep _,c.e,c.test,c.normalized,dec⟩
  refine ⟨r,fun i hi => ?_⟩
  have eq : dec (enc i) = i := by
    unfold dec enc
    rw [dite_eq_left hi,e.injective.extend_apply]
  unfold Reader.correct
  change ∑ y with dec y = i, c.e y (c.x (enc i)) = 1
  simp only [c.decodes]
  rw [sum_ite_eq]
  simp [eq]

theorem upper (h : Identifies O L) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {t : Finset I} (sz : t.card = min N (Fintype.card I))
    (ht : ∀ i ∈ t, ∀ j ∉ t, p j ≤ p i) (r : Reader O I Y) :
    r.success p ≤ ∑ i ∈ t, p i :=
  fractional hp ht r.correct r.interval (by rw [sz]; exact r.mass h)

/-- Arbitrary priors. One N-outcome basis readout beats or ties every
finite decoder, including those with many more than N outcomes. -/
theorem optimal [Nonempty I] (h : Identifies O L) (hn : 0 < N) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∃ t : Finset I, t.card = min N (Fintype.card I) ∧ (∀ i ∈ t, ∀ j ∉ t, p j ≤ p i) ∧
      (∃ r : Reader O I (Fin N), r.success p = ∑ i ∈ t, p i) ∧
      ∀ {Y : Type*} [Fintype Y], ∀ r : Reader O I Y, r.success p ≤ ∑ i ∈ t, p i := by
  obtain ⟨t,sz,ht⟩ := largest p (min_le_right N (Fintype.card I))
  obtain ⟨r,ok⟩ := realize h hn t (card_pos.mp (sz.symm ▸ (lt_min hn Fintype.card_pos)))
    (sz.le.trans (min_le_left _ _))
  refine ⟨t,sz,ht,⟨r,le_antisymm (upper h hp sz ht r) ?_⟩,fun r => upper h hp sz ht r⟩
  calc
    _ = ∑ i ∈ t, p i * r.correct i :=
      sum_congr rfl fun i hi => by rw [ok i hi,mul_one]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hp i) (r.interval i).1

/-- For W equiprobable messages, the optimal correct fraction is exactly
min(N,W) / W. The same bound applies to all finite output alphabets. -/
theorem uniform (h : Identifies O L) (hn : 0 < N) {W : ℕ} (hw : 0 < W) :
    let p := Fano.uniform (Fin W)
    let best : ℝ := (min N W : ℕ) / (W : ℝ)
    (∃ r : Reader O (Fin W) (Fin N), r.success p = best) ∧
      ∀ {Y : Type*} [Fintype Y], ∀ r : Reader O (Fin W) Y, r.success p ≤ best := by
  intro p best
  let _ : Nonempty (Fin W) := ⟨⟨0,hw⟩⟩
  obtain ⟨t,sz,_,attained,ub⟩ := optimal h hn (p := p) Fano.uniform_nonneg
  have eq : ∑ i ∈ t, p i = best := by
    simp [p,Fano.uniform,best,sz,div_eq_mul_inv]
  rw [← eq]
  exact ⟨attained,fun r => ub r⟩

/-- The exact dimension budget and the entropy budget must both hold
for the same decoder and its observed probability of error. -/
theorem budgets (h : Identifies O L) (hn : 0 < N) {W : ℕ} (hw : 0 < W)
    (r : Reader O (Fin W) Y) :
    let p := Fano.uniform (Fin W)
    let P := fun i y => r.read y (r.prepare i)
    let ε := Fano.error p P r.guess
    (1 - ε) * W ≤ N ∧ Real.log W - Real.qaryEntropy W ε ≤
      min (Real.log N) (Shannon.shannon 1 (Fano.output p P)) := by
  intro p P ε
  have one : ∑ i, p i = 1 := Fano.uniform_sum (by simpa using hw)
  refine ⟨?_,noisy_count h hw r.prepare r.legal r.read r.allowed r.one r.guess⟩
  have e : 1 - ε = r.success p := r.error_eq p one
  rw [e]
  refine ((le_div_iff₀ (show (0:ℝ) < W by exact_mod_cast hw)).mp
    ((uniform h hn hw).2 r)).trans ?_
  exact_mod_cast min_le_left N W

end
end Theory.MessagePacking
