import math.SchwingerSeparation

/-!
# Four individual probes with disjoint time supports

The negative connected distribution can be detected on a single product
of nonnegative compact smooth functions. Cover the compact witness by
products of bumps. Positivity of the lattice deficit lets a finite cover
detect the signal without a tensor density theorem on the open chamber.
-/
namespace Theory.SchwingerBoxes
open Filter Topology Finset
open BulkDistribution (Plane Test)

open SchwingerGrowth (Points Joint tensor)
open SchwingerDefect (deficit cycle)
open scoped ContDiff
noncomputable section

structure Box where
  f : Fin 4 → Test
  center : Fin 4 → ℝ
  rad : ℝ
  pos : 0 < rad
  distinct : Function.Injective center
  gap : ∀ i j, center i < center j → center i + rad < center j - rad
  compact : ∀ i, HasCompactSupport ⇑(f i)
  nonneg : ∀ i z, 0 ≤ f i z
  near : ∀ i z, f i z ≠ 0 → |z.1 - center i| ≤ rad

def Box.eval (b : Box) := tensor (fun i => ⇑(b.f i))

theorem Box.positive (b : Box) (x : Points 4) : 0 ≤ b.eval x := by
  unfold Box.eval tensor
  exact prod_nonneg fun i _ => b.nonneg i (x i)

theorem Box.continuous (b : Box) : Continuous b.eval := by
  unfold Box.eval tensor
  exact continuous_finsetProd _ fun i _ => (b.f i).continuous.comp (continuous_apply i)

theorem bump (x : Plane) {r : ℝ} (h : 0 < r) :
    ∃ f : Test, HasCompactSupport ⇑f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z, f z ≠ 0 → |z.1-x.1| ≤ r) ∧ f x = 1 := by
  let a : ContDiffBump x.1 := ⟨r/2,r,half_pos h,half_lt_self h⟩
  let b : ContDiffBump x.2 := ⟨r/2,r,half_pos h,half_lt_self h⟩
  let f (z : Plane) := a z.1 * b z.2
  have c : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall x r)
    intro z u
    rw [Metric.mem_closedBall,Prod.dist_eq,not_le,lt_max_iff] at u
    rcases u with q | q
    · exact mul_eq_zero_of_left (a.zero_of_le_dist q.le) _
    exact mul_eq_zero_of_right _ (b.zero_of_le_dist q.le)
  have d : ContDiff ℝ ∞ f := (a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  refine ⟨c.toSchwartzMap d,c,fun _ => mul_nonneg a.nonneg b.nonneg,fun z u => ?_,?_⟩
  · rw [← Real.dist_eq]
    exact le_of_not_gt fun p => u (mul_eq_zero_of_left (a.zero_of_le_dist p.le) _)
  change a x.1 * b x.2 = 1
  rw [a.one_of_mem_closedBall (Metric.mem_closedBall_self a.rIn_pos.le),
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),one_mul]

theorem cover (x : Points 4) (hx : Function.Injective (fun i => (x i).1)) :
    ∃ b : Box, b.eval x = 1 := by
  let c : Fin 4 → ℝ := fun i => (x i).1
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, c i < c j → c i + r < c j - r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases p : c i < c j
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (half_pos (sub_pos.mpr p)))] with r hr _
      linarith only [hr]
    exact Eventually.of_forall fun _ q => False.elim (p q)
  have q : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,h,g⟩ := (q.and sep).exists
  choose f k u v w using fun i => bump (x i) (show 0 < r from h)
  refine ⟨⟨f,c,r,h,hx,g,k,u,v⟩,?_⟩
  change (∏ i, f i (x i)) = 1
  exact prod_eq_one fun i _ => w i

theorem dominate (F : Joint 4) (c : HasCompactSupport ⇑F)
    (h : ∀ x ∈ tsupport F, Function.Injective (fun i => (x i).1)) :
    ∃ s : Finset Box, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, F x ≤ C * ∑ b ∈ s, b.eval x := by
  let U (b : Box) := {x | 1/2 < b.eval x}
  have a : tsupport F ⊆ ⋃ b, U b := by
    intro x p
    obtain ⟨b,q⟩ := cover x (h x p)
    exact Set.mem_iUnion.mpr ⟨b,show 1/2 < b.eval x by rw [q]; norm_num⟩
  obtain ⟨s,u⟩ := IsCompact.elim_finite_subcover c U
    (fun b => isOpen_lt continuous_const b.continuous) a
  obtain ⟨C,l⟩ := c.exists_bound_of_continuous F.continuous
  have p : 0 ≤ C := (norm_nonneg _).trans (l 0)
  refine ⟨s,2*C,by positivity,fun x => ?_⟩
  by_cases e : F x = 0
  · rw [e]
    exact mul_nonneg (by positivity) (sum_nonneg fun b _ => b.positive _)
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (u (subset_tsupport F e))
  obtain ⟨v,q⟩ := Set.mem_iUnion.mp hb
  have y := (show 1/2 < b.eval x from q).le.trans
    (single_le_sum (f := fun b : Box => b.eval x) (fun b _ => b.positive x) v)
  have m := l x
  rw [Real.norm_eq_abs] at m
  exact ((le_abs_self _).trans m).trans (by nlinarith only [mul_le_mul_of_nonneg_left y p])

def sumPairs (p : Test → Test → ℝ) (f : Fin 4 → Test) :=
  p (f 0) (f 1) * p (f 2) (f 3) + p (f 0) (f 2) * p (f 3) (f 1) +
    p (f 0) (f 3) * p (f 1) (f 2)
set_option maxHeartbeats 600000 in
theorem swap_pairs (p : Test → Test → ℝ) (s : ∀ a b, p a b = p b a)
    (f : Fin 4 → Test) (i j : Fin 4) :
    sumPairs p (f ∘ Equiv.swap i j) = sumPairs p f := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [sumPairs,Equiv.swap_apply_def,s (f 1) (f 0),s (f 2) (f 0),s (f 3) (f 0),
      s (f 2) (f 1),s (f 3) (f 1),s (f 3) (f 2)] <;> ring

open BulkTransport (translate)

structure Split where
  f : Fin 4 → Test
  compact : ∀ i, HasCompactSupport ⇑(f i)
  nonneg : ∀ i z, 0 ≤ f i z
  before : ∀ x ∈ tsupport ⇑(f 0), x.1 < 0
  after : ∀ i : Fin 3, ∀ x ∈ tsupport ⇑(f i.succ), 0 < x.1
  ordered : ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), x.1 < y.1

end
end Theory.SchwingerBoxes
