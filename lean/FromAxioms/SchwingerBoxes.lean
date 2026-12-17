import FromAxioms.SchwingerSeparation

/-!
# Four individual probes with disjoint time supports

The negative connected distribution can be detected on a single product
of nonnegative compact smooth functions. Cover the compact witness by
products of bumps. Positivity of the lattice deficit lets a finite cover
detect the signal without a tensor density theorem on the open chamber.
-/
namespace FromAxioms.SchwingerBoxes
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerDefect (deficit connected two pairing cycle)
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

variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

include ht in
theorem majorize (n : ℕ) (F : Points 4 → ℝ) (s : Finset Box) (C : ℝ)
    (h : ∀ x, F x ≤ C * ∑ b ∈ s, b.eval x) :
    deficit t n F ≤ C * ∑ b ∈ s, deficit t n b.eval := by
  unfold deficit
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h _) (by positivity)) (SchwingerDefect.bound ht _ _ _ _).1)
  simp only [mul_sum,sum_mul]
  exact le_of_eq (sum_congr rfl fun b _ => by ring)

include ht hs in
theorem detect : ∃ b : Box, connected ht b.f < 0 := by
  obtain ⟨F,c,h,p⟩ := SchwingerSeparation.noncontact ht hs
  obtain ⟨s,C,u,e⟩ := dominate F c h
  have g := tendsto_finsetSum s fun b _ => SchwingerDefect.on_tensor ht hs b.f
  have a := le_of_tendsto_of_tendsto (SchwingerDefect.converges ht hs F)
    (g.const_mul C) (Eventually.of_forall fun n => majorize ht n F s C e)
  by_contra! bad
  exact (p.trans_le a).not_ge
    (mul_nonpos_of_nonneg_of_nonpos u (sum_nonpos fun b _ => neg_nonpos.mpr (bad b)))

theorem two_comm (a b : Test) : two ht a b = two ht b a :=
  congrArg (state ht) (mul_comm _ _)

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

theorem permute (f : Fin 4 → Test) (σ : Equiv.Perm (Fin 4)) :
    connected ht (f ∘ σ) = connected ht f := by
  have e (g : Fin 4 → Test) :
      connected ht g = state ht (∏ i, Φ ht (g i)) - sumPairs (two ht) g := rfl
  have a (g : Fin 4 → Test) : sumPairs (two ht) (g ∘ σ) = sumPairs (two ht) g := by
    induction σ using Equiv.Perm.swap_induction_on generalizing g with
    | one => rfl
    | swap_mul τ i j _ h => exact (h (g ∘ Equiv.swap i j)).trans (swap_pairs _ (two_comm ht) g i j)
  rw [e,e,a]
  exact congrArg (fun u => state ht u - sumPairs (two ht) f)
    (Equiv.prod_comp σ (fun i => Φ ht (f i)))

open BulkTransport (translate)

theorem translated (f : Fin 4 → Test) (z : Plane) :
    connected ht (fun i => translate z (f i)) = connected ht f := by
  have h (a b : Test) : two ht (translate z a) (translate z b) = two ht a b := by
    have e := BulkTransport.invariant ht univ ![a,b] z
    simpa only [two,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using e
  simp only [connected,pairing,h,BulkTransport.invariant]

structure Split where
  f : Fin 4 → Test
  compact : ∀ i, HasCompactSupport ⇑(f i)
  nonneg : ∀ i z, 0 ≤ f i z
  before : ∀ x ∈ tsupport ⇑(f 0), x.1 < 0
  after : ∀ i : Fin 3, ∀ x ∈ tsupport ⇑(f i.succ), 0 < x.1
  ordered : ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), x.1 < y.1


include hs in
theorem separated : ∃ b : Split, connected ht b.f < 0 := by
  obtain ⟨a,p⟩ := detect ht hs
  let σ := Tuple.sort a.center
  have m : StrictMono (a.center ∘ σ) :=
    (Tuple.monotone_sort a.center).strictMono_of_injective (a.distinct.comp σ.injective)
  obtain ⟨d,left,right⟩ := exists_between (a.gap (σ 0) (σ 1) (m (by decide : (0:Fin 4) < 1)))
  let z : Plane := (-d,0)
  let f := fun i => BulkTransport.translate z (a.f (σ i))
  have q (i) : tsupport ⇑(f i) ⊆ {x : Plane | |x.1 + d - a.center (σ i)| ≤ a.rad} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const)
    intro x u
    have v := a.near (σ i) (x-z) u
    change |x.1 - -d - a.center (σ i)| ≤ _ at v
    rw [sub_neg_eq_add] at v
    exact v
  have v (i) {x : Plane} (h : x ∈ tsupport ⇑(f i)) : |x.1 + d - a.center (σ i)| ≤ a.rad :=
    q i h
  have c (i) : HasCompactSupport ⇑(f i) :=
    (a.compact (σ i)).comp_homeomorph (Homeomorph.subRight z)
  have b : ∀ x ∈ tsupport ⇑(f 0), x.1 < 0 := by
    intro x hx
    linarith only [left,(abs_le.mp (v 0 hx)).2]
  have e : ∀ i : Fin 3, ∀ x ∈ tsupport ⇑(f i.succ), 0 < x.1 := by
    intro i x hx
    have w : a.center (σ 1) ≤ a.center (σ i.succ) := m.monotone (by fin_cases i <;> decide)
    linarith only [right,w,(abs_le.mp (v _ hx)).1]
  have g : ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), x.1 < y.1 := by
    intro i j u x hx y hy
    linarith only [a.gap (σ i) (σ j) (m u),(abs_le.mp (v i hx)).2,(abs_le.mp (v j hy)).1]
  refine ⟨⟨f,c,fun i x => a.nonneg (σ i) (x-z),b,e,g⟩,?_⟩
  exact ((translated ht (a.f ∘ σ) z).trans (permute ht a.f σ)).trans_lt p

end
end FromAxioms.SchwingerBoxes
