import FromAxioms.OrderSeparated

/-!
# Reversing the time order of separated probes

Any two spacelike points admit frames with either strict time order.
A finite-cover argument gives a single localization radius for a
compact pair of supports. The boosts may depend on the pair of pieces.
-/
namespace FromAxioms.PlaneSeparation
open Filter Topology Metric Set Real
open PlaneAction (boost)
open BulkDistribution (Plane Test)
open OrderCut (Earlier)
noncomputable section

def spacelike (x y : Plane) := |x.1-y.1| < |x.2-y.2|
def Separated (f g : Test) :=
  ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑g, spacelike x y

theorem null_bound (t x : ℝ) (h : ∀ a, 0 ≤ cosh a*t + sinh a*x) : 0 ≤ t+x := by
  have l : Tendsto (fun a => t+x + exp (-a)^2 * (t-x)) atTop (𝓝 (t+x)) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul_const (t-x)).const_add (t+x)
  refine ge_of_tendsto' l fun a => ?_
  have e : Real.exp (-a) * Real.exp a = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  have b := mul_nonneg (exp_pos (-a)).le (h a)
  rw [cosh_eq,sinh_eq] at b
  linear_combination 2*b + (t+x)*e

theorem orient (x y : Plane) (p : spacelike x y) :
    ∃ a : ℝ, (boost.L a x).1 < (boost.L a y).1 := by
  by_contra! h
  let t := x.1-y.1
  let s := x.2-y.2
  have a (b : ℝ) : 0 ≤ cosh b*t + sinh b*s := by
    have e := h b
    rw [PlaneAction.boost_coordinates,PlaneAction.boost_coordinates] at e
    dsimp only at e
    unfold t s
    linarith only [e]
  have b (u : ℝ) : 0 ≤ cosh u*t + sinh u*(-s) := by
    simpa only [cosh_neg,sinh_neg,neg_mul,mul_neg] using a (-u)
  have d : |s| ≤ t := abs_le.mpr (by constructor <;> linarith only [null_bound t s a,null_bound t (-s) b])
  exact (not_lt_of_ge (d.trans (le_abs_self _))) p

def patch (a : ℝ × ℝ) := {z : Plane × Plane |
  (boost.L a.1 z.1).1 < (boost.L a.1 z.2).1 ∧
  (boost.L a.2 z.2).1 < (boost.L a.2 z.1).1}

theorem opened (a : ℝ × ℝ) : IsOpen (patch a) := by
  have l (s : ℝ) : Continuous (fun z : Plane × Plane => (boost.L s z.1).1) :=
    ((boost.L s).continuous.comp continuous_fst).fst
  have r (s : ℝ) : Continuous (fun z : Plane × Plane => (boost.L s z.2).1) :=
    ((boost.L s).continuous.comp continuous_snd).fst
  exact (isOpen_lt (l a.1) (r a.1)).inter (isOpen_lt (r a.2) (l a.2))

theorem cover {x y : Plane} (p : spacelike x y) : (x,y) ∈ ⋃ a, patch a := by
  obtain ⟨a,h⟩ := orient x y p
  have e : spacelike y x := by simpa only [spacelike,abs_sub_comm y.1,abs_sub_comm y.2] using p
  obtain ⟨b,k⟩ := orient y x e
  exact mem_iUnion.mpr ⟨(a,b),h,k⟩

theorem transport (a : ℝ) (f g : Test)
    (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → (boost.L a x).1 < (boost.L a y).1) :
    Earlier (boost.pull (-a) f) (boost.pull (-a) g) := by
  intro x y p q
  rw [PlaneAction.Flow.read] at p q
  have e := h _ _ p q
  rwa [← boost.add,← boost.add,add_neg_cancel,boost.zero,boost.zero] at e

def Narrow (r : ℝ) (f : Test) := ∃ x : Plane, ∀ y, f y ≠ 0 → dist y x < r

theorem diameter {r : ℝ} {f : Test} (p : Narrow (r/2) f) {x y : Plane}
    (hx : f x ≠ 0) (hy : f y ≠ 0) : dist y x < r := by
  obtain ⟨z,h⟩ := p
  refine (dist_triangle _ z _).trans_lt ?_
  rw [dist_comm z x]
  exact (add_lt_add (h y hy) (h x hx)).trans_eq (add_halves _)

theorem small {f g : Test} (p : Separated f g) (v : HasCompactSupport ⇑f) (w : HasCompactSupport ⇑g) :
    ∃ r > 0, ∀ u l : Test, Narrow r u → Narrow r l →
      (∀ x, u x ≠ 0 → f x ≠ 0) → (∀ x, l x ≠ 0 → g x ≠ 0) →
      ∃ a b : ℝ, Earlier (boost.pull a u) (boost.pull a l) ∧
        Earlier (boost.pull b l) (boost.pull b u) := by
  have h : tsupport ⇑f ×ˢ tsupport ⇑g ⊆ ⋃ a, patch a :=
    fun ⟨_,_⟩ e => cover (p _ e.1 _ e.2)
  obtain ⟨r,d,b⟩ := lebesgue_number_lemma_of_metric (v.isCompact.prod w.isCompact) opened h
  refine ⟨r/2,half_pos d,fun u l j k e m => ?_⟩
  suffices ∃ a : ℝ × ℝ, ∀ x y, u x ≠ 0 → l y ≠ 0 → (x,y) ∈ patch a by
    obtain ⟨a,z⟩ := this
    exact ⟨-a.1,-a.2,transport _ _ _ (fun x y q h => (z x y q h).1),
      transport _ _ _ (fun y x h q => (z x y q h).2)⟩
  by_cases o : ∃ x y, u x ≠ 0 ∧ l y ≠ 0
  · obtain ⟨x,y,hx,hy⟩ := o
    obtain ⟨a,q⟩ := b (x,y) ⟨subset_tsupport _ (e x hx),subset_tsupport _ (m y hy)⟩
    refine ⟨a,fun s t hs ht => q ?_⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨diameter j hx hs,diameter k hy ht⟩
  exact ⟨0,fun x y hx hy => (o ⟨x,y,hx,hy⟩).elim⟩

end
end FromAxioms.PlaneSeparation
