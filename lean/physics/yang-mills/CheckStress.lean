import CheckDirection

/-!
# One positive scalar test on the Ward tensor
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

def marks (T : Hierarchy C) (w : Raw C) (i : Fin w.length) : T.Tag := T.project (w.get i).2

def sites (w : Raw C) (i : Fin w.length) : Spacetime := (w.get i).1

theorem marks_cons (T : Hierarchy C) (q : C.Token) (x : Spacetime) (w : Raw C) :
    marks T ((x,q)::w) = first (T.project q) (marks T w) := by
  ext1 i
  cases i using Fin.cases <;> rfl

theorem sites_cons (q : C.Token) (x : Spacetime) (w : Raw C) :
    sites ((x,q)::w) = point x (sites w) := by
  ext1 i
  cases i using Fin.cases <;> rfl

theorem good_sites {w : Raw C} : Good w ↔ Injective (sites w) := by
  have e : w.map Prod.fst = List.ofFn (sites w) := by
    conv_lhs => rw [← List.ofFn_get w]
    rw [List.map_ofFn]
    rfl
  rw [Good,e,List.nodup_ofFn]

theorem read_cons (q : C.Token) (x : Spacetime) (w : Raw C) :
    read T none ((x,q)::w) =
      momentAt T (first (T.project q) (marks T w)) (point x (sites w)) := by
  rw [← marks_cons T q x w,← sites_cons q]
  rfl

theorem point_good (q : C.Token) (x : Spacetime) (w : Raw C) :
    Good ((x,q)::w) ↔ Injective (point x (sites w)) := by rw [good_sites,sites_cons]

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

def tensor (a b : Axis) := E.token ⟨4,T.stress a b⟩

/-- The sum of the reflected diagonal stress correlations along the
positive time axis, in the Wilson mixture. -/
def total (r : ℝ) := ∑ a : Axis, ∑ b : Axis, E.axisPair (E.tensor a b) r

def StressTail (α : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ t s, 1 ≤ t → 0 ≤ s →
    E.total (2*t) - E.total (2*t+s) ≤ (A * Real.exp (-α*t))^2

theorem total_anti : AntitoneOn E.total (Ioi 0) := by
  intro x hx y hy u
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    E.axis_anti (E.tensor a b) hx hy u

theorem total_pos {t : ℝ} (ht : 0 < t) : 0 ≤ E.total t :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => E.axis_nonneg (E.tensor a b) ht

theorem tensor_fast (d : E.StressTail α) (a b : Axis) : E.Fast α (E.tensor a b) := by
  obtain ⟨A,p,h⟩ := d
  refine ⟨A,p,?_⟩
  intro t s ht hs
  have e := h t s ht hs
  simp only [total,← Finset.sum_sub_distrib] at e
  let f (i j : Axis) := E.axisPair (E.tensor i j) (2*t) - E.axisPair (E.tensor i j) (2*t+s)
  have z (i j : Axis) : 0 ≤ f i j :=
    sub_nonneg.mpr (E.axis_anti _ (by rw [mem_Ioi]; linarith)
      (by rw [mem_Ioi]; linarith) (by linarith))
  apply le_trans _ e
  exact (Finset.single_le_sum (s:=Finset.univ) (fun j _ => z a j)
    (Finset.mem_univ b)).trans (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (s:=Finset.univ) (fun j _ => z i j)) (Finset.mem_univ a))

theorem rotated_tensor (R : Ward.Rotation) (a b : Axis) (x : Spacetime)
    (i : Injective (point x (sites w))) :
    atPoint T (E.spin R (E.tensor a b)) w x =
      ∑ j : Axis, ∑ k : Axis,
        (R.val j a * R.val k b) * atPoint T (E.tensor j k) w x := by
  obtain ⟨L,l⟩ := moment_first E.continuum.fieldSpace i (marks T w)
  let A (d : T.Tag) : T.Tag := ⟨d.1,E.stress.act d.1 R d.2⟩
  have k (q : C.Token) : E.spin R q = E.token (A (T.project q)) := rfl
  rw [k,tensor,E.token_eq]
  simp only [atPoint,read_cons,tensor,token_eq,l,A,E.stress.tensor,map_sum,map_smul,
    smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul]

theorem spin_isolated (p : 0 < α) (d : E.StressTail α) (a b : Axis) (R : Ward.Rotation) :
    Isolated (T:=T) α (E.spin R (E.tensor a b)) := by
  intro c hc v
  choose M pos u using fun (i j : Axis) => E.isolated p (E.tensor_fast d i j) c hc v
  let W (i j : Axis) := R.val i a * R.val j b
  let K := ∑ i, ∑ j, |W i j| * M i j
  have k : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (pos i j).le
  refine ⟨K+1,by positivity,?_⟩
  intro w f h g' t ht x y l m
  have j (z : Spacetime) (hz : h+c+t ≤ time z) : Injective (point z (sites w)) :=
    (point_good (E.tensor a b) z w).mp
      (g'.clear (f.spread.good hc) (by linarith : h < time z) _)
  rw [E.rotated_tensor _ _ _ _ (j x l),E.rotated_tensor _ _ _ _ (j y m)]
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : K ≤ K+1)
    (Real.exp_pos _).le)
  unfold K
  simp only [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u r s w f h g' t ht x y l m) (abs_nonneg _)

theorem stress_normal (p : 0 < α) (d : E.StressTail α) (a b : Axis)
    {n : Spacetime} (hn : ‖n‖ = 1) (hc : 0 < c) (v : List C.Token) :
    ∃ K : ℝ, 0 < K ∧ ∀ w, Placed c v w → ∀ h, (∀ z ∈ w, ⟪n,z.1⟫_ℝ ≤ h) →
      ∀ t, 1 ≤ t → ∀ x y : Spacetime, h+c+t ≤ ⟪n,x⟫_ℝ → h+c+t ≤ ⟪n,y⟫_ℝ →
        |atPoint T (E.tensor a b) w x - atPoint T (E.tensor a b) w y| ≤ K * Real.exp (-α*t) :=
  E.normal hn (E.spin_isolated p d a b) hc v

theorem total_limit : ∃ b : ℝ, 0 ≤ b ∧ Tendsto E.total atTop (𝓝 b) := by
  choose l u using fun i j => E.axis_limit (E.tensor i j)
  have e : Tendsto E.total atTop (𝓝 (∑ i, ∑ j, l i j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => u i j
  exact ⟨_,ge_of_tendsto e ((eventually_gt_atTop 0).mono fun _ a => E.total_pos a),e⟩

/-- The plateau is arbitrary. No purity assumption enters the test. -/
theorem tail_iff {b : ℝ} (l : Tendsto E.total atTop (𝓝 b)) :
    E.StressTail α ↔ ∃ A : ℝ, 0 < A ∧ ∀ t, 1 ≤ t →
      E.total (2*t) - b ≤ (A * Real.exp (-α*t))^2 := by
  constructor
  · rintro ⟨A,p,h⟩
    refine ⟨A,p,?_⟩
    intro t ht
    refine le_of_tendsto (tendsto_const_nhds.sub
      (l.comp (tendsto_atTop_add_const_left _ (2*t) tendsto_id))) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact h t s ht hs
  rintro ⟨A,p,h⟩
  refine ⟨A,p,?_⟩
  intro t s ht hs
  have z : b ≤ E.total (2*t+s) := by
    apply le_of_tendsto l
    filter_upwards [eventually_ge_atTop (2*t+s)] with r hr
    exact E.total_anti (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) hr
  exact (sub_le_sub_left z _).trans (h t ht)

end EuclideanData

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.total_limit
#print axioms WilsonPublicCheck.Reflected.EuclideanData.tail_iff
#print axioms WilsonPublicCheck.Reflected.EuclideanData.stress_normal
