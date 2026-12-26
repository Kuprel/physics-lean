import CheckTorus
import math.WilsonPath
import math.WilsonCurvature

/-!
# Moving local Wilson insertions along the time direction

Cut the periodic integral at the two ends of each insertion window.
Sliding an insertion changes the two free propagation lengths by
opposite amounts. The resulting curvature compares rectangular
partition integrals at fixed spatial size and fixed bare coupling.
-/
set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology YangMills
noncomputable section

namespace Rectangle
open WilsonBootstrap WilsonChain WilsonPurity ComplexConjugate
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
open Mirror
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

open WilsonPath

variable {a b : ℕ}

abbrev Batch (g : GaugeGroup) (l : ℕ+) := Rows (Configuration g l) l

def project (g : GaugeGroup) (l : ℕ+) : C(Batch g l,Configuration g l) :=
  ⟨fun p => build p.1 p.2,put_cont g (cube l) (cube l) timeAxis⟩

theorem time_index (u : Site l) : atTime u = index l (height u) :=
  (index_val (atTime u)).symm

theorem project_space (p : Batch g l) (u : Site l) {j : Axis} (d : j ≠ timeAxis) :
    project g l p (u,j) = p.1 (index l (height u)) (originAt u,j) := by
  change build p.1 p.2 (u,j) = _
  rw [build_apply,ite_eq_right d,time_index]

theorem project_link (p : Batch g l) (u : Site l) :
    project g l p (u,timeAxis) = p.2 (index l (height u)) (originAt u,timeAxis) := by
  change build p.1 p.2 (u,timeAxis) = _
  rw [build_apply,ite_eq_left rfl,time_index]

theorem origin_jump (u : Site l) (a : ℕ) :
    originAt (u + jump l a) = originAt u := by
  funext j
  by_cases d : j = timeAxis
  · simp only [originAt,base,ite_eq_left d]
    rfl
  have e : (u + jump l a) j = u j := by simp [jump,Pi.single_eq_of_ne d]
  simp only [originAt,base,e]
  rfl

theorem span_bounds {u : Site l} {j : Axis} (e : (u,j) ∈ front l a ∪ walls l a) :
    height u ≤ a ∧ (j = timeAxis → height u < a) := by
  rcases e with e|⟨s,t⟩
  · exact ⟨e.1.le,fun _ => e.1⟩
  · change height u = 0 ∨ height u = a at t
    exact ⟨by omega,fun b => (s b).elim⟩

theorem prefix_eq (h : a+b < l.val) (t : 0 < b) (x y z : Configuration g l)
    (p q : Batch g l) :
    EqOn (project g l (pinned (a+b) x y (splice a (z,p,q))))
      (project g l (pinned a x z p)) (front l a ∪ walls l a) := by
  rintro ⟨u,j⟩ e
  have w := span_bounds e
  by_cases d : j = timeAxis
  · subst j
    rw [project_link,project_link]
    simp only [pinned,first_link h z p q (w.2 rfl)]
  rw [project_space _ _ d,project_space _ _ d,first_space h t x y z p q w.1]

theorem suffix_eq (h : a+b < l.val) (t : 0 < a) (r : 0 < b)
    (x y z : Configuration g l) (p q : Batch g l) :
    EqOn (advance g l a (project g l (pinned (a+b) x y (splice a (z,p,q)))))
      (project g l (pinned b z y q)) (front l b ∪ walls l b) := by
  rintro ⟨u,j⟩ e
  have w := span_bounds e
  have d : height (u + jump l a) = a + height u :=
    (advance_height (show height u + a < l.val by omega)).trans (add_comm _ _)
  change project g l _ (u + jump l a,j) = _
  by_cases i : j = timeAxis
  · subst j
    rw [project_link,project_link,d,origin_jump]
    simp only [pinned,second_link h z p q (w.2 rfl)]
  rw [project_space _ _ i,project_space _ _ i,d,origin_jump,second_space h t r x y z p q w.1]

def oneCost (g : GaugeGroup) (l : ℕ+) :
    Configuration g l → Configuration g l → Configuration g l → ℝ :=
  price (x := cube l) timeAxis

theorem oneCost_cont (g : GaugeGroup) (l : ℕ+) : ContinuousPrice (oneCost g l) := by
  let X := Configuration g l
  exact price_cont (x := cube l) (g := g) (A := X × X × X)
    (U := fun p => p.1) (V := fun p => p.2.1) (W := fun p => p.2.2)
    timeAxis (by fun_prop) (by fun_prop) (by fun_prop)

def piece (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ) (a : ℕ)
    (f : C(Configuration g l,ℂ)) : Sheet (Configuration g l) :=
  amplitude (productLaw l ν) (oneCost_cont g l) β a (f.comp (project g l))

theorem piece_add (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (h : a+b < l.val) (t : 0 < a) (u : 0 < b)
    {f j : C(Configuration g l,ℂ)} (i : InSlab a f) (e : InSlab b j) :
    WilsonChain.product (productLaw l ν) (piece ν β a f) (piece ν β b j) =
      piece ν β (a+b) (f * later a j) := by
  apply amplitude_add _ h t u
  intro x y z p q
  exact congrArg₂ (· * ·) (i _ _ (prefix_eq h u x y z p q))
    (e _ _ (suffix_eq h t u x y z p q))

set_option backward.isDefEq.respectTransparency false

theorem empty_piece (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (h : a < l.val) (t : 0 < a) :
    piece (l := l) ν β a 1 =
      walk (productLaw l ν) (sheet (cube l) timeAxis ν β) a :=
  empty_power (l := l) (productLaw l ν) (oneCost_cont g l) β
    (sheet (cube l) timeAxis ν β) (fun _ _ => rfl) t h

theorem slide_piece (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (h : l.val = 4*L) {s : ℕ} (t : 0 < s) (u : s < L)
    {f : C(Configuration g l,ℂ)} (v : InSlab L f) (w : InSlab L (later s f)) :
    let μ := productLaw l ν
    let k := walk μ (sheet (cube l) timeAxis ν β) s
    WilsonChain.product μ (piece ν β L (later s f)) k = WilsonChain.product μ k (piece ν β L f) := by
  have i := inSlab_one g l s
  have d : later L (1 : C(Configuration g l,ℂ)) = 1 := by
    apply ContinuousMap.ext
    intro _
    rfl
  dsimp only
  rw [← empty_piece ν β (by omega : s < l.val) t,
    piece_add ν β (by omega : L+s < l.val) (quarter_pos h) t w i,
    piece_add ν β (by omega : s+L < l.val) t (quarter_pos h) i v,
    d,mul_one,one_mul,add_comm L s]

theorem piece_sub (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)
    (a : ℕ) (f j : C(Configuration g l,ℂ)) :
    piece ν β a (f-j) = piece ν β a f - piece ν β a j := by
  unfold piece amplitude
  rw [← WilsonPath.average_sub]
  congr 1
  apply ContinuousMap.ext
  intro p
  simp only [WilsonPath.weighted,ContinuousMap.coe_mk,ContinuousMap.comp_apply,
    sub_apply,mul_sub]

theorem bill_eq (h : l.val = 4*L) (p : Batch g l) :
    bill (oneCost g l) L p = slabEnergy L (project g l p) := by
  change bill (oneCost g l) L p = slabEnergy L (build p.1 p.2)
  rw [bill,slab_prices h]
  symm
  refine Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
    (fun _ _ _ _ e => Fin.ext e) ?_ ?_
  · intro k hk
    exact ⟨⟨k,Finset.mem_range.mp hk⟩,Finset.mem_univ _,rfl⟩
  intro k _
  have i : index l k.val = within h k := Fin.ext (index_eq (by omega))
  rw [stepPrice,i]
  rfl

theorem inserted_eq (h : l.val = 4*L) (β : ℝ) {f : C(Configuration g l,ℂ)}
    (i : InSlab L f) (U V : Configuration g l) (p : Batch g l) :
    dress L β f (fill g l L ((U,V),build p.1 p.2)) =
      WilsonPath.weighted (oneCost_cont g l) β L (f.comp (project g l))
        ((U,advance g l L V),p) := by
  simp only [WilsonPath.weighted,ContinuousMap.coe_mk,ContinuousMap.comp_apply,
    dress,bill_eq h,mix h,i _ _ (fill_agrees h U V p.1 p.2)]
  rfl

theorem arc_piece (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {f : C(Configuration g l,ℂ)} (i : InSlab L f)
    (U V : Configuration g l) :
    arc ν L β f (U,V) = piece ν β L f (U,advance g l L V) := by
  let c : Configuration g l → ℂ := fun Y => dress L β f (fill g l L ((U,V),Y))
  have t : Continuous c := (dress L β f).continuous.comp
    ((fill g l L).continuous.comp (continuous_const.prodMk continuous_id))
  have m : MeasurePreserving (project g l) (bothLaw (productLaw l ν) l) (productLaw l ν) :=
    put_law ν (SameBase.self timeAxis (cube l))
  have e := integral_map (μ := bothLaw (productLaw l ν) l) m.measurable.aemeasurable
    t.aestronglyMeasurable
  rw [m.map_eq] at e
  refine e.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun p => inserted_eq h β i U V p)

theorem glue_piece (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {f j : C(Configuration g l,ℂ)}
    (i : InSlab L f) (v : InSlab L j) :
    glue (productLaw l ν) (arc ν L β f) (arc ν L β j) =
      glue (productLaw l ν) (piece ν β L f) (piece ν β L j) := by
  let a := piece ν β L f
  let b := piece ν β L j
  have m : MeasurePreserving (advance g l L) (productLaw l ν) (productLaw l ν) :=
    WilsonResampling.rearrange_haar ν (slide (jump l L))
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  have c : Continuous (fun z => a (x,z) * conj (b (y,z))) := by fun_prop
  have r := integral_map (μ := productLaw l ν) m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at r
  simp only [glue_apply,arc_piece h ν β i,arc_piece h ν β v]
  exact r.symm

theorem copies_piece (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {f : C(Configuration g l,ℂ)} (i : InSlab L f) :
    copies ν L β f = fourth (productLaw l ν) (piece ν β L f) / partition l ν β := by
  rw [copies_eq ν h β i,fourth,glue_piece h ν β i i]
  rfl

theorem period_piece (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) :
    moment (productLaw l ν) (sheet (cube l) timeAxis ν β) (2*L) = partition l ν β := by
  have t := quarter_pos h
  have d := inSlab_one g l L
  erw [moment_double (productLaw l ν) (sheet_adj (cube l) timeAxis ν β) t,← empty_piece ν β (by omega : L < l.val) t,
    fourth,← glue_piece h ν β d d]
  exact partition_eq ν h β

theorem opposed (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {f j : C(Configuration g l,ℂ)} (i : InSlab L f) (v : InSlab L j) :
    let μ := productLaw l ν
    let w := walk μ (sheet (cube l) timeAxis ν β) L
    (∫ U, f U * j (shifted g (opposite l L) U) ∂wilsonLaw g l β ν) =
      cycle μ (piece ν β L f) w (piece ν β L j) w / (partition l ν β : ℂ) := by
  have t := quarter_pos h
  have d := inSlab_one g l L
  have e := arc_closed ν h β i d v d
  dsimp only at e ⊢
  rw [cycle,glue_piece h ν β i d,glue_piece h ν β d v,empty_piece ν β (by omega : L < l.val) t] at e
  rw [cycle,e]
  simp only [close,ContinuousMap.coe_mk,one_apply,map_one,mul_one]

/-- The public cube with the time length replaced by twice n. -/
def periodicAt (l : ℕ+) (ν : Measure g.image) (β : ℝ) (n : ℕ) :=
  if p : 0 < n then integralZ ν β (Function.update (cube l) timeAxis
    (⟨2*n,by omega⟩ : ℕ+)) else 0

theorem periodicAt_pos (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)
    (n : ℕ) (d : 0 < n) : 0 < periodicAt l ν β n := by
  rw [periodicAt,dite_eq_left d]
  exact positive _ _ _

theorem periodicAt_moment (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {n : ℕ} (d : 0 < n) :
    periodicAt l ν β n = moment (productLaw l ν) (sheet (cube l) timeAxis ν β) n := by
  let y := Function.update (cube l) timeAxis (⟨2*n,by omega⟩ : ℕ+)
  have h : SameBase timeAxis (cube l) y := fun j e => Function.update_of_ne e _ _
  have q : (y timeAxis).val = 2*n := by
    exact congrArg PNat.val (Function.update_self (β := fun _ : Axis => ℕ+)
      timeAxis (⟨2*n,by omega⟩ : ℕ+) (cube l))
  apply Complex.ofReal_injective
  rw [periodicAt,dite_eq_left d]
  refine (periodic h ν β).trans ?_
  rw [q]
  exact even_formula _ (sheet_adj _ _ _ _) d

theorem positive_time (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) (n : ℕ) (d : 0 < n) :
    0 < moment (productLaw l ν) (sheet (cube l) timeAxis ν β) n := by
  rw [← periodicAt_moment l ν β d]
  exact periodicAt_pos _ _ _ _ d

/-- A determinant of partition integrals with equal spatial volumes.
The shifts in temporal extent are ±2s about the half period. -/
def curvature (l : ℕ+) (ν : Measure g.image) (β : ℝ) (L s : ℕ) :=
  (periodicAt l ν β (L-s) * periodicAt l ν β (L+s) - periodicAt l ν β L ^ 2) /
    partition l ν β

theorem curvature_eq (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {s : ℕ} (u : s < L) :
    curvature l ν β L s = bend (productLaw l ν) (sheet (cube l) timeAxis ν β) L s := by
  rw [curvature,bend,period_piece h ν β,periodicAt_moment l ν β (by omega : 0 < L-s),
    periodicAt_moment l ν β (by omega : 0 < L+s),periodicAt_moment l ν β (quarter_pos h)]

theorem curvature_nonneg (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {s : ℕ} (u : s < L) :
    0 ≤ curvature l ν β L s := by
  rw [curvature_eq h ν β u]
  exact bend_nonneg _ (sheet_adj _ _ _ _) u

theorem curvature_mono (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {s r : ℕ} (t : s ≤ r) (u : r < L) :
    curvature l ν β L s ≤ curvature l ν β L r := by
  rw [curvature_eq h ν β (t.trans_lt u),curvature_eq h ν β u]
  exact bend_mono _ (sheet_adj _ _ _ _) (positive_time l ν β) t u

/-- Subtracting a time translate in one slab cancels the contributions
of equal transfer energies. The remaining estimate uses three time lengths. -/
theorem shifted_bound (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {s : ℕ} (t : 0 < s) (u : s < L) (b : Even s)
    {f j : C(Configuration g l,ℂ)} (v : InSlab L f) (w : InSlab L (later s f))
    (i : InSlab L j) :
    ‖∫ U, (later s f - f) U * j (shifted g (opposite l L) U) ∂wilsonLaw g l β ν‖ ^ 4 ≤
      16 * copies ν L β f * copies ν L β j * curvature l ν β L s ^ 2 := by
  have d := quarter_pos h
  rw [opposed h ν β (w.sub v) i,piece_sub,copies_piece h ν β v,copies_piece h ν β i,
    ← period_piece h ν β,curvature_eq h ν β u]
  exact shifted_estimate (productLaw l ν) (sheet_adj (cube l) timeAxis ν β) _ _ _ t u b
    (positive_time l ν β L d) (positive_time l ν β (2*L) (by omega))
    (slide_piece ν β h t u v w)



/-- Opposite time increments on a finite torus. The unshifted insertion,
its translate and the second increment must fit in the indicated slabs. -/
theorem shifted_fourth (h : l.val = 4*L) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] (β : ℝ) {s j r : ℕ} (t : 0 < s) (u : s < L) (b : Even s)
    (e : L+r = 2*j) (q : j ≤ L)
    {f : C(Configuration g l,ℂ)} (v : InSlab L f) (w : InSlab L (later s f))
    (i : InSlab L (later r (later s f - f))) :
    let a := later s f - f
    (WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) (later j a) (later j a))^4 ≤
      16 * copies ν L β f * copies ν L β (later r a) * curvature l ν β L s ^ 2 := by
  dsimp only
  rw [opposite_pair ν h β e q]
  have z := shifted_bound h ν β t u b v w (i.reversed h)
  rw [copies_reverse ν h] at z
  have k (x : ℂ) : x.re ^ 4 ≤ ‖x‖ ^ 4 := by
    rw [← abs_of_nonneg (show 0 ≤ x.re ^ 4 by positivity),abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm x) _
  exact (k _).trans z



end Rectangle

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Rectangle.shifted_bound
#print axioms WilsonPublicCheck.Rectangle.shifted_fourth
#print axioms WilsonPublicCheck.Rectangle.curvature_mono
