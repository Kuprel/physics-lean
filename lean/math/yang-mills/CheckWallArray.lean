import CheckWallLag

/-!
# Combining a spatial family of Wilson plane detectors

The response vector supplies the coefficients of a single detector. An
absolute row sum for the lagged Gram matrix, with a positive multiple of
the equal-time Gram matrix added before taking absolute values, controls
the cost. There is no factor counting the number of detectors.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonPairing WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace WallLag
variable {ι : Type} [Fintype ι]

theorem row_bound (K : ι → ι → ℝ) (w : ι → ℝ) {R : ℝ}
    (sym : ∀ i j, K i j = K j i) (row : ∀ i, ∑ j, |K i j| ≤ R) :
    ∑ i, w i * (∑ j, w j * K i j) ≤ R * ∑ i, (w i)^2 := by
  have a : ∑ i, ∑ j, (w i)^2 * |K i j| ≤ R * ∑ i, (w i)^2 := by
    rw [mul_comm,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have b : ∑ i, ∑ j, (w j)^2 * |K i j| ≤ R * ∑ i, (w i)^2 := by
    rw [Finset.sum_comm]
    convert a using 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [sym i j]
  have c : 2 * (∑ i, w i * (∑ j, w j * K i j)) ≤
      (∑ i, ∑ j, (w i)^2 * |K i j|) + ∑ i, ∑ j, (w j)^2 * |K i j| := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rcases le_total 0 (K i j) with h|h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg (sq_nonneg (w i - w j)) h]
    rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (w i + w j)) h]
  linarith only [a,b,c]

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

def combine (w : ι → ℝ) (a : ι → C(Configuration g l,ℂ)) :=
  ∑ i, w i • a i

theorem combine_plane (w : ι → ℝ) {a : ι → C(Configuration g l,ℂ)}
    (e : ∀ i, InSlab 0 (a i)) : InSlab 0 (combine w a) := by
  intro U V h
  simp only [combine,ContinuousMap.sum_apply,ContinuousMap.smul_apply,e _ U V h]

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
open Rectangle
omit [ν.IsHaarMeasure] in
theorem combine_rp (w : ι → ℝ) (a : ι → C(Configuration g l,ℂ))
    (b : C(Configuration g l,ℂ)) :
    rp ν β (combine w a) b = ∑ i, w i * rp ν β (a i) b := by
  rw [combine,rp_sum]
  simp only [rp,scale_left]

theorem combine_left (h : l.val = 4*L) (w : ι → ℝ) {a : ι → C(Configuration g l,ℂ)}
    (e : ∀ i, InSlab 0 (a i)) (b : C(Configuration g l,ℂ)) (t : ℕ) :
    planeCross ν β (combine w a) b t = ∑ i, w i * planeCross ν β (a i) b t := by
  have k (f : C(Configuration g l,ℂ)) (p : InSlab 0 f) :
      planeCross ν β f b t = rp ν β f (later t b) := by
    simpa only [later_zero,zero_add] using (rp_later ν β h p b 0 t).symm
  rw [k _ (combine_plane w e),combine_rp]
  exact Finset.sum_congr rfl fun i _ => by rw [k _ (e i)]

theorem cross_symm (h : l.val = 4*L) {a b : C(Configuration g l,ℂ)}
    (e : InSlab 0 a) (f : InSlab 0 b) (t : ℕ) :
    planeCross ν β a b t = planeCross ν β b a t := by
  have p := rp_later ν β h e b 0 t
  have q := rp_later ν β h f a t 0
  rw [zero_add] at p
  rw [add_zero] at q
  rw [← p,← q,rp,rp,reflect_swap]

/-- The quadratic cost uses the signed combination of both correlations. -/
def gram (s : ℕ) (u : ℝ) (a b : C(Configuration g l,ℂ)) :=
  planeCross ν β a b (2*s) + u * planeCross ν β a b 0

theorem gram_symm (h : l.val = 4*L) {a b : C(Configuration g l,ℂ)}
    (e : InSlab 0 a) (f : InSlab 0 b) (s : ℕ) (u : ℝ) :
    gram ν β s u a b = gram ν β s u b a := by
  unfold gram
  rw [cross_symm ν β h e f,cross_symm ν β h e f]

theorem gram_combine (h : l.val = 4*L) (w : ι → ℝ) {a : ι → C(Configuration g l,ℂ)}
    (e : ∀ i, InSlab 0 (a i)) (s : ℕ) (u : ℝ) (b : C(Configuration g l,ℂ)) :
    gram ν β s u (combine w a) b = ∑ i, w i * gram ν β s u (a i) b := by
  unfold gram
  rw [combine_left ν β h w e,combine_left ν β h w e,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gram_bound (h : l.val = 4*L) (w : ι → ℝ) {a : ι → C(Configuration g l,ℂ)}
    (e : ∀ i, InSlab 0 (a i)) {s : ℕ} {u R : ℝ}
    (row : ∀ i, ∑ j, |gram ν β s u (a i) (a j)| ≤ R) :
    gram ν β s u (combine w a) (combine w a) ≤ R * ∑ i, (w i)^2 := by
  rw [gram_combine ν β h w e]
  apply le_of_eq_of_le _ (row_bound _ w
    (fun i j => gram_symm ν β h (e i) (e j) s u) row)
  refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  rw [gram_symm ν β h (e i) (combine_plane w e),gram_combine ν β h w e]
  exact Finset.sum_congr rfl fun j _ => by rw [gram_symm ν β h (e i) (e j)]

/-- No single trial needs to recover a fixed fraction of the signal.
The coefficients are their actual mixed correlations. -/
theorem plane_of_array (h : l.val = 4*L) {a : ι → C(Configuration g l,ℂ)}
    (e : ∀ i, InSlab 0 (a i)) {s : ℕ} {u R V : ℝ} (v : 0 ≤ V)
    (r : 0 ≤ R) (row : ∀ i, ∑ j, |gram ν β s u (a i) (a j)| ≤ R)
    {f : C(Configuration g l,ℂ)}
    (b : V*R < ∑ i, (planeCross ν β (a i) f 0)^2) :
    Plane ν β s f V u := by
  let w := fun i => planeCross ν β (a i) f 0
  let S := ∑ i, (w i)^2
  have p : 0 < S := (mul_nonneg v r).trans_lt b
  have z : planeCross ν β (combine w a) f 0 = S := by
    rw [combine_left ν β h w e]
    simp only [S,w,sq]
  refine ⟨combine w a,combine_plane w e,?_⟩
  rw [z,sq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (gram_bound ν β h w e row) v)
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right b p

def translate (a : C(Configuration g l,ℂ)) (z : Site l) :=
  a.comp (shifted g z)

theorem translate_plane {a : C(Configuration g l,ℂ)} (e : InSlab 0 a)
    {z : Site l} (v : z timeAxis = 0) : InSlab 0 (translate a z) := by
  intro U V h
  apply e
  rintro ⟨x,i⟩ (b|⟨b,c⟩)
  · exact (Nat.not_lt_zero _ b.1).elim
  change U (x+z,i) = V (x+z,i)
  apply h
  right
  exact ⟨b,Or.inl (by simpa only [height,Pi.add_apply,v,add_zero] using
    (show height x = 0 from c.elim id id))⟩

/-- Simultaneous translation changes neither lagged nor equal-time
pairings. The response to the insertion is left at its original site. -/
theorem cross_translate (a b : C(Configuration g l,ℂ)) (z y : Site l) (t : ℕ) :
    planeCross ν β (translate a z) (translate b y) t =
      planeCross ν β a (translate b (y-z)) t := by
  let H := fun U : Configuration g l => star (a U) * translate b (y-z) (advance g l t U)
  have c : Continuous H := by unfold H; fun_prop
  have m := shift_law ν z β
  have e := integral_map (μ := wilsonLaw g l β ν)
    m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at e
  change _ = (∫ U, H U ∂wilsonLaw g l β ν).re
  rw [e]
  unfold planeCross
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  have q : shifted g (y-z) (advance g l t (shifted g z U)) =
      shifted g y (advance g l t U) := by
    funext i
    change U (i.1 + (y-z) + jump l t + z,i.2) = U (i.1 + y + jump l t,i.2)
    rw [show i.1 + (y-z) + jump l t + z = i.1 + y + jump l t by abel]
  simp only [H,translate,ContinuousMap.comp_apply,q]

variable (H : AddSubgroup (Site l))

/-- A single spatial row controls every source location. The subgroup
may be a coarse spatial grid or any finite subgroup of lattice translations. -/
def rowCost (s : ℕ) (u : ℝ) (a : C(Configuration g l,ℂ)) :=
  ∑ z : H, |gram ν β s u a (translate a z)|

def responseSum (a f : C(Configuration g l,ℂ)) :=
  ∑ z : H, (planeCross ν β (translate a z) f 0)^2

theorem row_eq (s : ℕ) (u : ℝ) (a : C(Configuration g l,ℂ)) (z : H) :
    ∑ y : H, |gram ν β s u (translate a z) (translate a y)| =
      rowCost ν β H s u a := by
  unfold rowCost
  refine Fintype.sum_equiv (Equiv.subRight z) _ _ fun y => ?_
  change |gram ν β s u (translate a z) (translate a y)| =
    |gram ν β s u a (translate a ((y : Site l) - (z : Site l)))|
  unfold gram
  rw [cross_translate,cross_translate]

theorem plane_of_translates (h : l.val = 4*L) (d : ∀ z : H, z.val timeAxis = 0)
    {a f : C(Configuration g l,ℂ)} (e : InSlab 0 a) {s : ℕ} {V u : ℝ} (v : 0 ≤ V)
    (b : V * rowCost ν β H s u a < responseSum ν β H a f) :
    Plane ν β s f V u :=
  plane_of_array ν β h (a := fun z : H => translate a z) (fun z => translate_plane e (d z))
    v (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun i => (row_eq ν β H s u a i).le) b

def rowAbs (t : ℕ) (a : C(Configuration g l,ℂ)) :=
  ∑ z : H, |planeCross ν β a (translate a z) t|
omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem row_le (s : ℕ) {u : ℝ} (hu : 0 ≤ u) (a : C(Configuration g l,ℂ)) :
    rowCost ν β H s u a ≤ rowAbs ν β H (2*s) a + u*rowAbs ν β H 0 a := by
  unfold rowCost rowAbs
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  unfold gram
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hu]

end WallLag

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.WallLag.row_bound
#print axioms WilsonPublicCheck.WallLag.gram_combine
#print axioms WilsonPublicCheck.WallLag.plane_of_translates
