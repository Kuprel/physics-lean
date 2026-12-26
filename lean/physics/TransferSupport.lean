import physics.PhysicalTime
import physics.ThinBand

/-!
# Strong continuity of scalar evolution on its physical support

Use the closed space of vectors continuous at time zero. Every vector
translated by a positive Euclidean time belongs to this space, including
a specific nonzero field excitation. This avoids assuming any mesh
regularity of the raw families used to define positive-time words.
-/
namespace Theory.TransferSupport
open ScalarTransfer Real Filter Topology
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht) {s u : ℝ}

def P (s : ℝ) : A.H →L[ℝ] A.H :=
  if h : 0 < s then transfer ht A s h else ContinuousLinearMap.id ℝ _

theorem initial (h : s ≤ 0) (x : A.H) : P A s x = x := by
  rw [P,dite_eq_right h.not_gt]
  rfl

theorem chain (hs : 0 ≤ s) (hu : 0 ≤ u) (x : A.H) :
    P A (s+u) x = P A s (P A u x) := by
  rcases hs.eq_or_lt with e|h
  · rw [← e,zero_add,initial A le_rfl]
  rcases hu.eq_or_lt with e|k
  · rw [← e,add_zero,initial A le_rfl]
  simp only [P,dite_eq_left h,dite_eq_left k,dite_eq_left (add_pos h k)]
  exact PhysicalTime.add A h k x

theorem symmetric (s : ℝ) (x y : A.H) : ⟪P A s x,y⟫_ℝ = ⟪x,P A s y⟫_ℝ := by
  by_cases h : 0 < s
  · rw [P,dite_eq_left h]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.adjoint _)) x y
  rw [initial A (not_lt.mp h),initial A (not_lt.mp h)]

theorem decay (hs : 0 ≤ s) (x : A.H) : ‖P A s x‖ ≤ exp (-s/16)*‖x‖ := by
  rcases hs.eq_or_lt with e|h
  · rw [← e,initial A le_rfl]; simp
  rw [P,dite_eq_left h]
  apply ContinuousLinearMap.le_of_opNorm_le
  apply (A.bound _).trans_eq
  change exp (-(s/2+s/2)/16) = _
  rw [add_halves]

theorem contract (s : ℝ) (x : A.H) : ‖P A s x‖ ≤ ‖x‖ := by
  rcases le_total s 0 with h|h
  · exact (congrArg norm (initial A h x)).le
  exact (decay A h x).trans (mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (by linarith)))

theorem later (hs : 0 ≤ s) (h : s ≤ u) (x : A.H) :
    ‖P A u x‖^2 ≤ ‖P A s x‖^2 := by
  rw [← sub_add_cancel u s,chain A (sub_nonneg.mpr h) hs]
  exact pow_le_pow_left₀ (norm_nonneg _) (contract A _ _) 2

theorem drop (hs : 0 ≤ s) (x : A.H) :
    ‖P A s x-x‖^2 ≤ ‖x‖^2 - ‖P A s x‖^2 := by
  have k : ⟪P A s x,x⟫_ℝ = ‖P A (s/2) x‖^2 := by
    conv_lhs => rw [← add_halves s,chain A (div_nonneg hs (by norm_num : (0:ℝ) ≤ 2)) (div_nonneg hs (by norm_num : (0:ℝ) ≤ 2)),symmetric]
    rw [real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real,k]
  linarith only [later A (div_nonneg hs (by norm_num : (0:ℝ) ≤ 2)) (half_le_self hs) x]

theorem smooth (hs : 0 < s) (x : A.H) :
    ContinuousAt (fun r => P A r (P A s x)) 0 := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let S := (fun r => ‖P A r x‖^2) '' Set.Ioi 0
  have ne : S.Nonempty := ⟨_,s,hs,rfl⟩
  have b : BddAbove S := by
    refine ⟨‖x‖^2,?_⟩
    rintro _ ⟨r,_,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (contract A _ _) 2
  obtain ⟨_,⟨u,hu,rfl⟩,m⟩ := exists_lt_of_lt_csSup ne
    (sub_lt_self (sSup S) (pow_pos hε 2))
  change 0 < u at hu
  let w := min s (u/2)
  have hw : 0 < w := lt_min hs (half_pos hu)
  have hw' : w ≤ s := min_le_left _ _
  have hw'' : w ≤ u/2 := min_le_right _ _
  refine ⟨w,hw,?_⟩
  intro r hr
  rw [dist_zero_right,Real.norm_eq_abs] at hr
  rw [initial A le_rfl,dist_eq_norm]
  rcases le_total r 0 with h|h
  · rw [initial A h,sub_self,norm_zero]; exact hε
  have e : ‖P A r (P A w x) - P A w x‖^2 < ε^2 := by
    apply (drop A h _).trans_lt
    rw [← chain A h hw.le]
    have a := le_csSup b (show ‖P A w x‖^2 ∈ S from ⟨w,hw,rfl⟩)
    have d := later A (add_nonneg h hw.le) (show r+w ≤ u by
      linarith only [hw'',(le_abs_self r).trans_lt hr]) x
    linarith only [m,a,d]
  have p : ‖P A r (P A w x) - P A w x‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le e
  have e1 := sub_nonneg.mpr hw'
  have e2 : P A r (P A s x) - P A s x = P A (s-w) (P A r (P A w x) - P A w x) := by
    rw [map_sub,← chain A e1 h,add_comm (s-w),chain A h e1,
      ← chain A e1 hw.le,sub_add_cancel]
  rw [e2]
  exact (contract A _ _).trans_lt p

def regular : Submodule ℝ A.H where
  carrier := {x | ContinuousAt (fun s => P A s x) 0}
  zero_mem' := by simp; exact continuousAt_const
  add_mem' {x y} hx hy := by
    change ContinuousAt (fun s => P A s x) 0 at hx
    change ContinuousAt (fun s => P A s y) 0 at hy
    change ContinuousAt (fun s => P A s (x+y)) 0
    simpa only [map_add,Pi.add_def] using hx.add hy
  smul_mem' c x hx := by
    change ContinuousAt (fun s => P A s x) 0 at hx
    change ContinuousAt (fun s => P A s (c • x)) 0
    simpa only [map_smul,Pi.smul_def] using hx.const_smul c

theorem close (s : ℝ) (x y : A.H) : dist (P A s x) (P A s y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact contract A _ _

theorem closed : IsClosed (regular A : Set A.H) := by
  apply isClosed_of_closure_subset
  intro x h
  change ContinuousAt (fun s => P A s x) 0
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨y,hy,b⟩ := Metric.mem_closure_iff.mp h (ε/3) (by positivity)
  change ContinuousAt (fun s => P A s y) 0 at hy
  obtain ⟨δ,hδ,k⟩ := Metric.continuousAt_iff.mp hy (ε/3) (by positivity)
  refine ⟨δ,hδ,fun {r} hr => ?_⟩
  have c := (close A r x y).trans_lt b
  have d := (close A 0 x y).trans_lt b
  rw [dist_comm] at d
  linarith only [c,d,k hr,dist_triangle (P A r x) (P A r y) (P A 0 y),
    dist_triangle (P A r x) (P A 0 y) (P A 0 x)]

instance complete : CompleteSpace (regular A) := (closed A).completeSpace_coe

theorem diff {s u : ℝ} (hu : 0 ≤ u) (hs : u ≤ s) (x : A.H) :
    dist (P A s x) (P A u x) ≤ dist (P A (s-u) x) x := by
  have a := close A u (P A (s-u) x) x
  rw [← chain A hu (sub_nonneg.mpr hs),add_sub_cancel] at a
  exact a

theorem continuous (x : regular A) : Continuous (fun s => P A s x.val) := by
  have hc : ContinuousAt (fun s => P A s x.val) 0 := x.property
  have hm (r : ℝ) : P A r x.val = P A (max r 0) x.val := by
    rcases le_total 0 r with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h,initial A h,initial A le_rfl]
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,k⟩ := Metric.continuousAt_iff.mp hc ε hε
  have c : ContinuousAt (fun u : ℝ => max u 0) s := by fun_prop
  obtain ⟨η,hη,z⟩ := Metric.continuousAt_iff.mp c δ hδ
  refine ⟨η,hη,fun {u} hu => ?_⟩
  rw [hm u,hm s]
  have e := z hu
  rw [Real.dist_eq] at e
  rcases le_total (max s 0) (max u 0) with h|h
  · have a := k (x := max u 0-max s 0) (by simpa [Real.dist_eq] using e)
    rw [initial A le_rfl] at a
    exact (diff A (le_max_right s _) h _).trans_lt a
  rw [dist_comm]
  have a := k (x := max s 0-max u 0) (by rw [Real.dist_eq,sub_zero,abs_sub_comm]; exact e)
  rw [initial A le_rfl] at a
  exact (diff A (le_max_right u _) h _).trans_lt a


theorem active : Nontrivial (regular A) := by
  let d : ℝ := 2*(1/10000)
  have p : 0 < d := by unfold d; norm_num
  have h : half d p = ThinBand.step := by
    unfold half ThinBand.step ThinBand.width
    simp only [d,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have k : P A d ≠ 0 := by
    rw [P,dite_eq_left p,transfer,h]
    exact (ThinBand.nonzero ht A).1
  have w : ∃ x, P A d x ≠ 0 := by
    by_contra! bad
    exact k (ContinuousLinearMap.ext fun x => bad x)
  obtain ⟨x,hx⟩ := w
  exact ⟨⟨P A d x,smooth A p x⟩,0,fun e => hx (congrArg Subtype.val e)⟩

end
end Theory.TransferSupport
