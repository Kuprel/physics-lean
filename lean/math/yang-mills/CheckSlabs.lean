import CheckMirror
import math.WilsonGluing

/-!
# A partition integral bound for Wilson correlations

Split a periodic Wilson lattice of time extent 4L into four equal
slabs. Draw the four sets of spatial boundary links once each.
Draw the open interiors independently. Opposite slabs are oriented
the same way. Assign half of each purely spatial face on a boundary
to each adjacent slab.

Integrating out the open interiors gives the four kernels of the
replica inequality. The empty kernel recovers the original partition
integral exactly. Gluing twice as many copies defines the second
partition integral, at unchanged spatial size and bare coupling.

The finite-lattice inequalities are unconditional. They do not yet
supply a decay estimate for the partition shortfall.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Mirror
open Wilson
open scoped Classical
variable {l : ℕ+}

open WilsonGluing WilsonPurity WilsonResampling ComplexConjugate
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {L : ℕ}

/-- Half-period translation on a time circle of length 4L. -/
def opposite (l : ℕ+) (L : ℕ) : Site l := Pi.single timeAxis ((2*L:ℕ) : ZMod l.val)

theorem quarter_pos (h : l.val = 4*L) : 0 < L := by
  have := l.pos
  omega

theorem opposite_twice (h : l.val = 4*L) : opposite l L + opposite l L = 0 := by
  funext i
  by_cases a : i = timeAxis
  · subst i
    simp only [opposite,Pi.add_apply,Pi.single_eq_same,Pi.zero_apply,← Nat.cast_add]
    rw [show 2*L + 2*L = l.val by omega,ZMod.natCast_self]
  simp [opposite,Pi.single_eq_of_ne a]

theorem opposite_height (h : l.val = 4*L) (x : Site l) :
    height (x + opposite l L) = if height x < 2*L then height x + 2*L else height x - 2*L := by
  have p := quarter_pos h
  have b := ZMod.val_lt (x timeAxis)
  have e : (opposite l L timeAxis).val = 2*L := by
    simp only [opposite,Pi.single_eq_same]
    exact ZMod.val_natCast_of_lt (by omega)
  by_cases z : height x < 2*L
  · rw [ite_eq_left z]
    unfold height at z ⊢
    rw [Pi.add_apply,ZMod.val_add_of_lt (by rw [e]; omega),e]
  rw [ite_eq_right z]
  unfold height at z ⊢
  rw [Pi.add_apply,ZMod.val_add_of_le (by rw [e]; omega),e]
  omega

theorem origin_height (h : l.val = 4*L) (x : Site l) :
    height (origin timeAxis x) = l.val - 1 - height x := by
  let y := timeMirror x - unitStep l timeAxis
  have v : l.val = 2*(2*L) := by omega
  have a := height_step v y
  have b : height x < l.val := ZMod.val_lt _
  rw [show y + unitStep l timeAxis = timeMirror x from sub_add_cancel _ _,mirror_height] at a
  simp only [origin,ite_true]
  change height y = _
  split at a <;> omega

/-- Values on two spatial boundaries and independent values in the open slab. -/
def fill (g : GaugeGroup) (l : ℕ+) (L : ℕ) :
    C((Configuration g l × Configuration g l) × Configuration g l,Configuration g l) :=
  ⟨fun w e => if e ∈ front l L then w.2 e else
     if height e.1 = 0 then w.1.1 e else w.1.2 e,by
    apply continuous_pi
    intro e
    by_cases b : e ∈ front l L <;> by_cases a : height e.1 = 0 <;>
      simp only [a,b,ite_true,ite_false] <;> fun_prop⟩

def chunk (L : ℕ) (u v a b : Configuration g l) (e : Link l) :=
  if e ∈ front l L then a e else
  if e ∈ walls l L then (if height e.1 = 0 then u e else v e) else b e

def assemble (L : ℕ) (w : Eight (Configuration g l)) (e : Link l) :=
  if height e.1 < 2*L then chunk L w.1.1.1 w.1.2.1 w.2.1.1 w.2.1.2 e
  else chunk L w.1.1.2 w.1.2.2 w.2.2.1 w.2.2.2 (slide (opposite l L) e)

theorem chunk_diag (L : ℕ) (U : Configuration g l) (e : Link l) :
    chunk L U U U U e = U e := by simp [chunk]

theorem assemble_surj (h : l.val = 4*L) :
    Function.Surjective (assemble (l := l) (g := g) L) := by
  intro U
  let V := shifted g (opposite l L) U
  refine ⟨(((U,V),(U,V)),((U,U),(V,V))),?_⟩
  funext e
  simp only [assemble,chunk_diag]
  split
  · rfl
  change U (e.1 + opposite l L + opposite l L,e.2) = U e
  rw [add_assoc,opposite_twice h,add_zero]

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem assemble_cont (g : GaugeGroup) (l : ℕ+) (L : ℕ) :
    Continuous (assemble (g := g) (l := l) L) := by
  apply continuous_pi
  intro e
  by_cases b : height e.1 < 2*L
  · simp only [assemble,ite_eq_left b,chunk]
    by_cases t : e ∈ front l L <;> by_cases a : e ∈ walls l L <;>
      by_cases d : height e.1 = 0 <;> simp only [a,t,d,ite_true,ite_false] <;> fun_prop
  · simp only [assemble,ite_eq_right b,chunk]
    generalize slide (opposite l L) e = i
    by_cases t : i ∈ front l L <;> by_cases a : i ∈ walls l L <;>
      by_cases d : height i.1 = 0 <;> simp only [a,t,d,ite_true,ite_false] <;> fun_prop

def assembleHom (g : GaugeGroup) (l : ℕ+) (L : ℕ) :
    Eight (Configuration g l) →* Configuration g l where
  toFun := assemble L
  map_one' := by
    funext e
    simp only [assemble,chunk]
    split_ifs <;> rfl
  map_mul' w z := by
    funext e
    simp only [assemble,Pi.mul_apply,chunk]
    split_ifs <;> rfl

theorem assemble_law (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) :
    MeasurePreserving (assemble (g := g) L) (eightLaw (productLaw l ν)) (productLaw l ν) :=
  preserve _ (W := assembleHom g l L) (assemble_cont _ _ _) (assemble_surj h)

def otherHalf {X : Type} (w : Eight X) : Eight X :=
  ((w.1.1.swap,w.1.2.swap),w.2.swap)

theorem other_assemble (h : l.val = 4*L) (w : Eight (Configuration g l)) :
    shifted g (opposite l L) (assemble L w) = assemble L (otherHalf w) := by
  funext e
  have a : slide (opposite l L) (slide (opposite l L) e) = e := by
    change (e.1 + opposite l L + opposite l L,e.2) = e
    rw [add_assoc,opposite_twice h,add_zero]
  have b : height e.1 < l.val := ZMod.val_lt _
  change assemble L w (slide (opposite l L) e) = _
  have t : (slide (opposite l L) e).1 = e.1 + opposite l L := rfl
  simp only [assemble,t,opposite_height h,a,otherHalf,Prod.fst_swap,Prod.snd_swap]
  by_cases v : height e.1 < 2*L
  · rw [ite_eq_left v,ite_eq_left v,ite_eq_right (by omega)]
  rw [ite_eq_right v,ite_eq_right v,ite_eq_left (by omega)]

theorem fits_assemble (h : l.val = 4*L) (w : Eight (Configuration g l)) :
    EqOn (assemble L w) (fill g l L ((w.1.1.1,w.1.2.1),w.2.1.1))
      (front l L ∪ walls l L) := by
  have p := quarter_pos h
  intro e he
  have b : height e.1 < 2*L := by
    rcases he with t|t
    · exact t.1.trans (by omega)
    rcases t.2 with v|v <;> omega
  simp only [assemble,ite_eq_left b,fill,ContinuousMap.coe_mk,chunk]
  by_cases v : e ∈ front l L
  · rw [ite_eq_left v,ite_eq_left v]
  rw [ite_eq_right v,ite_eq_right v,ite_eq_left (he.resolve_left v)]

theorem far_link (h : l.val = 4*L) (e : Link l) (a : e ∈ front l L) :
    2*L ≤ height (bonds l e).1 ∧
    slide (opposite l L) (bonds l e) ∉ front l L ∪ walls l L := by
  rcases e with ⟨x,i⟩
  have p := quarter_pos h
  rcases a with ⟨u,v⟩
  change height x < L at u
  change 0 < height x ∨ i = timeAxis at v
  change 2*L ≤ height (origin i x) ∧
    (origin i x + opposite l L,i) ∉ front l L ∪ walls l L
  by_cases r : i = timeAxis
  · subst i
    rw [temporal_closed,opposite_height h,origin_height h]
    split <;> omega
  have w := v.resolve_right r
  rw [spatial_closed _ _ r,opposite_height h,show origin i x = timeMirror x from ite_eq_right r,
    mirror_height,ite_eq_right w.ne']
  split <;> omega

theorem far_plane (h : l.val = 4*L) (x : Site l) (a : height x = L) :
    timeMirror x + opposite l L = x := by
  have p := quarter_pos h
  funext i
  by_cases b : i = timeAxis
  · subst i
    apply ZMod.val_injective
    change height (timeMirror x + opposite l L) = height x
    rw [opposite_height h,mirror_height,a,ite_eq_right p.ne']
    split <;> omega
  simp [timeMirror,b,opposite,Pi.single_eq_of_ne b]

/-- Reversed interiors use the opposite orientation. No temporal
link is identified as part of a shared boundary. -/
def turn (g : GaugeGroup) (l : ℕ+) (L : ℕ) :=
  (reversal g l).comp (shifted g (opposite l L))

theorem turn_law (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (l : ℕ+) (L : ℕ) :
    MeasurePreserving (turn g l L) (productLaw l ν) (productLaw l ν) :=
  (reversal_prior ν l).comp (rearrange_haar ν (slide (opposite l L)))

theorem far_value (h : l.val = 4*L) (w : Eight (Configuration g l))
    (e : Link l) (a : e ∈ front l L) :
    timeMirrorLinks (assemble L w) e = turn g l L w.2.2.2 e := by
  obtain ⟨u,v⟩ := far_link h e a
  have z : slide (opposite l L) (bonds l e) ∉ front l L :=
    fun t => v (Or.inl t)
  have t : slide (opposite l L) (bonds l e) ∉ walls l L :=
    fun k => v (Or.inr k)
  change _ = timeMirrorLinks (shifted g (opposite l L) w.2.2.2) e
  rw [mirror_link,mirror_link,assemble,ite_eq_right (not_lt.mpr u),chunk,ite_eq_right z,ite_eq_right t]
  rfl

theorem far_assemble (h : l.val = 4*L) (w : Eight (Configuration g l)) :
    EqOn (timeMirrorLinks (assemble L w))
      (fill g l L ((w.1.1.1,w.1.2.2),turn g l L w.2.2.2))
      (front l L ∪ walls l L) := by
  intro e he
  by_cases v : e ∈ front l L
  · simp only [fill,ContinuousMap.coe_mk,ite_eq_left v]
    exact far_value h w e v
  have p := quarter_pos h
  have t : e ∈ walls l L := he.resolve_left v
  rcases e with ⟨x,i⟩
  have a : i ≠ timeAxis := t.1
  simp only [fill,ContinuousMap.coe_mk,ite_eq_right v,timeMirrorLinks,ite_eq_right a]
  rcases (show height x = 0 ∨ height x = L from t.2) with b|b
  · have r := fixed_site (l := l) (T := 2*L) (by omega) x (Or.inl b)
    rw [r,assemble,ite_eq_left (show height x < 2*L by omega),chunk,
      ite_eq_right v,ite_eq_left t,ite_eq_left b,ite_eq_left b]
  have r : ¬ height (timeMirror x) < 2*L := by
    rw [mirror_height,b,ite_eq_right p.ne']
    omega
  have m : slide (opposite l L) (timeMirror x,i) = (x,i) :=
    Prod.ext (far_plane h x b) rfl
  have j : height x ≠ 0 := by omega
  rw [assemble,ite_eq_right r,m,chunk,ite_eq_right v,ite_eq_left t,ite_eq_right j,ite_eq_right j]

def InSlab (L : ℕ) (f : C(Configuration g l,ℂ)) : Prop :=
  ∀ U V, EqOn U V (front l L ∪ walls l L) → f U = f V

def close (L : ℕ) (a b c d : C(Configuration g l,ℂ)) : C(Configuration g l,ℂ) :=
  ⟨fun U => (a U * conj (b (turn g l L U))) *
    (c (shifted g (opposite l L) U) * conj (d (reversal g l U))), by fun_prop⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem cycle_eq_integral (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) {a b c d : C(Configuration g l,ℂ)}
    (ha : InSlab L a) (hb : InSlab L b) (hc : InSlab L c) (hd : InSlab L d) :
    let μ := productLaw l ν
    let S := sheet μ (fill g l L)
    cycle μ (S a) (S b) (S c) (S d) = ∫ U, close L a b c d U ∂μ := by
  apply close_cycle _ _ _ (turn_law ν l L) _ (assemble_law ν h) (assemble_cont _ _ _)
  intro p q z
  let w : Eight (Configuration g l) := ((p,q),z)
  change (a (assemble L w) * conj (b (timeMirrorLinks (shifted g (opposite l L) (assemble L w))))) *
    (c (shifted g (opposite l L) (assemble L w)) * conj (d (timeMirrorLinks (assemble L w)))) = _
  rw [other_assemble h,ha _ _ (fits_assemble h w),hb _ _ (far_assemble h (otherHalf w)),
    hc _ _ (fits_assemble h (otherHalf w)),hd _ _ (far_assemble h w)]
  rfl

/-- Each spatial plaquette on a wall is split equally between the
two incident slabs. A temporal plaquette belongs to just one slab. -/
def share (L : ℕ) (i : Axis) (t : ℕ) : ℝ :=
  if i ≠ timeAxis ∧ (t = 0 ∨ t = L) then 1/2 else if t < L then 1 else 0

def fraction (L : ℕ) (p : Face l) := share L p.2.val.2 (height p.1)

theorem face_inside (h : l.val = 4*L) (p : Face l) (e : fraction L p ≠ 0) :
    boundary p ⊆ front l L ∪ walls l L := by
  rcases p with ⟨x,⟨⟨i,j⟩,hij⟩⟩
  change i < j at hij
  have hi := lower_spatial hij
  change share L j (height x) ≠ 0 at e
  by_cases z : j = timeAxis
  · subst j
    have a := height_step (l := l) (T := 2*L) (by omega) x
    have u : height x < L := by
      by_contra t
      simp [share,t] at e
    intro r hr
    simp only [boundary,mem_ofPred_eq] at hr
    rcases hr with rfl|rfl|rfl|rfl <;>
      simp only [spatial_closed _ _ hi,temporal_closed,time_spatial x hi] <;> omega
  have u : height x ≤ L := by
    by_contra t
    have v : ¬ height x < L := by omega
    have w : ¬ (height x = 0 ∨ height x = L) := by omega
    simp [share,v,w] at e
  intro r hr
  simp only [boundary,mem_ofPred_eq] at hr
  rcases hr with rfl|rfl|rfl|rfl <;>
    simp only [spatial_closed _ _ hi,spatial_closed _ _ z,time_spatial x hi,time_spatial x z] <;>
    exact u

def slabEnergy (L : ℕ) (U : Configuration g l) :=
  ∑ p, fraction L p * cost U p

theorem slabEnergy_local (h : l.val = 4*L) {U V : Configuration g l}
    (e : EqOn U V (front l L ∪ walls l L)) :
    slabEnergy L U = slabEnergy L V := by
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases z : fraction L p = 0
  · rw [z,zero_mul,zero_mul]
  rw [boundary_uses p (e.mono (face_inside h p z))]

def doubleShare (L : ℕ) (i : Axis) (t : ℕ) : ℝ :=
  if i = timeAxis then (if t < L ∨ 3*L ≤ t then 1 else 0)
  else if t = L ∨ t = 3*L then 1/2 else if t < L ∨ 3*L < t then 1 else 0

set_option maxHeartbeats 700000 in
theorem share_mirror (h : l.val = 4*L) (x : Site l) (i : Axis) :
    share L i (height x) + share L i (height (origin i x)) = doubleShare L i (height x) := by
  have p := quarter_pos h
  have v : height x < l.val := ZMod.val_lt _
  by_cases b : i = timeAxis
  · subst i
    rw [origin_height h]
    simp only [share,ne_eq,not_true_eq_false,false_and,ite_false,doubleShare,ite_true]
    split_ifs <;> first | omega | norm_num
  rw [show origin i x = timeMirror x from ite_eq_right b,mirror_height]
  simp only [share,b,ne_eq,not_false_eq_true,true_and,doubleShare,ite_false]
  split_ifs <;> first | omega | norm_num

set_option maxHeartbeats 700000 in
theorem share_opposite (h : l.val = 4*L) (x : Site l) (i : Axis) :
    doubleShare L i (height x) + doubleShare L i (height (x + opposite l L)) = 1 := by
  have p := quarter_pos h
  have v : height x < l.val := ZMod.val_lt _
  rw [opposite_height h]
  unfold doubleShare
  split_ifs <;> first | omega | norm_num

def doubleEnergy (L : ℕ) (U : Configuration g l) :=
  ∑ p : Face l, doubleShare L p.2.val.2 (height p.1) * cost U p

theorem face_flip (U : Configuration g l) (p : Face l) :
    cost (timeMirrorLinks U) (faces l p) = cost U p := by
  have t : faces l (faces l p) = p := Prod.ext (twice_origin _ _) rfl
  conv_rhs => rw [← t]
  exact congrArg (fun x : ℝ => 1-x) (reflected_trace U (faces l p).1 (faces l p).2.property)

theorem face_opposite (h : l.val = 4*L) (U : Configuration g l) (p : Face l) :
    cost (shifted g (opposite l L) U) (slideFace (opposite l L) p) = cost U p := by
  let b := opposite l L
  have a (i : Axis) : p.1 + b + Pi.single i 1 + b = p.1 + Pi.single i 1 := by
    rw [add_right_comm p.1 b,add_assoc,show b+b = 0 from opposite_twice h,add_zero]
  have k : p.1+b+b = p.1 := by rw [add_assoc,show b+b = 0 from opposite_twice h,add_zero]
  change cost (shifted g b U) (slideFace b p) = cost U p
  simp only [cost,plaquette,shifted,ContinuousMap.coe_mk,slide,slideFace,Equiv.coe_fn_mk,a,k]

theorem slab_double (h : l.val = 4*L) (U : Configuration g l) :
    slabEnergy L U + slabEnergy L (timeMirrorLinks U) = doubleEnergy L U := by
  unfold slabEnergy doubleEnergy
  rw [← (faces l).sum_comp (fun p => fraction L p * cost (timeMirrorLinks U) p),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [face_flip,← add_mul]
  exact congrArg (· * cost U p) (share_mirror h p.1 p.2.val.2)

theorem double_whole (h : l.val = 4*L) (U : Configuration g l) :
    doubleEnergy L U + doubleEnergy L (shifted g (opposite l L) U) = wilsonEnergy U := by
  unfold doubleEnergy
  rw [energy,← (slideFace (opposite l L)).sum_comp (fun p : Face l =>
    doubleShare L p.2.val.2 (height p.1) * cost (shifted g (opposite l L) U) p),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [face_opposite h,← add_mul]
  exact (congrArg (· * cost U p) (share_opposite h p.1 p.2.val.2)).trans (one_mul _)

theorem four_slabs (h : l.val = 4*L) (U : Configuration g l) :
    slabEnergy L U + slabEnergy L (timeMirrorLinks U) +
      (slabEnergy L (shifted g (opposite l L) U) + slabEnergy L (turn g l L U)) = wilsonEnergy U :=
  (congrArg₂ (· + ·) (slab_double h U) (slab_double h _)).trans (double_whole h U)

def dress (L : ℕ) (β : ℝ) (f : C(Configuration g l,ℂ)) : C(Configuration g l,ℂ) :=
  ⟨fun U => (Real.exp (-β * slabEnergy L U) : ℂ) * f U,by
    have e : Continuous (fun U : Configuration g l => slabEnergy L U) := by
      apply continuous_finsetSum
      intro p _
      have a : Continuous (fun U : Configuration g l => cost U p) :=
        continuous_const.sub ((WilsonPublicCheck.colour g).cont_trace.comp
          (by unfold plaquette; fun_prop))
      exact continuous_const.mul a
    fun_prop⟩

theorem InSlab.dress (h : l.val = 4*L) (β : ℝ) {f : C(Configuration g l,ℂ)} (a : InSlab L f) :
    InSlab L (Mirror.dress L β f) := by
  intro U V e
  simp only [Mirror.dress,ContinuousMap.coe_mk,slabEnergy_local h e,a U V e]

theorem dress_one (h : l.val = 4*L) (g : GaugeGroup) (β : ℝ) :
    InSlab L (dress L β (1 : C(Configuration g l,ℂ))) :=
  InSlab.dress h β (fun _ _ _ => rfl)

theorem dress_close (h : l.val = 4*L) (β : ℝ) (a b c d : C(Configuration g l,ℂ))
    (U : Configuration g l) :
    close L (dress L β a) (dress L β b) (dress L β c) (dress L β d) U =
      (density (action g l β) U : ℂ) * close L a b c d U := by
  rw [weight,← four_slabs h U]
  simp only [close,dress,ContinuousMap.coe_mk,map_mul,Complex.conj_ofReal,mul_add,Real.exp_add,
    Complex.ofReal_mul]
  change _ = _
  unfold reversal
  simp only [ContinuousMap.coe_mk]
  ring

def partition (l : ℕ+) (ν : Measure g.image) (β : ℝ) : ℝ :=
  ∫ U, density (action g l β) U ∂productLaw l ν

theorem partition_positive (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ) :
    0 < partition l ν β :=
  partition_pos _ _ (density_pos _)

theorem complex_tilt (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)
    (f : C(Configuration g l,ℂ)) :
    (∫ x, f x ∂wilsonLaw g l β ν) =
      (∫ x, (density (action g l β) x : ℂ) * f x ∂productLaw l ν) / (partition l ν β : ℂ) := by
  let μ := productLaw l ν
  let W := density (action g l β)
  let Z := partition l ν β
  have a (x) : 0 ≤ W x / Z := div_nonneg (density_pos _ x).le (partition_positive l ν β).le
  have m : Measurable (fun x => ENNReal.ofReal (W x / Z)) :=
    (W.continuous.div_const Z).measurable.ennreal_ofReal
  rw [law_eq]
  change (∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (W x/Z)))) =
    (∫ x, (W x : ℂ)*f x ∂μ) / (Z:ℂ)
  rw [integral_withDensity_eq_integral_toReal_smul m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a _),Complex.real_smul,Complex.ofReal_div,
    div_mul_eq_mul_div,integral_div]

def arc (ν : Measure g.image) [IsProbabilityMeasure ν] (L : ℕ) (β : ℝ)
    (f : C(Configuration g l,ℂ)) : Sheet (Configuration g l) :=
  sheet (productLaw l ν) (fill g l L) (dress L β f)

theorem arc_closed (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {a b c d : C(Configuration g l,ℂ)}
    (ha : InSlab L a) (hb : InSlab L b) (hc : InSlab L c) (hd : InSlab L d) :
    let A := arc ν L β
    cycle (productLaw l ν) (A a) (A b) (A c) (A d) / (partition l ν β : ℂ) =
      ∫ U, close L a b c d U ∂wilsonLaw g l β ν := by
  have r := cycle_eq_integral ν h (ha.dress h β) (hb.dress h β) (hc.dress h β) (hd.dress h β)
  simp only [dress_close h] at r
  rw [complex_tilt,← r]
  rfl

theorem inSlab_one (g : GaugeGroup) (l : ℕ+) (L : ℕ) :
    InSlab L (1 : C(Configuration g l,ℂ)) := fun _ _ _ => rfl

theorem partition_eq (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) :
    fourth (productLaw l ν) (arc (l := l) ν L β 1) = partition l ν β := by
  have t := dress_one h g β
  have r := cycle_eq_integral ν h t t t t
  have e : ∀ U : Configuration g l, close L 1 1 1 1 U = 1 := by
    intro U
    simp [close]
  dsimp only at r
  rw [cycle_self] at r
  simp only [dress_close h,e,mul_one] at r
  apply Complex.ofReal_injective
  exact r.trans (integral_ofReal (𝕜 := ℂ) (f := fun U => density (action g l β) U))

def doublePartition (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν] (L : ℕ) (β : ℝ) :=
  let a := arc (l := l) ν L β 1
  fourth (productLaw l ν) (glue (productLaw l ν) a a)

/-- This quantity involves the bare Wilson action only, with no field insertions. -/
def shortfall (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν] (L : ℕ) (β : ℝ) :=
  1 - doublePartition l ν L β / (partition l ν β)^2

theorem shortfall_eq (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) :
    shortfall l ν L β = deficit (productLaw l ν) (arc (l := l) ν L β 1) := by
  rw [deficit,partition_eq ν h]
  rfl

theorem shortfall_bounds (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) :
    shortfall l ν L β ∈ Icc (0:ℝ) 1 := by
  rw [shortfall_eq ν h]
  exact ⟨deficit_nonneg _ _ (by rw [partition_eq ν h]; exact partition_positive l ν β),deficit_le_one _ _⟩

/-- Normalized fourth moment of a slab insertion, evaluated on the original torus. -/
def copies (ν : Measure g.image) (L : ℕ) (β : ℝ) (f : C(Configuration g l,ℂ)) : ℝ :=
  (∫ U, close L f f f f U ∂wilsonLaw g l β ν).re

theorem copies_eq (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {f : C(Configuration g l,ℂ)} (a : InSlab L f) :
    copies ν L β f = fourth (productLaw l ν) (arc ν L β f) / partition l ν β := by
  have r := arc_closed ν h β a a a a
  dsimp only at r
  rw [copies,← r,cycle_self,← Complex.ofReal_div,Complex.ofReal_re]

theorem copies_nonneg (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {f : C(Configuration g l,ℂ)} (a : InSlab L f) :
    0 ≤ copies ν L β f := by
  rw [copies_eq ν h β a]
  exact div_nonneg (fourth_nonneg _ _) (partition_positive _ _ _).le

/-- Control the correlation of two insertions on opposite slabs using only
normalized moments on one period and the scalar partition shortfall. -/
theorem opposite_bound (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {f j : C(Configuration g l,ℂ)}
    (a : InSlab L f) (b : InSlab L j)
    (e : (∫ U, f U ∂wilsonLaw g l β ν) = 0) :
    ‖∫ U, f U * j (shifted g (opposite l L) U) ∂wilsonLaw g l β ν‖ ^ 4 ≤
      128 * copies ν L β f * copies ν L β j * shortfall l ν L β := by
  have o := inSlab_one g l L
  have p : 0 < fourth (productLaw l ν) (arc (l := l) ν L β 1) := by
    rw [partition_eq ν h]
    exact partition_positive _ _ _
  have q := connected (productLaw l ν) (arc (l := l) ν L β 1) (arc ν L β f) (arc ν L β j) p
  have r := arc_closed ν h β a o b o
  have s := arc_closed ν h β a o o o
  dsimp only at r s
  rw [partition_eq ν h,r,s] at q
  simp only [close,ContinuousMap.coe_mk,one_apply,map_one,mul_one,one_mul,
    e,zero_mul,sub_zero] at q
  rw [copies_eq ν h β a,copies_eq ν h β b,shortfall_eq ν h]
  exact q

end Mirror

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.assemble_law
#print axioms WilsonPublicCheck.Mirror.cycle_eq_integral
#print axioms WilsonPublicCheck.Mirror.four_slabs
#print axioms WilsonPublicCheck.Mirror.partition_eq
#print axioms WilsonPublicCheck.Mirror.shortfall_bounds
#print axioms WilsonPublicCheck.Mirror.opposite_bound
