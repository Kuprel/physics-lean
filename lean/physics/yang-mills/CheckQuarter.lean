import CheckSlabs

/-!
# Four separated copies on the same periodic lattice

A slab insertion and its reflection give a composite test at one
end of the slab. Translate the test pair and use site reflection
positivity at every step. The resulting convexity bounds the fourth
moment by an ordinary expectation at a fixed physical separation.

The same argument permits arbitrary offsets between reflection planes
and the middle of a slab. This avoids any extra divisibility condition
on the physical period or the inverse mesh.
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

theorem InSlab.sub {a b : C(Configuration g l,ℂ)} (h : InSlab L a) (k : InSlab L b) :
    InSlab L (a-b) := by
  intro U V e
  exact congrArg₂ (· - ·) (h _ _ e) (k _ _ e)

theorem InSlab.mono {s : ℕ} {a : C(Configuration g l,ℂ)} (h : InSlab s a) (k : s ≤ L) :
    InSlab L a := by
  intro U V e
  refine h _ _ (e.mono ?_)
  rintro ⟨x,i⟩
  by_cases b : i = timeAxis
  · subst i
    simp only [temporal_closed]
    omega
  simp only [spatial_closed _ _ b]
  omega

theorem arc_sub (ν : Measure g.image) [IsProbabilityMeasure ν] (L : ℕ) (β : ℝ)
    (a b : C(Configuration g l,ℂ)) :
    arc ν L β (a-b) = arc ν L β a - arc ν L β b := by
  have e : dress L β (a-b) = dress L β a - dress L β b := by
    apply ContinuousMap.ext
    intro U
    simp only [dress,ContinuousMap.coe_mk,sub_apply,mul_sub]
  rw [arc,arc,arc,e,sheet_sub]

theorem copies_sub (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {a b : C(Configuration g l,ℂ)}
    (s : InSlab L a) (t : InSlab L b) :
    copies ν L β (a-b) ≤ 8 * (copies ν L β a + copies ν L β b) := by
  rw [copies_eq ν h β (s.sub t),copies_eq ν h β s,copies_eq ν h β t,arc_sub,
    ← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (fourth_bound_sub _ _ _) (partition_positive _ _ _).le

def jump (l : ℕ+) (s : ℕ) : Site l := Pi.single timeAxis (s : ZMod l.val)

def advance (g : GaugeGroup) (l : ℕ+) (s : ℕ) := shifted g (jump l s)

theorem jump_add (l : ℕ+) (s t : ℕ) : jump l (s+t) = jump l s + jump l t := by
  funext i
  by_cases h : i = timeAxis <;> simp [jump,h,Pi.single_eq_of_ne]

theorem advance_add (s t : ℕ) (U : Configuration g l) :
    advance g l s (advance g l t U) = advance g l (s+t) U := by
  funext e
  change U (e.1 + jump l s + jump l t,e.2) = U (e.1 + jump l (s+t),e.2)
  rw [jump_add,add_assoc]

theorem advance_zero (U : Configuration g l) : advance g l 0 U = U := by
  funext e
  change U (e.1 + jump l 0,e.2) = U e
  rw [show jump l 0 = 0 by simp [jump],add_zero]

theorem advance_full (h : l.val = 4*L) (U : Configuration g l) : advance g l (4*L) U = U := by
  funext e
  change U (e.1 + jump l (4*L),e.2) = U e
  have e : jump l (4*L) = 0 := by rw [← h,jump,ZMod.natCast_self]; simp
  rw [e,add_zero]

theorem advance_mirror (s : ℕ) (U : Configuration g l) :
    advance g l s (timeMirrorLinks (advance g l s U)) = timeMirrorLinks U := by
  let d := jump l s
  have e (x : Site l) : timeMirror (x+d) = timeMirror x - d := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [timeMirror,Pi.add_apply,Pi.sub_apply,ite_true,sub_eq_add_neg,neg_add_rev,add_comm]
    · simp [timeMirror,hi,d,jump,Pi.single_eq_of_ne hi]
  have j (x : Site l) (i : Axis) :
      timeMirror (x+d) - Pi.single i 1 + d = timeMirror x - Pi.single i 1 := by
    rw [e]; abel
  funext t
  change timeMirrorLinks (shifted g d U) (t.1+d,t.2) = _
  simp only [timeMirrorLinks,shifted,ContinuousMap.coe_mk,slide,Equiv.coe_fn_mk,j,
    show ∀ x, timeMirror (x+d) + d = timeMirror x from fun x => by rw [e,sub_add_cancel]]

def later (s : ℕ) (f : C(Configuration g l,ℂ)) : C(Configuration g l,ℂ) :=
  f.comp (advance g l s)

theorem advance_height {t : ℕ} {x : Site l} (a : height x + t < l.val) :
    height (x + jump l t) = height x + t := by
  have b : (jump l t timeAxis).val = t := by
    simp only [jump,Pi.single_eq_same]
    exact ZMod.val_natCast_of_lt (by omega)
  unfold height at a ⊢
  rw [Pi.add_apply,ZMod.val_add_of_lt (by rw [b]; omega),b]

theorem advance_back_height {x : Site l} {i : Axis} {t : ℕ} (h : l.val = 4*L)
    (ht : t < l.val) (e : (x,i) ∈ front l t ∪ walls l t) :
    height (origin i x + jump l t) =
      if i = timeAxis then t - 1 - height x else t - height x := by
  have b : (jump l t timeAxis).val = t := by
    simp only [jump,Pi.single_eq_same]
    exact ZMod.val_natCast_of_lt ht
  by_cases z : i = timeAxis
  · subst i
    have a := (temporal_closed _ _).mp e
    have r := origin_height h x
    unfold height at r a ⊢
    rw [ite_eq_left rfl,Pi.add_apply,ZMod.val_add_of_le (by rw [b]; omega),b]
    omega
  rw [ite_eq_right z,show origin i x = timeMirror x from ite_eq_right z]
  have a := (spatial_closed _ _ z).mp e
  by_cases w : height x = 0
  · rw [advance_height (by rw [mirror_height,w]; simp [ht]),mirror_height,w]
    simp
  have r := mirror_height x
  rw [ite_eq_right w] at r
  unfold height at r a w ⊢
  rw [Pi.add_apply,ZMod.val_add_of_le (by rw [b]; omega),b]
  omega

def reversedArc (L : ℕ) (a : C(Configuration g l,ℂ)) : C(Configuration g l,ℂ) :=
  ⟨fun U => conj (a (reversal g l (advance g l L U))),by fun_prop⟩

theorem InSlab.reversed (h : l.val = 4*L) {a : C(Configuration g l,ℂ)} (u : InSlab L a) :
    InSlab L (reversedArc L a) := by
  intro U V e
  have t := quarter_pos h
  apply congrArg (starRingEnd ℂ)
  apply u
  rintro ⟨x,i⟩ hx
  have j : (origin i x + jump l L,i) ∈ front l L ∪ walls l L := by
    have m := advance_back_height h (show L < l.val by omega) hx
    by_cases v : i = timeAxis
    · subst i
      rw [temporal_closed,m,ite_eq_left rfl]
      omega
    rw [spatial_closed _ _ v,m,ite_eq_right v]
    omega
  change timeMirrorLinks (advance g l L U) (x,i) = timeMirrorLinks (advance g l L V) (x,i)
  have w : advance g l L U (bonds l (x,i)) = advance g l L V (bonds l (x,i)) := e j
  rw [mirror_link,mirror_link,w]

theorem wilson_integral_advance (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (s : ℕ) {a : Configuration g l → ℂ} (c : Continuous a) :
    (∫ U, a (advance g l s U) ∂wilsonLaw g l β ν) =
      ∫ U, a U ∂wilsonLaw g l β ν := by
  have m := shift_law ν (jump l s) β
  have e := integral_map (μ := wilsonLaw g l β ν) m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at e
  exact e.symm

theorem advance_complement (h : l.val = 4*L) {s t : ℕ} (e : s+t = 4*L)
    (U : Configuration g l) :
    advance g l s (timeMirrorLinks U) = timeMirrorLinks (advance g l t U) := by
  rw [← advance_mirror t U,advance_add,e,advance_full h]

theorem advance_half (h : l.val = 4*L) (U : Configuration g l) :
    advance g l (2*L) (timeMirrorLinks U) = timeMirrorLinks (advance g l (2*L) U) :=
  advance_complement h (by omega) U

theorem reverse_close (h : l.val = 4*L) (a : C(Configuration g l,ℂ)) (U : Configuration g l) :
    let b := reversedArc L a
    close L b b b b (advance g l L U) = close L a a a a U := by
  let b := reversedArc L a
  have k (V : Configuration g l) :
      b (advance g l L V) = conj (a (timeMirrorLinks (advance g l (2*L) V))) := by
    change conj (a (timeMirrorLinks (advance g l L (advance g l L V)))) = _
    rw [advance_add,two_mul]
  have r (V : Configuration g l) : b (timeMirrorLinks (advance g l L V)) = conj (a V) := by
    change conj (a (timeMirrorLinks (advance g l L (timeMirrorLinks (advance g l L V))))) = _
    rw [advance_mirror,twice_links]
  let A := advance g l (2*L)
  have u : A (advance g l L U) = advance g l L (A U) := by
    unfold A
    rw [advance_add,advance_add,add_comm (2*L) L]
  have t : advance g l (2*L) (A U) = U := by
    unfold A
    rw [advance_add,show 2*L + 2*L = 4*L by omega,advance_full h]
  change (b (advance g l L U) * conj (b (timeMirrorLinks (A (advance g l L U))))) *
    (b (A (advance g l L U)) * conj (b (timeMirrorLinks (advance g l L U)))) =
    (a U * conj (a (timeMirrorLinks (A U)))) * (a (A U) * conj (a (timeMirrorLinks U)))
  rw [u,k,k,r,r,t,starRingEnd_self_apply,starRingEnd_self_apply]
  change (conj (a (timeMirrorLinks (A U))) * a (A U)) * _ = _
  ring

theorem copies_reverse (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) (a : C(Configuration g l,ℂ)) :
    copies ν L β (reversedArc L a) = copies ν L β a := by
  let b := reversedArc L a
  have e := wilson_integral_advance ν β L (close L b b b b).continuous
  simp only [b,reverse_close h] at e
  exact congrArg Complex.re e.symm

/-- Reflect a word across the wall at time zero, keeping both copies. -/
def matched (a : C(Configuration g l,ℂ)) : C(Configuration g l,ℂ) :=
  ⟨fun U => a U * conj (a (reversal g l U)),by fun_prop⟩

theorem matched_mirror (a : C(Configuration g l,ℂ)) (U : Configuration g l) :
    conj (matched a (timeMirrorLinks U)) = matched a U := by
  change conj (a (timeMirrorLinks U) * conj (a (timeMirrorLinks (timeMirrorLinks U)))) =
    a U * conj (a (timeMirrorLinks U))
  rw [twice_links,map_mul,starRingEnd_self_apply,mul_comm]

theorem close_matched (L : ℕ) (a : C(Configuration g l,ℂ)) (U : Configuration g l) :
    close L a a a a U = matched a U * matched a (advance g l (2*L) U) := by
  change (a U * conj (a (timeMirrorLinks (advance g l (2*L) U)))) *
    (a (advance g l (2*L) U) * conj (a (timeMirrorLinks U))) =
    (a U * conj (a (timeMirrorLinks U))) * (a (advance g l (2*L) U) *
      conj (a (timeMirrorLinks (advance g l (2*L) U))))
  ring

def placePair (a : C(Configuration g l,ℂ)) (s : ℕ) : C(Configuration g l,ℂ) :=
  (matched a).comp (advance g l s)

def together (ν : Measure g.image) (β : ℝ) (a : C(Configuration g l,ℂ)) (r : ℕ) : ℝ :=
  (∫ U, matched a U * matched a (advance g l r U) ∂wilsonLaw g l β ν).re

theorem copies_value (ν : Measure g.image) (β : ℝ) (a : C(Configuration g l,ℂ)) (L : ℕ) :
    copies ν L β a = together ν β a (2*L) := by
  simp only [copies,together,close_matched]

theorem paired_reading (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (a : C(Configuration g l,ℂ)) (s t : ℕ) :
    WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) (placePair a s) (placePair a t) =
      together ν β a (s+t) := by
  let f := fun U => conj (matched a (advance g l s (reversal g l U))) * matched a (advance g l t U)
  have r := wilson_integral_advance ν β s (a := f) (by unfold f; fun_prop)
  have u (U : Configuration g l) :
      f (advance g l s U) = matched a U * matched a (advance g l (s+t) U) := by
    change conj (matched a (advance g l s (timeMirrorLinks (advance g l s U)))) *
      matched a (advance g l t (advance g l s U)) = _
    rw [advance_mirror,matched_mirror,advance_add,add_comm t s]
  simp only [u] at r
  exact congrArg Complex.re r.symm

theorem interchange (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (a : C(Configuration g l,ℂ)) (h : l.val = 4*L)
    {r t : ℕ} (e : r+t = 4*L) :
    together ν β a r = together ν β a t := by
  have u := wilson_integral_advance ν β t
    (a := fun U => matched a U * matched a (advance g l r U)) (by fun_prop)
  simp only [advance_add,e,advance_full h] at u
  have k (U : Configuration g l) :
      matched a (advance g l t U) * matched a U = matched a U * matched a (advance g l t U) :=
    mul_comm _ _
  simp only [k] at u
  exact congrArg Complex.re u.symm

theorem matched_inside (h : l.val = 4*L) {s t : ℕ} (u : s ≤ t) (v : t+s ≤ 2*L)
    {a : C(Configuration g l,ℂ)} (f : InSlab s a) :
    InSlab (2*L) (placePair a t) := by
  have p := quarter_pos h
  intro U V e
  have j : a (advance g l t U) = a (advance g l t V) := by
    apply f
    rintro ⟨x,i⟩ hx
    change U (x + jump l t,i) = V (x + jump l t,i)
    apply e
    by_cases z : i = timeAxis
    · subst i
      have b := (temporal_closed _ _).mp hx
      rw [temporal_closed,advance_height (by omega)]
      omega
    have b := (spatial_closed _ _ z).mp hx
    rw [spatial_closed _ _ z,advance_height (by omega)]
    omega
  have k : a (timeMirrorLinks (advance g l t U)) = a (timeMirrorLinks (advance g l t V)) := by
    apply f
    rintro ⟨x,i⟩ hx
    have b := advance_back_height h (show t < l.val by omega)
      (x := x) (i := i) (by
        by_cases z : i = timeAxis
        · subst i
          exact (temporal_closed _ _).mpr (((temporal_closed _ _).mp hx).trans_le u)
        exact (spatial_closed _ _ z).mpr (((spatial_closed _ _ z).mp hx).trans u))
    have r : (origin i x + jump l t,i) ∈ front l (2*L) ∪ walls l (2*L) := by
      by_cases z : i = timeAxis
      · subst i
        rw [temporal_closed,b,ite_eq_left rfl]
        omega
      rw [spatial_closed _ _ z,b,ite_eq_right z]
      omega
    have y : advance g l t U (bonds l (x,i)) = advance g l t V (bonds l (x,i)) := e r
    rw [mirror_link,mirror_link,y]
  exact congrArg₂ (· * ·) j (congrArg (starRingEnd ℂ) k)

section
open WilsonHankel

/-- The largest separation on the time circle is controlled by any
shorter separation which still keeps the two pairs disjoint. -/
theorem copies_bound (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {a : C(Configuration g l,ℂ)} {s : ℕ}
    (u : s ≤ L) (f : InSlab s a) :
    copies ν L β a ≤ together ν β a (2*s) := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  let K := WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l)
  let x := fun i : ℕ => placePair a (s+i)
  let n := 2*L-2*s
  have w (i : ℕ) (hi : i ≤ n) : InSlab (2*L) (x i) :=
    matched_inside h (Nat.le_add_right _ _) (by unfold n at hi; omega) f
  have t (i j : ℕ) : K (x (i+1)) (x j) = K (x i) (x (j+1)) := by
    unfold K x
    rw [paired_reading,paired_reading,show s+(i+1)+(s+j) = s+i+(s+(j+1)) by omega]
  have q : DiscreteConvex (diagonalAt K x) n := by
    apply diagonal_convex t
    intro i hi
    unfold K
    rw [WilsonPairing.test_eq,zero_smul,sub_zero]
    exact reflection_positive ν β (l := l) (T := 2*L) (by omega) _ ((w _ hi).sub (w i (by omega)))
  have d (i : ℕ) : diagonalAt K x i = together ν β a (s+i+(s+i)) :=
    paired_reading _ _ _ _ _
  have m : diagonalAt K x 0 ≤ together ν β a (2*s) := by
    rw [d,show s+0+(s+0) = 2*s by omega]
  have r : diagonalAt K x n ≤ together ν β a (2*s) := by
    rw [d,interchange ν β a h (t := 2*s) (by unfold n; omega)]
  have b := q.bound m r (i := L-s) (by unfold n; omega)
  rw [d,show s+(L-s)+(s+(L-s)) = 2*L by omega] at b
  rwa [copies_value]

end

theorem opposite_pair (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {j r : ℕ} (e : L+r = 2*j) (u : j ≤ L)
    (a : C(Configuration g l,ℂ)) :
    WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) (later j a) (later j a) =
    (∫ U, a U * reversedArc L (later r a) (shifted g (opposite l L) U)
      ∂wilsonLaw g l β ν).re := by
  let f (U : Configuration g l) := a U * reversedArc L (later r a) (advance g l (2*L) U)
  have i := wilson_integral_advance ν β j (a := f) (by unfold f; fun_prop)
  have z (U : Configuration g l) :
      f (advance g l j U) = conj (a (advance g l j (timeMirrorLinks U))) * a (advance g l j U) := by
    change a (advance g l j U) *
      conj (a (advance g l r (timeMirrorLinks (advance g l L
        (advance g l (2*L) (advance g l j U)))))) = _
    rw [advance_add,advance_add,← advance_complement h (s := L-j) (by omega),
      advance_add,show r+(L-j) = j by omega,mul_comm]
  simp only [z] at i
  exact congrArg Complex.re i

/-- A geometrical bound at a separation within a bounded distance
of a quarter period. The offset r allows arbitrary integer periods
divisible by four. -/
theorem finite_fourth (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (h : l.val = 4*L) (β : ℝ) {j r : ℕ} (e : L+r = 2*j) (u : j ≤ L)
    {a : C(Configuration g l,ℂ)} (f : InSlab L a) (b : InSlab L (later r a))
    (z : (∫ U, a U ∂wilsonLaw g l β ν) = 0) :
    (WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) (later j a) (later j a))^4 ≤
      128 * copies ν L β a * copies ν L β (later r a) * shortfall l ν L β := by
  rw [opposite_pair ν h β e u]
  have w := opposite_bound ν h β f (b.reversed h) z
  rw [copies_reverse ν h] at w
  have k (x : ℂ) : x.re ^ 4 ≤ ‖x‖ ^ 4 := by
    rw [← abs_of_nonneg (show 0 ≤ x.re ^ 4 by positivity),abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm x) _
  exact (k _).trans w

end Mirror

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.copies_sub
#print axioms WilsonPublicCheck.Mirror.copies_reverse
#print axioms WilsonPublicCheck.Mirror.copies_bound
#print axioms WilsonPublicCheck.Mirror.finite_fourth
