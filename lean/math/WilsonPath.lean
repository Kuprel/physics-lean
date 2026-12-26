import math.WilsonGluing
import math.WilsonChain

/-!
# Joining transfer kernels with insertions

The inputs are two rows of independent samples from a compact
group. One holds spatial states and the other auxiliary links.
Fix both endpoints of an interval. Include any continuous insertion
depending on these rows. Integrating the common endpoint of two
consecutive intervals gives the kernel on the union whenever the
insertion factors across the joint.

With a constant insertion the kernel is the corresponding power
of the one-step transfer kernel.
-/

set_option autoImplicit false

namespace Theory.WilsonPath
open WilsonChain WilsonPurity Set MeasureTheory ComplexConjugate
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {l : ℕ+}

abbrev Rows (X : Type) (l : ℕ+) := (Fin l.val → X) × (Fin l.val → X)

abbrev bothLaw (μ : Measure X) (l : ℕ+) :=
  (law μ l.val).prod (law μ l.val)

def index (l : ℕ+) (k : ℕ) : Fin l.val := ⟨k%l.val,Nat.mod_lt _ l.pos⟩

theorem index_val (i : Fin l.val) : index l i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem index_eq {k : ℕ} (e : k < l.val) : (index l k).val = k := Nat.mod_eq_of_lt e

/-- A row with its two boundary sites supplied externally. -/
def fixEnds (a : ℕ) (x y : X) (F : Fin l.val → X) (k : Fin l.val) :=
  if k.val = 0 then x else if k.val = a then y else F k

/-- A shared boundary and two independent interiors. -/
abbrev Joint (X : Type) (l : ℕ+) := X × Rows X l × Rows X l

def splice (a : ℕ) (p : Joint X l) : Rows X l :=
  (fun k => if k.val < a then p.2.1.1 k else if k.val = a then p.1
    else p.2.2.1 (index l (k.val-a)),
   fun k => if k.val < a then p.2.1.2 k else p.2.2.2 (index l (k.val-a)))

theorem splice_cont (a : ℕ) : Continuous (splice (X := X) (l := l) a) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro k
    by_cases b : k.val < a <;> by_cases e : k.val = a <;>
      simp only [b,e,lt_self_iff_false,ite_true,ite_false] <;> fun_prop
  · apply continuous_pi
    intro k
    by_cases b : k.val < a <;> simp only [b,ite_true,ite_false] <;> fun_prop

theorem splice_onto {a : ℕ} (h : a < l.val) :
    Function.Surjective (splice (X := X) (l := l) a) := by
  rintro ⟨F,W⟩
  refine ⟨(F (index l a),(F,W),(fun k => F (index l (k.val+a)),fun k => W (index l (k.val+a)))),?_⟩
  have b (k : Fin l.val) (e : ¬ k.val < a) :
      index l ((index l (k.val-a)).val+a) = k := by
    rw [index_eq (show k.val-a < l.val by omega),Nat.sub_add_cancel (le_of_not_gt e),index_val]
  apply Prod.ext <;> funext k <;> simp only [splice]
  · split
    · rfl
    next t =>
      split
      next e => rw [← e,index_val]
      next => rw [b k t]
  split
  · rfl
  next t => rw [b k t]

section
section
variable [Group X] [IsTopologicalGroup X] [μ.IsHaarMeasure]

def spliceHom (X : Type) [Group X] (l : ℕ+) (a : ℕ) : Joint X l →* Rows X l where
  toFun := splice a
  map_one' := by
    apply Prod.ext <;> funext k <;> simp only [splice] <;> split_ifs <;> rfl
  map_mul' := by
    intro p q
    apply Prod.ext <;> funext k <;> simp only [splice,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply] <;>
      split_ifs <;> rfl

theorem splice_law {a : ℕ} (h : a < l.val) :
    MeasurePreserving (splice a)
      (μ.prod ((bothLaw μ l).prod (bothLaw μ l))) (bothLaw μ l) := by
  have i : (law μ l.val).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have t : (bothLaw μ l).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have u : ((bothLaw μ l).prod (bothLaw μ l)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have v : (μ.prod ((bothLaw μ l).prod (bothLaw μ l))).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  exact MonoidHom.measurePreserving (f := spliceHom X l a) (splice_cont a) (splice_onto h)
    (by rw [measure_univ,measure_univ])

end

abbrev Weight (X : Type) [TopologicalSpace X] (l : ℕ+) := C((X × X) × Rows X l,ℂ)

def average (w : Weight X l) : Sheet X :=
  ⟨fun p => ∫ z, w (p,z) ∂bothLaw μ l,
    WilsonGluing.avg (bothLaw μ l) (f := fun p z => w (p,z)) w.continuous⟩

theorem average_apply (w : Weight X l) (p : X × X) :
    average μ w p = ∫ z, w (p,z) ∂bothLaw μ l := rfl

theorem average_sub (w v : Weight X l) :
    average μ (w-v) = average μ w - average μ v := by
  apply ContinuousMap.ext
  intro p
  simp only [average_apply,sub_apply]
  exact integral_sub (WilsonGluing.compact_int (show Continuous (fun z => w (p,z)) by fun_prop))
    (WilsonGluing.compact_int (show Continuous (fun z => v (p,z)) by fun_prop))

end

theorem concatenate [Group X] [IsTopologicalGroup X] [μ.IsHaarMeasure] {a : ℕ} (h : a < l.val)
    (u v w : Weight X l)
    (e : ∀ (x y z : X) (p q : Rows X l),
      w ((x,y),splice a (z,p,q)) = u ((x,z),p) * v ((z,y),q)) :
    product μ (average μ u) (average μ v) = average μ w := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  let δ := bothLaw μ l
  let c : Rows X l → ℂ := fun r => w ((x,y),r)
  have i : Continuous c := by unfold c; fun_prop
  have m := splice_law μ h
  have r := integral_map (μ := μ.prod (δ.prod δ)) m.measurable.aemeasurable i.aestronglyMeasurable
  rw [m.map_eq] at r
  rw [product_apply,average_apply]
  refine Eq.trans ?_ r.symm
  refine Eq.trans ?_ (integral_prod (μ := μ) (ν := δ.prod δ) _
    (WilsonGluing.compact_int (i.comp (splice_cont a)))).symm
  apply integral_congr_ae
  filter_upwards with z
  rw [average_apply,average_apply,← integral_prod_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => (e x y z t.1 t.2).symm)

section
def pinned (a : ℕ) (x y : X) (p : Rows X l) : Rows X l :=
  (fixEnds (l := l) a x y p.1,p.2)

theorem pinned_cont (a : ℕ) :
    Continuous (fun v : (X × X) × Rows X l => pinned a v.1.1 v.1.2 v.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro k
    by_cases d : k.val = 0
    · simp only [pinned,fixEnds,ite_eq_left d]; fun_prop
    by_cases b : k.val = a
    · simp only [pinned,fixEnds,ite_eq_right d,ite_eq_left b]; fun_prop
    simp only [pinned,fixEnds,ite_eq_right d,ite_eq_right b]
    fun_prop
  exact continuous_snd.comp continuous_snd

variable {a b k : ℕ}

theorem first_space (h : a+b < l.val) (t : 0 < b) (x y z : X) (p q : Rows X l)
    (e : k ≤ a) :
    (pinned (a+b) x y (splice a (z,p,q))).1 (index l k) = (pinned a x z p).1 (index l k) := by
  have u : k ≠ a+b := by omega
  simp only [pinned,fixEnds,splice,index_eq (show k < l.val by omega),ite_eq_right u]
  split_ifs <;> first | omega | rfl

theorem second_space (h : a+b < l.val) (t : 0 < a) (u : 0 < b) (x y z : X) (p q : Rows X l)
    (e : k ≤ b) :
    (pinned (a+b) x y (splice a (z,p,q))).1 (index l (a+k)) = (pinned b z y q).1 (index l k) := by
  simp only [pinned,fixEnds,splice,index_eq (show a+k < l.val by omega),
    index_eq (show k < l.val by omega),Nat.add_sub_cancel_left]
  split_ifs <;> first | omega | rfl

theorem first_link (h : a+b < l.val) (z : X) (p q : Rows X l) (e : k < a) :
    (splice a (z,p,q)).2 (index l k) = p.2 (index l k) := by
  simp only [splice,index_eq (show k < l.val by omega),ite_eq_left e]

theorem second_link (h : a+b < l.val) (z : X) (p q : Rows X l) (e : k < b) :
    (splice a (z,p,q)).2 (index l (a+k)) = q.2 (index l k) := by
  simp only [splice,index_eq (show a+k < l.val by omega),ite_eq_right (show ¬ a+k < a by omega),
    Nat.add_sub_cancel_left]

end

def stepPrice (c : X → X → X → ℝ) (p : Rows X l) (k : ℕ) : ℝ :=
  c (p.1 (index l k)) (p.1 (index l (k+1))) (p.2 (index l k))

def bill (c : X → X → X → ℝ) (a : ℕ) (p : Rows X l) :=
  ∑ k ∈ Finset.range a, stepPrice c p k

def ContinuousPrice (c : X → X → X → ℝ) :=
  Continuous (fun p : X × X × X => c p.1 p.2.1 p.2.2)

theorem bill_cont {c : X → X → X → ℝ} (e : ContinuousPrice c) (a : ℕ) :
    Continuous (bill (l := l) c a) := by
  unfold bill
  apply continuous_finsetSum
  intro k _
  exact Continuous.comp e (show Continuous (fun p : Rows X l =>
    (p.1 (index l k),p.1 (index l (k+1)),p.2 (index l k))) by fun_prop)

theorem bill_add {a b : ℕ} (h : a+b < l.val) (t : 0 < a) (u : 0 < b)
    (c : X → X → X → ℝ) (x y z : X) (p q : Rows X l) :
    bill c (a+b) (pinned (a+b) x y (splice a (z,p,q))) =
      bill c a (pinned a x z p) + bill c b (pinned b z y q) := by
  unfold bill
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have e := Finset.mem_range.mp hk
    rw [stepPrice,stepPrice,first_space h u x y z p q e.le,
      first_space h u x y z p q (show k+1 ≤ a from e)]
    exact congrArg _ (first_link h z p q e)
  apply Finset.sum_congr rfl
  intro k hk
  have e := Finset.mem_range.mp hk
  rw [stepPrice,stepPrice,Nat.add_assoc,second_space h t u x y z p q e.le,
    second_space h t u x y z p q (show k+1 ≤ b from e)]
  exact congrArg _ (second_link h z p q e)

section
variable {c : X → X → X → ℝ}

def weighted (e : ContinuousPrice c) (β : ℝ) (a : ℕ) (f : C(Rows X l,ℂ)) : Weight X l :=
  ⟨fun p => (Real.exp (-β * bill c a (pinned a p.1.1 p.1.2 p.2)) : ℂ) *
    f (pinned a p.1.1 p.1.2 p.2),
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((bill_cont e a).comp (pinned_cont _))).rexp).mul (f.continuous.comp (pinned_cont a))⟩

def amplitude (e : ContinuousPrice c) (β : ℝ) (a : ℕ) (f : C(Rows X l,ℂ)) :=
  average μ (weighted e β a f)

theorem amplitude_apply (e : ContinuousPrice c) (β : ℝ) (a : ℕ) (f : C(Rows X l,ℂ)) (x y : X) :
    amplitude μ e β a f (x,y) =
      ∫ p, (Real.exp (-β * bill c a (pinned a x y p)) : ℂ) * f (pinned a x y p) ∂bothLaw μ l := rfl

theorem amplitude_add [Group X] [IsTopologicalGroup X] [μ.IsHaarMeasure] {a b : ℕ}
    (h : a+b < l.val) (t : 0 < a) (u : 0 < b) (e : ContinuousPrice c) (β : ℝ)
    (f g d : C(Rows X l,ℂ))
    (i : ∀ (x y z : X) (p q : Rows X l),
      d (pinned (a+b) x y (splice a (z,p,q))) =
        f (pinned a x z p) * g (pinned b z y q)) :
    product μ (amplitude μ e β a f) (amplitude μ e β b g) = amplitude μ e β (a+b) d := by
  apply concatenate μ (show a < l.val by omega)
  intro x y z p q
  simp only [weighted,ContinuousMap.coe_mk,i,bill_add h t u,mul_add,Real.exp_add,
    Complex.ofReal_mul]
  ring

end

theorem bill_one (b : 1 < l.val) (c : X → X → X → ℝ) (x y : X) (p : Rows X l) :
    bill c 1 (pinned 1 x y p) = c x y (p.2 (index l 0)) := by
  rw [bill,Finset.sum_range_one,stepPrice]
  simp only [pinned,fixEnds,index_eq (show 0 < l.val from l.pos),
    Nat.zero_add,index_eq b,ite_true,one_ne_zero,ite_false]

theorem empty_one {c : X → X → X → ℝ} (b : 1 < l.val) (e : ContinuousPrice c)
    (β : ℝ) (x y : X) :
    amplitude μ (l := l) e β 1 1 (x,y) = ∫ z, (Real.exp (-β * c x y z) : ℂ) ∂μ := by
  let v := fun p : Rows X l => p.2 (index l 0)
  have m : MeasurePreserving v (bothLaw μ l) μ :=
    (measurePreserving_eval (fun _ : Fin l.val => μ) (index l 0)).comp measurePreserving_snd
  have i : Continuous (fun z => (Real.exp (-β * c x y z) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      (Continuous.comp e (show Continuous (fun z => (x,y,z)) by fun_prop))).rexp
  have r := integral_map (μ := bothLaw μ l) m.measurable.aemeasurable i.aestronglyMeasurable
  rw [m.map_eq] at r
  simp only [amplitude_apply,one_apply,mul_one,bill_one b]
  exact r.symm

theorem empty_power [Group X] [IsTopologicalGroup X] [μ.IsHaarMeasure]
    {c : X → X → X → ℝ} (e : ContinuousPrice c) (β : ℝ) (K : Sheet X)
    (u : ∀ x y, K (x,y) = ∫ z, (Real.exp (-β * c x y z) : ℂ) ∂μ)
    {m : ℕ} (p : 0 < m) (h : m < l.val) :
    amplitude μ (l := l) e β m 1 = walk μ K m := by
  have i : amplitude μ (l := l) e β 1 1 = K := by
    apply ContinuousMap.ext
    rintro ⟨x,y⟩
    rw [empty_one μ (show 1 < l.val by omega),u]
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases d : n = 0
    · subst n; simpa [walk] using i
    have r := amplitude_add μ (a := n) (b := 1) h (by omega) (by omega) e β 1 1 1
      (by intros; simp)
    rw [← r,ih (by omega) (by omega),i]
    conv_lhs => rhs; rw [← show walk μ K 1 = K by rw [walk]]
    rw [← walk_add μ K (by omega : 0 < n)
      (show 0 < 1 by decide)]

end
end Theory.WilsonPath
