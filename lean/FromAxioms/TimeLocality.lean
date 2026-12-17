import FromAxioms.PlaneFocus

/-!
# Locality at every position of a field word

The argument works for arbitrary Schwartz spectators. Only the two
tests that are to be interchanged are localized.
-/
namespace FromAxioms.TimeLocality
open Filter Topology Function
open BulkDistribution (Test)
open SectionDecay (Tests)
open PlaneSeparation (Separated)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open PlaneFocus (focus truncate)
noncomputable section
variable {m n : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

abbrev cut (m n : ℕ) : OrderCut := ⟨m,n⟩

def pack (L : Tests m) (R : Tests n) (f g : Test) : Tests (cut m n).size :=
  TimeGram.pair (Fin.cons f (TimeBlocks.reverse L)) (Fin.cons g R)

theorem left (L : Tests m) (R : Tests n) (f g : Test) :
    pack L R f g (cut m n).i = f := by
  rw [← (cut m n).left_zero (pack L R f g),pack,OrderCut.left_pair,Fin.cons_zero]

theorem right (L : Tests m) (R : Tests n) (f g : Test) :
    pack L R f g (cut m n).j = g := by
  rw [← (cut m n).right_zero (pack L R f g),pack,OrderCut.right_pair,Fin.cons_zero]

theorem swap (L : Tests m) (R : Tests n) (f g : Test) :
    pack L R f g ∘ (cut m n).flip = pack L R g f := by
  rw [← (cut m n).pair (pack L R f g ∘ _),OrderCut.left_flip,OrderCut.right_flip,
    left,right,pack,OrderCut.left_pair,OrderCut.right_pair,Fin.update_cons_zero,Fin.update_cons_zero]
  rfl

theorem word (L : Tests m) (R : Tests n) (f g : Test) :
    List.ofFn (pack L R f g) = List.ofFn L ++ f::g::List.ofFn R := by
  rw [pack,TimeGram.pair,List.ofFn_fin_append,TimeBlocks.reverse_list,List.ofFn_succ,
    List.ofFn_succ]
  simp [TimeBlocks.reverse_list]

theorem cons_cont {X : Type} [TopologicalSpace X] {f : X → Test} (h : Continuous f)
    (u : Tests m) : Continuous (fun x => (Fin.cons (f x) u : Tests (m+1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using h
  | succ i => simp only [Fin.cons_succ]; exact continuous_const

theorem continuous (L : Tests m) (R : Tests n) :
    Continuous (fun p : Test × Test => pack L R p.1 p.2) := by
  apply continuous_pi
  intro i
  change Fin (m+1+(n+1)) at i
  cases i using Fin.addCases with
  | left a =>
    simp only [pack,TimeGram.pair,Fin.append_left,TimeBlocks.reverse]
    exact (continuous_apply a.rev).comp (cons_cont continuous_fst _)
  | right a =>
    simp only [pack,TimeGram.pair,Fin.append_right]
    exact (continuous_apply a).comp (cons_cont continuous_snd _)

def Q (L R : List Test) (f g : Test) :=
  TimeWords.W A (L ++ f::g::R) - TimeWords.W A (L ++ g::f::R)

theorem read (L R : List Test) (f g : Test) :
    Q A L R f g = TimeBoost.form A _ (pack L.get R.get f g) -
      TimeBoost.form A _ (pack L.get R.get g f) := by
  rw [Q,TimeBoost.read,TimeBoost.read,word,word,List.ofFn_get,List.ofFn_get]

theorem cont (L R : List Test) : Continuous (uncurry (Q A L R)) := by
  have h := (map_continuous (TimeBoost.form A (cut L.length R.length).size)).comp
    (f := fun p : Test × Test => pack L.get R.get p.1 p.2) (continuous L.get R.get)
  have e : uncurry (Q A L R) = fun p => TimeBoost.form A _ (pack L.get R.get p.1 p.2) -
      TimeBoost.form A _ (pack L.get R.get p.2 p.1) := funext fun p => read A L R p.1 p.2
  rw [e]
  have d := h.sub (h.comp continuous_swap)
  exact d

theorem add (L R : List Test) (f g h : Test) :
    Q A L R (f+g) h = Q A L R f h + Q A L R g h := by
  have a : ∀ l r f g, TimeWords.W A (l ++ (f+g)::r) =
      TimeWords.W A (l ++ f::r) + TimeWords.W A (l ++ g::r) :=
    (TimeWords.multilinear A).add
  have e := a (L++[h]) R f g
  simp only [List.append_assoc,List.singleton_append] at e
  rw [Q,Q,Q,a,e]
  abel

theorem add' (L R : List Test) (h f g : Test) :
    Q A L R h (f+g) = Q A L R h f + Q A L R h g := by
  have e (a b : Test) : Q A L R a b = -Q A L R b a := (neg_sub _ _).symm
  rw [e h,add,e f h,e g h]
  abel

theorem compact (h : 2*t ≤ UniformClustering.radius) (L R : List Test)
    {f g : Test} (p : Separated f g) (a : HasCompactSupport ⇑f) (b : HasCompactSupport ⇑g) :
    Q A L R f g = 0 := by
  obtain ⟨r,u,k⟩ := PlaneSeparation.small p a b
  by_contra d
  obtain ⟨f',l,v,w⟩ := focus (fun x => Q A L R x g) (fun x y => add A L R x y g) f a d u
  obtain ⟨g',m,z,j⟩ := focus (Q A L R f') (add' A L R f') g b w u
  obtain ⟨s,t,e,o⟩ := k _ _ v z l m
  let c := cut L.length R.length
  have e₁ := c.exchange A h (pack L.get R.get f' g') (a := s) (b := t)
    (by rw [left,right]; exact e) (by rw [left,right]; exact o)
  rw [swap] at e₁
  exact j ((read A L R _ _).trans (sub_eq_zero.mpr e₁))

theorem locality (h : 2*t ≤ UniformClustering.radius) (L R : List Test)
    {f g : Test} (p : Separated f g) :
    TimeWords.W A (L ++ f::g::R) = TimeWords.W A (L ++ g::f::R) := by
  apply sub_eq_zero.mp
  have a := ((cont A L R).tendsto (f,g)).comp
    ((PlaneFocus.tendsto f).prodMk_nhds (PlaneFocus.tendsto g))
  refine tendsto_nhds_unique_of_eventuallyEq a tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  exact compact A h L R (fun x u y v =>
    p x (PlaneFocus.smaller f n u) y (PlaneFocus.smaller g n v))
    (PlaneFocus.compact f n) (PlaneFocus.compact g n)

end
end FromAxioms.TimeLocality
