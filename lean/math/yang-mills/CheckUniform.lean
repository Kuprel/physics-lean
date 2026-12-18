import CheckGrade

/-!
# Uniform bounds away from coincidences

Apply the operator product expansion to just one insertion at its
own centre, truncated at degree zero. The public remainder estimate
is uniform over all sufficiently separated spectators, even in an
unbounded set. The degree-zero term deletes the insertion, permitting
induction on the number of points.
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

/-- Existing continuum witnesses packaged for use in the Euclidean
estimates. The Ward laws are those of the very same hierarchy. -/
structure EuclideanData (T : Hierarchy C) where
  reference : Maxwell.Reference g
  lattice : WilsonData reference C
  trajectory : WilsonTrajectory reference C
  values : PeriodPointTable C
  fixed : FixedPointReturns C values
  periods : ℕ → ℕ
  increasing : StrictMono periods
  continuum : ContinuumLimit lattice values periods T
  stress : T.StressWardLaws

namespace EuclideanData

variable (E : EuclideanData T)

theorem readings : Samples T E.periods :=
  samples E.fixed E.increasing E.continuum

def token (a : T.Tag) : C.Token :=
  (E.continuum.adjoints.covers a).choose

@[simp] theorem token_eq (a : T.Tag) : T.project (E.token a) = a :=
  (E.continuum.adjoints.covers a).choose_spec

def word (v : Fin n → T.Tag) (x : Fin n → Spacetime) : Raw C :=
  List.ofFn (fun i => (x i,E.token (v i)))

theorem word_good (v : Fin n → T.Tag) {x : Fin n → Spacetime} (e : Injective x) :
    Good (E.word v x) := by
  rw [Good,word,List.map_ofFn,List.nodup_ofFn]
  exact e

theorem read_word (v : Fin n → T.Tag) (x : Fin n → Spacetime) :
    read T none (E.word v x) = momentAt T v x := by
  simp only [word,read_ofFn,token_eq,momentAt]

include E

theorem perm_read {u w : Raw C} (a : Good u) (b : List.Perm u w) :
    read T none u = read T none w := by
  have d := (b.map Prod.fst).nodup_iff.mp a
  apply tendsto_nhds_unique (E.readings _ (symmetric_approx C) u a)
  apply (E.readings _ (symmetric_approx C) w d).congr'
  filter_upwards with j
  unfold integralAt value
  exact integral_congr_ae (Eventually.of_forall fun U => (b.symm.map _).prod_eq)

theorem reindex {m : ℕ} (e : Fin m ≃ Fin n) (v : Fin n → T.Tag)
    {x : Fin n → Spacetime} (u : Injective x) :
    momentAt T (v ∘ e) (x ∘ e) = momentAt T v x := by
  have a : m = n := by simpa using Fintype.card_congr e
  subst m
  rw [← E.read_word,← E.read_word v]
  apply E.perm_read (E.word_good _ (u.comp e.injective))
  exact Equiv.Perm.ofFn_comp_perm e (fun i => (x i,E.token (v i)))

omit E in
def joinFirst (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (fun i => .inr i)
  left_inv u := by cases u <;> rfl
  right_inv i := by cases i using Fin.cases <;> rfl

theorem group_first (a : T.Tag) (v : Fin n → T.Tag)
    {o : Spacetime} {x : Fin n → Spacetime} (u : Injective (point o x)) :
    T.grouped none (fun _ : Unit => a) (fun _ => o) v x =
      momentAt T (first a v) (point o x) := by
  let f := (Fintype.equivFin (Unit ⊕ Fin n)).symm
  let e := f.trans (joinFirst n)
  have A : Sum.elim (fun _ : Unit => a) v = first a v ∘ joinFirst n := by
    funext i
    cases i <;> rfl
  have B : Sum.elim (fun _ : Unit => o) x = point o x ∘ joinFirst n := by
    funext i
    cases i <;> rfl
  unfold Hierarchy.grouped
  rw [A,B]
  exact E.reindex e _ u

theorem centred (a : T.Tag) {d : ℕ} (i : T.Channel d) (o : Spacetime) :
    T.coefficient (fun _ : Unit => a) d i (fun _ => o) o = T.singletonCoordinate a d i := by
  simpa only [zero_add,Hierarchy.singletonCoordinate] using E.continuum.coefficients.sameInputs
    (Equiv.refl Unit) (fun _ => a) (fun _ => a) (fun _ => 0) 0 o (fun _ => rfl) d i

theorem scalar_term (a : T.Tag) :
    ∃ z : ℂ, ∀ {n : ℕ} (v : Fin n → T.Tag) (o : Spacetime) (x : Fin n → Spacetime),
      Injective (point o x) →
      T.truncatedWithSpectators 0 none (fun _ : Unit => a) (fun _ => o) o v x =
        z * momentAt T v x := by
  choose c p using fun i : T.Channel 0 => grade_zero_scalar E.continuum (T.channelField 0 i)
  refine ⟨∑ i, T.singletonCoordinate a 0 i * c i,?_⟩
  intro n v o x u
  rw [Hierarchy.truncatedWithSpectators,Fin.sum_univ_one,Fin.val_zero,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [E.centred,E.group_first _ v u,p i v o x u,mul_assoc]



end EuclideanData

/-- Pairwise distance at least c. The origins of the clusters can
go to infinity. -/
def Spaced {I : Type} (c : ℝ) (x : I → Spacetime) : Prop :=
  ∀ i j, i ≠ j → c ≤ ‖x i - x j‖

theorem Spaced.injective {I : Type} {c : ℝ} {x : I → Spacetime} (e : Spaced c x)
    (u : 0 < c) : Injective x := by
  intro i j q
  by_contra h
  have d := e i j h
  rw [q,sub_self,norm_zero] at d
  exact u.not_ge d

theorem Spaced.rest {c : ℝ} {x : Fin (n+1) → Spacetime} (e : Spaced c x) :
    Spaced c (x ∘ Fin.succ) :=
  fun _ _ h => e _ _ (Fin.succ_injective _ |>.ne h)

namespace EuclideanData
variable (E : EuclideanData T)
include E

/-- Uniformly bounded separated correlations at each fixed order.
No compactness assumption on the set of configurations is required. -/
theorem uniform (c : ℝ) (hc : 0 < c) (v : Fin n → T.Tag) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Fin n → Spacetime, Spaced c x → ‖momentAt T v x‖ ≤ K := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,fun x _ => ?_⟩
    rw [momentAt,E.continuum.fieldSpace.empty,norm_one]
  | succ n ih =>
    let a := v 0
    let b := v ∘ Fin.succ
    obtain ⟨K,hK,H⟩ := ih b
    obtain ⟨z,d⟩ := E.scalar_term a
    let f := fun _ : Unit => a
    obtain ⟨r,rp,e⟩ := (eventually_mem_nhdsWithin.and
      (E.continuum.ope.remainder f b 0 1 c 1 le_rfl zero_lt_one hc zero_lt_one 0)).exists
    let M := r ^ (((0:ℕ):ℝ) + 1 - T.weight f - 1)
    have k : 0 < M := Real.rpow_pos_of_pos rp _
    refine ⟨M+‖z‖*K,by positivity,?_⟩
    intro x hx
    let o := x 0
    let y := x ∘ Fin.succ
    have w : Hierarchy.Within r 0 1 (fun _ : Unit => o) o :=
      ⟨by simp,fun i j t => False.elim (t (Subsingleton.elim _ _))⟩
    have t : Hierarchy.Clear o y c :=
      ⟨fun i => hx 0 i.succ (Fin.succ_ne_zero _).symm,hx.rest⟩
    have i : point o y = x := by funext j; cases j using Fin.cases <;> rfl
    have j : first a b = v := by funext j; cases j using Fin.cases <;> rfl
    have q : Injective (point o y) := i.symm ▸ hx.injective hc
    have u := e _ _ _ w t none
    unfold f at u
    rw [E.group_first _ b q,d _ _ _ q,i,j] at u
    apply (norm_le_norm_sub_add (momentAt T v x) (z * momentAt T b y)).trans
    rw [norm_mul]
    exact add_le_add u (mul_le_mul_of_nonneg_left (H y hx.rest) (norm_nonneg _))

end EuclideanData



def Spread (c : ℝ) (w : Raw C) : Prop :=
  w.Pairwise (fun u v => c ≤ ‖u.1 - v.1‖)

theorem Spread.spaced {w : Raw C} {c : ℝ} (h : Spread c w) :
    Spaced c (fun i => (w.get i).1) := by
  intro i j u
  rcases lt_or_gt_of_ne u with b|b
  · exact List.pairwise_iff_get.mp h i j b
  rw [norm_sub_rev]
  exact List.pairwise_iff_get.mp h j i b

theorem Spread.good {w : Raw C} {c : ℝ} (h : Spread c w) (d : 0 < c) : Good w := by
  rw [Good,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp _ h
  intro u v a k
  rw [k,sub_self,norm_zero] at a
  exact d.not_ge a

namespace EuclideanData
variable (E : EuclideanData T)
include E

theorem word_bound (c : ℝ) (hc : 0 < c) (v : List C.Token) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : Raw C, w.map Prod.snd = v → Spread c w →
      ‖read T none w‖ ≤ K := by
  obtain ⟨K,kp,u⟩ := E.uniform c hc (fun i => T.project (v.get i))
  refine ⟨K,kp,?_⟩
  intro w e h
  have j : w.length = v.length := by rw [← e,List.length_map]
  let f := finCongr j
  have z (i : Fin v.length) : v.get i = (w.get (f.symm i)).2 := by
    subst v
    simp [f,finCongr]
  have y := E.reindex f.symm (fun i => T.project (w.get i).2) (h.spaced.injective hc)
  simp only [comp_def,← z] at y
  change ‖momentAt T (fun i => T.project (w.get i).2) (fun i => (w.get i).1)‖ ≤ K
  rw [← y]
  exact u _ (fun i j q => h.spaced _ _ (f.symm.injective.ne q))

end EuclideanData



end Reflected


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.reindex
#print axioms WilsonPublicCheck.Reflected.EuclideanData.scalar_term
#print axioms WilsonPublicCheck.Reflected.EuclideanData.uniform
#print axioms WilsonPublicCheck.Reflected.EuclideanData.word_bound
