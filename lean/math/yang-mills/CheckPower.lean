import CheckAngular

/-!
# Sixth-power decay of the Wilson energy-density correlation

The plateau is taken in the unselected mixture. All estimates here
follow from the Wilson and continuum data without a gap assumption.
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

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

open WilsonLaplace
open scoped ContDiff
variable {x : Spacetime} {r : ℝ}

def placeFirst : Spacetime →L[ℝ] Points 2 :=
  { toFun := fun y => WithLp.toLp 2 (Fin.cons (α:=fun _ => Spacetime) y (fun _ : Fin 1 => 0))
    map_add' := by
      intro x y
      ext i : 1
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro a x
      ext i : 1
      cases i using Fin.cases <;> simp
    cont := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Spacetime)).comp
        (f:=fun y => Fin.cons (α:=fun _ => Spacetime) y (fun _ : Fin 1 => 0))
      apply continuous_pi
      intro i
      cases i using Fin.cases
      · exact continuous_id
      exact continuous_const }

theorem placeFirst_at (q : C.Token) (x : Spacetime) :
    (placeFirst x).ofLp = point x (sites [(0,q)]) := by
  funext i
  fin_cases i <;> rfl

theorem placeFirst_separated (p : x ≠ 0) : placeFirst x ∈ WilsonFamily.separated 2 := by
  change Injective (Fin.cons (α:=fun _ => Spacetime) x (fun _ : Fin 1 => 0))
  exact Fin.cons_injective_iff.mpr
    ⟨by simp [p],fun i j _ => Subsingleton.elim i j⟩

theorem placeFirst_eq (x : Spacetime) : placeFirst x = PiLp.single 2 (β:=fun _ : Fin 2 => Spacetime) 0 x := by
  ext i : 1
  change Fin.cons (α:=fun _ => Spacetime) x (fun _ : Fin 1 => 0) i = _
  cases i using Fin.cases <;> simp

def tags (i : Axis) : Fin 2 → T.Tag := first ⟨4,T.stress i timeAxis⟩ (marks T [(0,E.energy)])

theorem column_read (i : Axis) :
    E.column i = Complex.reCLM ∘ T.correlation none (E.tags i) ∘ placeFirst := by
  funext y
  rw [column,responses,two,atPoint,read_cons,show T.project (E.tensor i timeAxis) =
    ⟨4,T.stress i timeAxis⟩ from E.token_eq _]
  simp only [comp_apply,Complex.reCLM_apply]
  rw [momentAt,← placeFirst_at,WithLp.toLp_ofLp]
  rfl

theorem pair_smooth (i : Axis) (p : x ≠ 0) :
    ContDiffAt ℝ ∞ (T.correlation none (E.tags i)) (placeFirst x) :=
  (E.continuum.reconstruction.smooth none (E.tags i)).contDiffAt
    ((WilsonFamily.separated _).isOpen.mem_nhds (placeFirst_separated p))

theorem column_smooth (i : Axis) : WilsonLaplace.Regular timeAxis (E.column i) := by
  intro y q
  rw [column_read]
  exact Complex.reCLM.contDiff.contDiffAt.comp y
    ((E.pair_smooth i (nonzero_above q)).comp y placeFirst.contDiff.contDiffAt)

theorem column_derivative (p : x ≠ 0) (i : Axis) :
    WilsonLaplace.D i (E.column i) x =
      (T.correlation none (first ⟨5,E.stress.derivative 4 i (T.stress i timeAxis)⟩
        (marks T [(0,E.energy)])) (placeFirst x)).re := by
  have a := E.stress.derivativeInsertion none 4 i (T.stress i timeAxis)
    (placeFirst x) (placeFirst_separated p) (marks T [(0,E.energy)])
  have b := (E.pair_smooth i p).differentiableAt (by simp)
  have u := Complex.reCLM.hasFDerivAt.comp x (b.hasFDerivAt.comp x placeFirst.hasFDerivAt)
  rw [column_read,WilsonLaplace.D,WilsonJet.dir,u.fderiv]
  change (fderiv ℝ (T.correlation none (E.tags i)) (placeFirst x)
    (placeFirst (axis i))).re = _
  rw [placeFirst_eq (axis i)]
  exact congrArg Complex.re a.symm

theorem conserved (p : x ≠ 0) :
    (∑ i : Axis, WilsonLaplace.D i (E.column i) x) = 0 := by
  obtain ⟨L,l⟩ := moment_first E.continuum.fieldSpace
    (show Injective (placeFirst x).ofLp from placeFirst_separated p)
    (marks T [(0,E.energy)])
  have e (i : Axis) : WilsonLaplace.D i (E.column i) x =
      (L (T.toLabel 5 (E.stress.derivative 4 i (T.stress i timeAxis)))).re := by
    rw [E.column_derivative p]
    exact congrArg Complex.re (l ⟨5,_⟩)
  simp only [e,← Complex.re_sum,← map_sum,E.stress.divergence,map_zero,Complex.zero_re]

theorem density_balance : Balance timeAxis E.density E.column := by
  have d : E.column timeAxis = E.density := rfl
  have s := E.column_smooth timeAxis
  rw [d] at s
  refine ⟨s,E.column_smooth,fun y b => E.angular b (s y b),?_⟩
  intro y b
  rw [← d,side,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  exact E.conserved (nonzero_above b)

theorem density_laplacian (p : 0 < r) :
    0 ≤ WilsonLaplace.D timeAxis (WilsonLaplace.D timeAxis E.density) (along r) +
      WilsonLaplace.L timeAxis E.density (along r) := by
  have a := WilsonRadial.Profile.sharp _
    (certified E.density_balance E.density_positive E.density_anti) p
  rw [along_eq,← neg_le_iff_add_nonneg]
  exact a

theorem density_power {b : ℝ} (l : Tendsto (E.axisPair E.energy) atTop (𝓝 b)) :
    AntitoneOn (fun r => r^6 * (E.axisPair E.energy r - b)) (Ioi 0) := by
  have a : Tendsto (WilsonLaplace.value timeAxis E.density) atTop (𝓝 b) :=
    l.congr' ((eventually_gt_atTop 0).mono fun _ p => (E.density_axis p).symm)
  intro u p v q h
  have k := polynomial E.density_balance E.density_positive E.density_anti a p q h
  simpa only [E.density_axis p,E.density_axis q] using k

theorem density_tail :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (E.axisPair E.energy) atTop (𝓝 b) ∧
      ∀ r, 1 ≤ r → 0 ≤ E.axisPair E.energy r - b ∧
        E.axisPair E.energy r - b ≤ (E.axisPair E.energy 1 - b) / r^6 := by
  obtain ⟨b,l⟩ := E.axis_limit E.energy
  refine ⟨b,ge_of_tendsto l ((eventually_gt_atTop 0).mono fun _ p =>
    E.axis_nonneg E.energy p),l,?_⟩
  intro r p
  have q := zero_lt_one.trans_le p
  refine ⟨sub_nonneg.mpr (le_of_tendsto l ?_),?_⟩
  · filter_upwards [eventually_ge_atTop r] with s a
    exact E.axis_anti _ q (q.trans_le a) a
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa using E.density_power l (show (0:ℝ) < 1 by norm_num) q p

end EuclideanData

end Reflected

variable {G : {g : GaugeGroup // g.IsSimple}}

def MatchedModel.energyPair (M : MatchedModel G) := M.data.axisPair M.data.energy

theorem MatchedModel.energy_power (M : MatchedModel G) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto M.energyPair atTop (𝓝 b) ∧
      ∀ r s : ℝ, 0 < r → r ≤ s →
        0 ≤ M.energyPair s - b ∧ M.energyPair s - b ≤ (r/s)^6 * (M.energyPair r - b) := by
  obtain ⟨b,h,l,_⟩ := M.data.density_tail
  refine ⟨b,h,l,?_⟩
  intro r s p a
  have q := p.trans_le a
  refine ⟨sub_nonneg.mpr (le_of_tendsto l ?_),?_⟩
  · filter_upwards [eventually_ge_atTop s] with z hz
    exact M.data.axis_anti _ q (q.trans_le hz) hz
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact M.data.density_power l p q a

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.conserved
#print axioms WilsonPublicCheck.Reflected.EuclideanData.density_balance
#print axioms WilsonPublicCheck.Reflected.EuclideanData.density_laplacian
#print axioms WilsonPublicCheck.Reflected.EuclideanData.density_power
#print axioms WilsonPublicCheck.MatchedModel.energy_power
