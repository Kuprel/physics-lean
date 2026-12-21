import math.QuadraticEvolution
import math.QuadraticCovariance

/-!
# Space and time profiles for the free bilocal model

The probability space indexes pairs of wave packets. A continuous
complex current with a common compact time support drives the pair
creation terms, and its conjugate drives the annihilation terms.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators WordWeights MeasureTheory Filter Topology Set
open PacketFamily (Act Stationary state flow flow_state)
open scoped InnerProductSpace ComplexConjugate

variable {H I K Y : Type} [TopologicalSpace Y] [NormedAddCommGroup H] {x : I → H}

structure Profile (x : I → H) (Y : Type) [TopologicalSpace Y] where
  legs : Y → Fin 2 → I
  current : ℝ → Y → ℂ
  packets : ∀ i, Continuous fun y => x (legs y i)
  regular : Continuous fun z : ℝ × Y => current z.1 z.2
  compact : ∃ R : ℝ, 0 ≤ R ∧ ∀ s, R ≤ |s| → ∀ y, current s y = 0

variable (J : Profile x Y)

def Profile.covers (R : ℝ) := ∀ s, R ≤ |s| → ∀ y, J.current s y = 0

theorem Profile.cost_bound [CompactSpace Y] {z : ℝ → Y → Fin 2 → I}
    (a : ∀ i, Continuous fun p : ℝ × Y => x (z p.1 p.2 i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s y, 2 * ‖J.current s y‖ * cost x (z s y) ≤ C := by
  obtain ⟨R,_,e⟩ := J.compact
  have k : Continuous (fun p : ℝ × Y => 2 * ‖J.current p.1 p.2‖ * cost x (z p.1 p.2)) :=
    (continuous_const.mul J.regular.norm).mul ((a 0).norm.mul (a 1).norm)
  obtain ⟨C,b⟩ := ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_univ (X := Y))).exists_bound_of_continuousOn
    k.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun s y => ?_⟩
  by_cases p : R ≤ |s|
  · simp [e s p]
  exact (le_abs_self _).trans ((b (s,y) ⟨abs_le.mp (not_le.mp p).le,mem_univ _⟩).trans
    (le_max_left _ _))

def Profile.static [CompactSpace Y] : Density x Y where
  legs _ := J.legs
  amplitude := J.current
  continuous_legs i := (J.packets i).comp continuous_snd
  continuous_amplitude := J.regular
  bounded := J.cost_bound (z := fun _ => J.legs) fun i => (J.packets i).comp continuous_snd

variable [InnerProductSpace ℂ H] [CompleteSpace H] {α : Act I} (h : Stationary α x)

include h in
theorem Profile.moving_packets (i : Fin 2) :
    Continuous fun z : ℝ × Y => x (α.change (-z.1) (J.legs z.2 i)) := by
  let w (y : Y) := state x (J.legs y i)
  have c : Continuous w := (J.packets i).subtype_mk _
  have a : Continuous fun z : ℝ × Y => (flow h).U (-z.1) (w z.2) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    have q := ((c.comp continuous_snd).tendsto z).dist
      (tendsto_const_nhds (x := w z.2))
    have r := (((flow h).strong (w z.2)).comp continuous_fst.neg).tendsto z
    have f := q.add (r.dist (tendsto_const_nhds (x := (flow h).U (-z.1) (w z.2))))
    simp only [Function.comp_def,Pi.neg_apply,dist_self,add_zero] at f
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) f
    exact (dist_triangle _ ((flow h).U (-p.1) (w z.2)) _).trans_eq
      (by rw [((flow h).U (-p.1)).isometry.dist_eq])
  simp only [w,flow_state] at a
  exact continuous_subtype_val.comp a

def Profile.interaction [CompactSpace Y] : Density x Y where
  legs s y := α.change (-s) ∘ J.legs y
  amplitude := J.current
  continuous_legs := J.moving_packets h
  continuous_amplitude := J.regular
  bounded := J.cost_bound (z := fun s y => α.change (-s) ∘ J.legs y) (J.moving_packets h)

end
end Theory.QuadraticWords
