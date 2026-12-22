import CheckReadout
import CheckLossValues

/-!
# A reflected measurement at the native lattice sites

Resolve the public probe into real and imaginary parts and identify
the exact lattice positions and reflection used by the block kernel.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

open YangMills.PerturbativeMatching YangMills.Wilson Mirror Reflected
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {C : YM.Family g.core}

variable (C) (N p i : ℕ)

variable {C} {B : Maxwell.Reference g}
  (D : WilsonData B (wilsonFamily C)) {d : ℕ} (v : C.label d)

variable (u : C.Makes)

theorem grade_four {K : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel K) :
    ∃ v : RawSpace (M.data.lattice.raw.width 4),
      M.data.lattice.raw.token ⟨4,v⟩ = M.data.energy := by
  obtain ⟨⟨d,x⟩,hx⟩ := M.data.lattice.raw.onto M.data.energy
  obtain ⟨_,hπ⟩ := M.data.continuum.adjoints.quotient d
  have e := hπ x
  rw [hx,Reflected.EuclideanData.energy,Reflected.EuclideanData.tensor,
    Reflected.EuclideanData.token_eq] at e
  have r : 4 = d := congrArg Sigma.fst e
  subst d
  exact ⟨x,hx⟩

theorem realize_native {H : WilsonFamily g} (e : wilsonFamily C = H)
    (D : WilsonData B H) (t : WilsonTrajectory B H)
    (n : NativeCoordinates C (e.symm ▸ D)) {z : H.Token}
    (a : ∃ x : RawSpace (D.raw.width 4), D.raw.token ⟨4,x⟩ = z) :
    ∃ v : C.label 4, ∀ (P : ℕ → ℕ) (b : ℕ × ℕ) (i : ℕ),
      Visible H [(WilsonTime.along 1,z)] 1 (P b.1) b.2 →
      i ≤ horizon H 1 (P b.1) →
      measured D P 1 [(WilsonTime.along 1,z)] b i =
        nativeReading b.2 (P b.1) i v u := by
  subst H
  obtain ⟨w,j⟩ := n
  obtain ⟨x,rfl⟩ := a
  refine ⟨(fun i => x (Fin.cast (w 4).symm i)),?_⟩
  intro P b i
  rw [show D.raw.token ⟨4,x⟩ = _ from j 4 x]
  exact native_reading b.2 (P b.1) i D _ u t

theorem matched_readout {K : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel K) :
    ∃ C : YM.Family K.val.core, wilsonFamily C = M.run.family ∧
      ∃ u : C.Makes, ∃ v : C.label 4,
      ∀ᶠ b in latticeLimit, ∀ i, i ≤ M.room b →
        M.reading b i = nativeReading b.2 (M.data.periods b.1) i v u := by
  obtain ⟨C,e,u,w⟩ := M.matching.admissible
  obtain ⟨v,b⟩ := realize_native u e M.data.lattice M.data.trajectory w (grade_four M)
  refine ⟨C,e,u,v,?_⟩
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing
    1 M.probe_future] with x h
  exact fun i a => b _ x i h a

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.grade_four
#print axioms WilsonPublicCheck.Blocking.matched_readout
