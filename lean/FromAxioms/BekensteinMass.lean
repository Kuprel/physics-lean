import FromAxioms.IsolatedSlab

/-!
# The width bound in the rest frame of the body

In the flat slab used for the flux measurement take the stress on the
outgoing sheet from the conserved body. Matching the opposite sheets is
a separate input. The budget equals the rest mass for shear-free beams.
We also give the correction when a larger focusing budget is needed.
-/

namespace FromAxioms.BekensteinMass
noncomputable section
open IsolatedSlab LightSheets NullStress Bekenstein MeasureTheory Set Raychaudhuri Matrix
open scoped Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G ℏ R L : ℝ}
  {B C : X → Beam}

/-- The hypotheses on the measured light sheets, apart from the budget. -/
structure Parallel (A : Beam) (G ℏ L : ℝ) : Prop extends A.Conditions G ℏ L where
  unitArea : A.area 0 = 1
  parallel : theta A 0 = 0
  continuous : ContinuousOn A.energy (Icc 0 L)
  nec : ∀ x ∈ Ioo 0 L, 0 ≤ A.energy x
  noShear : ∀ x ∈ Ioo 0 L, shear (deformation A.J A.V x) = 0

theorem Parallel.budget {A : Beam} (h : Parallel A G ℏ L) (hg : 0 < G) :
    Slab A G ℏ L A.energy :=
  shear_free hg h.toConditions h.unitArea h.parallel h.continuous h.nec h.noShear

structure Paired (μ : Measure X) (B C : X → Beam) (L : ℝ) : Prop where
  outward : Integrable (fun y => (B y).entropy L) μ
  inward : Integrable (fun y => (C y).entropy L) μ
  entropy : (∫ y, (B y).entropy L ∂μ) = ∫ y, (C y).entropy L ∂μ

variable {D : Body μ (2*R)}

theorem corrected (obs : D.Samples B) (hg : 0 < G) (hh : 0 < ℏ)
    (pair : Paired μ B C (2*R)) (P : X → ℝ → ℝ)
    (H : ∀ᵐ y ∂μ, Slab (B y) G ℏ (2*R) (P y))
    (K : ∀ᵐ y ∂μ, Slab (C y) G ℏ (2*R) (fun x => P y (2*R-x)))
    (he : Integrable (fun y => ∫ x in 0..2*R, P y x) μ) :
    (∫ y, (B y).entropy (2*R) ∂μ) ≤
      2 * π * R * (D.momentum 0 - D.momentum 1 - (D.endFlux + D.sideFlux) +
        ∫ y, ((∫ x in 0..2*R, P y x) - (∫ x in 0..2*R, (B y).energy x)) ∂μ) / ℏ := by
  rw [← obs.corrected P he]
  exact bekenstein_bound μ B C P R hg hh H K pair.outward pair.inward he pair.entropy

/-- In the absence of shear the profile matching is only needed on the
actual closed interval. No equality of entropies on individual rays is used. -/
theorem isolated_body (obs : D.Samples B) (iso : D.Isolated) (rest : AtRest D.momentum)
    (hg : 0 < G) (hh : 0 < ℏ) (pair : Paired μ B C (2*R))
    (H : ∀ᵐ y ∂μ, Parallel (B y) G ℏ (2*R))
    (K : ∀ᵐ y ∂μ, Parallel (C y) G ℏ (2*R))
    (rev : ∀ᵐ y ∂μ, ∀ x ∈ Icc 0 (2*R), (C y).energy x = (B y).energy (2*R-x)) :
    (∫ y, (B y).entropy (2*R) ∂μ) ≤ 2 * π * R * mass D.momentum / ℏ := by
  have hk : ∀ᵐ y ∂μ, Slab (C y) G ℏ (2*R) (fun x => (B y).energy (2*R-x)) := by
    filter_upwards [K,rev] with y hy e
    have q := hy.budget hg
    refine ⟨hy.toConditions,hy.unitArea,hy.parallel,hy.continuous.congr
      (fun x hx => (e x hx).symm),?_⟩
    intro x hx
    rw [← e x (Ioo_subset_Icc_self hx)]
    exact q.budget x hx
  rw [← obs.measured iso rest]
  exact bekenstein_bound μ B C (fun y => (B y).energy) R hg hh
    (H.mono fun _ h => h.budget hg) hk pair.outward pair.inward
    (D.balance.1.congr obs.cut.symm) pair.entropy

/-- Choose the frame before taking the slab width. Any slab measurement of
that four-momentum in this frame recovers the invariant mass. -/
theorem choose_frame {P : Four} (he : 0 < P 0) (ht : Wigner.interval P < 0) :
    ∃ A : Wigner.timeKeeping, Wigner.toMatrix A *ᵥ P = ![mass P,0,0,0] ∧
      ∀ (D : Body μ L), D.momentum = Wigner.toMatrix A *ᵥ P →
        AtRest D.momentum ∧ (D.Isolated → (∫ y, D.matter y ∂μ) = mass P) := by
  obtain ⟨A,ha⟩ := rest_frame he ht
  refine ⟨A,ha,?_⟩
  intro D hd
  have hr : AtRest D.momentum := by
    rw [hd,ha]
    exact ⟨Real.sqrt_nonneg _,rfl,rfl,rfl⟩
  refine ⟨hr,fun hi => ?_⟩
  rw [D.rest_mass hi hr,hd,frame_invariant]

end
end FromAxioms.BekensteinMass
