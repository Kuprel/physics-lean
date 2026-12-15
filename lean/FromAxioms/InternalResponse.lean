import FromAxioms.HardResponse

/-!
# Eliminating the internal fields

Allow a coupled, nonlinear internal field equation. The hard point
needs to be nonresonant only in the internal variables. The implicit
function theorem gives a local solution and shows that every continuous
solution through this point yields the same smooth readout.
-/

namespace FromAxioms.SoftShell
noncomputable section
open Filter Topology

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

structure Internal (F : E × Y → Z) (x : E) (y : Y) : Prop where
  solve : F (x, y) = 0
  smooth : ContDiffAt ℝ 2 F (x, y)
  off : (fderiv ℝ F (x, y) ∘L ContinuousLinearMap.inr ℝ E Y).IsInvertible

namespace Internal
variable {F : E × Y → Z} {x : E} {y : Y}

theorem exists_solution (h : Internal F x y) :
    ∃ r : E → Y, r x = y ∧ ContDiffAt ℝ 2 r x ∧
      ∀ᶠ a in 𝓝 x, F (a, r a) = 0 := by
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨h.smooth.implicitFunction hn h.off,
    h.smooth.implicitFunction_apply_self hn h.off,
    h.smooth.contDiffAt_implicitFunction hn h.off, ?_⟩
  exact (h.smooth.eventually_apply_implicitFunction hn h.off).mono fun _ ha =>
    ha.trans h.solve

theorem regular (h : Internal F x y) {r : E → Y} (hc : ContinuousAt r x) (hr : r x = y)
    (he : ∀ᶠ a in 𝓝 x, F (a, r a) = 0) : ContDiffAt ℝ 2 r x := by
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have ht : Tendsto (fun a => (a, r a)) (𝓝 x) (𝓝 (x, y)) :=
    tendsto_id.prodMk_nhds (hr ▸ hc.tendsto)
  apply (h.smooth.contDiffAt_implicitFunction hn h.off).congr_of_eventuallyEq
  filter_upwards [he, ht.eventually (h.smooth.eventually_apply_eq_iff_implicitFunction hn h.off)]
    with a ha hu
  exact (hu.mp (ha.trans h.solve.symm)).symm

variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, CompleteSpace (X i)] {u : ∀ i, X i}

abbrev Inputs (X : ι → Type*) := ℝ × ℝ × (∀ i, X i)

/-- The pole theorem can use the actual readout along any continuous
branch of the internal equations, with no smoothness premise on that branch. -/
def experiment {F : Inputs X × Y → Z} {y : Y} (h : Internal F (0, 0, u) y)
    {r : Inputs X → Y} (hc : ContinuousAt r (0, 0, u)) (hr : r (0, 0, u) = y)
    (he : ∀ᶠ a in 𝓝 (0, 0, u), F (a, r a) = 0) (read : Inputs X × Y → ℂ)
    (hs : ContDiffAt ℝ 2 read ((0, 0, u), y)) (H : ContinuousMultilinearMap ℂ X ℂ)
    (hb : ∀ᶠ v in 𝓝 u, read ((0, 0, v), r (0, 0, v)) = H v) : Hard u where
  read t z := read ((t, z), r (t, z))
  H := H
  base := hb
  smooth := by
    rw [← hr] at hs
    exact hs.comp (f := fun a => (a, r a)) (0, 0, u) (contDiffAt_id.prodMk (h.regular hc hr he))

/-- A resonant internal equation t y = z has response 1/t. Its source
and equation are polynomial, but the residue would be missed if only
external terms were retained. -/
theorem resonance :
    (∀ (t : ℝ), t ≠ 0 → (∀ z : ℝ, t * (z / t) = z) ∧
      HasDerivAt (fun z : ℝ => z / t) (1 / t) 0) ∧
    ¬ TreePoles.Expansion (fun t : ℝ => 1 / (t : ℂ)) 0 := by
  refine ⟨fun t ht => ⟨fun z => mul_div_cancel₀ _ ht, (hasDerivAt_id' _).div_const _⟩, ?_⟩
  intro h
  have h1 : Tendsto (fun t : ℝ => (t : ℂ) * (1 / (t : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne')).symm
  exact one_ne_zero (tendsto_nhds_unique h1 h.1)

end Internal
end
end FromAxioms.SoftShell
