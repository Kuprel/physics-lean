import FromAxioms.TimeSeparable
import FromAxioms.SignalLimit

/-!
# Equality of the real time word space and the analytic sector

Test against an arbitrary vector orthogonal to the word space. The
vanishing boundary propagates into the half-plane. Resolving the test
times at one fixed depth then gives the whole tube by uniqueness.
-/
namespace FromAxioms.TimeDensity
open Filter Topology Complex Set
open TimeRealization (Space embed)
open TimeSeparable (sector)
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open SectionDecay (Tests Times Profiles q)
open SharpAnalytic (vec tube)
open FiniteTube (axis)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht) (M : Space A) {k : ℕ}

def physical := LinearMap.range (embed A M).toLinearMap

theorem closed : IsClosed (physical A M : Set (K A)) :=
  (embed A M).isometry.isClosedEmbedding.isClosed_range

theorem word (F : Tests k) : TimeVectors.vector A k F ∈ physical A M := by
  refine ⟨M.j (WightmanDomain.ket (List.ofFn F)),?_⟩
  exact (TimeRealization.embed_word A M _).trans (TimeWords.tensor A F)

theorem probe (X : K A) (g : Profiles k) :
    SharpLine.Along (fun z => ⟪X,vec A z g⟫_ℂ) := by
  intro Z h u p
  exact (innerSL ℂ X).differentiableAt.comp u ((SharpAnalytic.diff_vec A p g).comp u (h u))

theorem orthogonal {X : K A} (b : X ∈ (physical A M)ᗮ) (g : Profiles k) :
    EqOn (fun z => ⟪X,vec A z g⟫_ℂ) (fun _ => 0) (tube k) := by
  have e (F : Tests k) (x : ℝ) :
      ⟪X,TimeVectors.vector A k (SignalEdge.motion F x)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp b _ (word A M _))
  have v (F : Tests k) :
      EqOn (SignalEdge.projected A X F) (fun _ => 0) HeatBoundary.lower :=
    (SignalEdge.projected_law A X F).zero (e F)
  refine SharpLine.horizontal (probe A X g) (SharpLine.const 0) one_pos fun s => ?_
  let F := SharpBoost.adjusted s 0 (fun i => SliceMaps.choose (g i))
  have j : q s F = g := by
    unfold F
    rw [SharpBoost.q_adjusted]
    exact funext fun i => Subtype.ext (SliceMaps.section_choose (g i))
  have a := SignalLimit.projected A X s F one_pos
  unfold SignalLimit.value at a
  rw [j] at a
  exact tendsto_nhds_unique_of_eventuallyEq a tendsto_const_nhds (Eventually.of_forall
    fun r => v (SignalLimit.focus s F r) (show -((1:ℝ):ℂ)*I ∈ HeatBoundary.lower from by simp [HeatBoundary.lower]))

theorem test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Submodule ℂ E} (c : IsClosed (S : Set E)) {x : E}
    (h : ∀ y ∈ Sᗮ, ⟪y,x⟫_ℂ = 0) : x ∈ S := by
  have b : x ∈ Sᗮᗮ := h
  rw [Submodule.orthogonal_orthogonal_eq_closure] at b
  change x ∈ closure (S : Set E) at b
  rwa [c.closure_eq] at b

theorem contains : sector A ≤ physical A M := by
  refine Submodule.topologicalClosure_minimal _ ?_ (closed A M)
  apply Submodule.span_le.mpr
  intro x h
  obtain ⟨k,u⟩ := mem_iUnion.mp h
  obtain ⟨⟨z,g⟩,rfl⟩ := u
  exact test (closed A M) (fun _ b => orthogonal A M b g z.property)

theorem equality : physical A M = sector A := by
  refine le_antisymm ?_ (contains A M)
  rintro _ ⟨x,rfl⟩
  exact TimeSeparable.included A M x

theorem axis_generates {S : Submodule ℂ (K A)} (c : IsClosed (S : Set (K A)))
    (h : ∀ k (s : Times k), axis s ∈ tube k → ∀ g, vec A (axis s) g ∈ S) :
    sector A ≤ S := by
  refine Submodule.topologicalClosure_minimal _ ?_ c
  apply Submodule.span_le.mpr
  intro v b
  obtain ⟨k,p⟩ := mem_iUnion.mp b
  obtain ⟨⟨z,g⟩,rfl⟩ := p
  refine test c fun x d => ?_
  refine SharpLine.vertical (probe A x g) (SharpLine.const 0) ?_ z.property
  intro s e
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp d _ (h k s e g))

end
end FromAxioms.TimeDensity
