import FromAxioms.TimeResolved
import FromAxioms.TimeGenerators
import FromAxioms.SchwingerClock

/-!
# Identification with the ordered reflection quotient

The physical Hilbert space and the Euclidean completion have exactly
the same image in the transfer representation. The resulting unitary
identifies the vacuum, time translations and full Hamiltonian graphs.
-/
namespace FromAxioms.TimeIdentification
open Filter Topology
open SectionDecay (Times Tests Profiles q)
open TimeRealization (Space embed)
open SmearFourth (Weak)
open SchwingerVectors (A)
open SchwingerSpace (space)
open SharpAnalytic (tube vec)
open FiniteTube (axis)
open WightmanDomain (Motion)
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius) {k : ℕ}

theorem axis_vector {s : Times k} (p : axis s ∈ tube k) (g : Profiles k) :
    vec (A ht) (axis s) g ∈ space ht hs := by
  let F := SharpBoost.adjusted s 0 (fun i => SliceMaps.choose (g i))
  have d : q s F = g := by
    unfold F
    rw [SharpBoost.q_adjusted]
    exact funext fun i => Subtype.ext (SliceMaps.section_choose _)
  let G : ℕ → Tests k := fun n i => PlaneFocus.truncate (F i) n
  have b : Tendsto G atTop (𝓝 F) := tendsto_pi_nhds.mpr fun i => PlaneFocus.tendsto (F i)
  have h : Tendsto (fun n => q s (G n)) atTop (𝓝 g) := by
    conv_rhs => rw [← d]
    have a := (tendsto_const_nhds (x := s) (f := atTop (α := ℕ))).prodMk_nhds b
    have l := (SectionDecay.joint.tendsto (s,F)).comp a
    exact l
  have a := (tendsto_const_nhds (x := axis s) (f := atTop (α := ℕ))).prodMk_nhds h
  have e := (SharpAnalytic.joint_vec (A ht) p g).tendsto.comp a
  have m (n : ℕ) := TimeResolved.resolved ht hs (G n)
    (fun i => PlaneFocus.compact (F i) n) p
  exact (SchwingerSpace.core ht hs).isClosed_topologicalClosure.mem_of_tendsto e
    (Eventually.of_forall m)

theorem equality : TimeSeparable.sector (A ht) = space ht hs :=
  le_antisymm (TimeDensity.axis_generates _ (SchwingerSpace.core ht hs).isClosed_topologicalClosure
    (fun _ _ p g => axis_vector ht hs p g)) (TimeOrdering.included ht hs)

variable {ht} (M : Space (A ht))

theorem range : TimeDensity.physical (A ht) M = space ht hs :=
  (TimeDensity.equality (A ht) M).trans (equality ht hs)

def inclusion : M.F →ₗᵢ[ℂ] space ht hs where
  toLinearMap := (embed (A ht) M).toLinearMap.codRestrict (space ht hs) fun x => by
    rw [← range hs M]
    exact ⟨x,rfl⟩
  norm_map' x := (embed (A ht) M).norm_map x

theorem onto : Function.Surjective (inclusion hs M) := by
  intro y
  have h : y.val ∈ TimeDensity.physical (A ht) M := (range hs M).ge y.property
  obtain ⟨x,e⟩ := h
  exact ⟨x,Subtype.ext e⟩

def unitary : M.F ≃ₗᵢ[ℂ] space ht hs :=
  LinearIsometryEquiv.ofSurjective (inclusion hs M) (onto hs M)

theorem read (x : M.F) : (unitary hs M x).val = embed (A ht) M x := rfl

theorem vacuum : unitary hs M (WightmanDomain.Ω M).val = SchwingerSpace.Ω ht hs := by
  apply Subtype.ext
  rw [read,TimeRealization.embed_vacuum,SchwingerSpace.identify]

variable (D : Motion M PlanePoincare)

theorem time (s : ℝ) (x : M.F) :
    unitary hs M ((TimeGenerators.evolution (A ht) M D 0).U s x) =
      (SchwingerClock.time ht hs).U s (unitary hs M x) := by
  have l := (read hs M (D.U (PlanePoincare.clock 0 s) x)).trans
    (TimeRealization.embed_time (A ht) M D s x)
  have r := (SchwingerClock.time_val ht hs s (unitary hs M x)).trans
    (congrArg ((ScalarHamiltonian.realTime (A ht)).U s) (read hs M x))
  exact Subtype.ext (l.trans r.symm)

private theorem graphs {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : Stone.Flow E) (W : Stone.Flow F) (J : E ≃ₗᵢ[ℂ] F)
    (h : ∀ s x, J (V.U s x) = W.U s (J x)) {B : F →ₗ.[ℂ] F}
    (b : Stone.generator W = B) (x y : E) :
    (x,y) ∈ (Stone.generator V).graph ↔ (J x,J y) ∈ B.graph := by
  subst B
  have inv (s : ℝ) (z : F) : J.symm (W.U s z) = V.U s (J.symm z) := by
    apply J.injective
    rw [h,J.apply_symm_apply,J.apply_symm_apply]
  refine ⟨TimeGenerators.map_graph V W J.toLinearIsometry h,fun a => ?_⟩
  have e := TimeGenerators.map_graph W V J.symm.toLinearIsometry inv a
  change (J.symm (J x),J.symm (J y)) ∈ _ at e
  rwa [J.symm_apply_apply,J.symm_apply_apply] at e

theorem generator (x y : M.F) :
    (x,y) ∈ (TimeGenerators.H (A ht) M D 0).graph ↔
      (unitary hs M x,unitary hs M y) ∈ (SchwingerSpace.H ht hs).graph :=
  graphs (TimeGenerators.evolution (A ht) M D 0) (SchwingerClock.time ht hs)
    (unitary hs M) (time hs M D) (SchwingerClock.generator ht hs) x y

end
end FromAxioms.TimeIdentification
