import FromAxioms.SchwingerPositive
import FromAxioms.SchwingerCluster
import FromAxioms.SchwingerSeparation

/-!
# Weakly interacting massive scalar on the Euclidean plane

One interval, one state and one sequence of joint tempered distributions.
The conditions are stated on real tests. Products of two blocks are
evaluated by the very same lattice limit as the continuous linear maps.

This is the Euclidean input for Osterwalder–Schrader reconstruction.
The general reconstruction theorem is not assumed as a Lean axiom.
-/
namespace FromAxioms.SchwingerAxioms
open Filter Topology MeasureTheory
open BulkDistribution (Plane Test Φ probe)
open BulkState (state)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint sample tensor seminorm)
open SchwingerFunctions (Frame move distribution value)
open SchwingerBlocks (pair Reads)
open SchwingerPositive (Future)
open GreenLimit (Rotation)
open FieldProducts (Packet ket back shifted)
open ScalarHamiltonian (H vacuum flow)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

theorem normalized (F : Joint 0) : distribution ht hs 0 F = F 0 := by
  let f : Fin 0 → Test := Fin.elim0
  have h := (SchwingerBlocks.pure ht hs f).scale (F 0)
  have u : (fun x => F 0 * tensor (fun i => f i) x) = ⇑F := by
    funext x
    simp only [tensor,Finset.prod_of_isEmpty,mul_one]
    exact congrArg F (Subsingleton.elim _ _)
  rw [u,Finset.prod_of_isEmpty,BulkState.normalized,mul_one] at h
  exact tendsto_nhds_unique (SchwingerFunctions.converges ht hs F) h

include hs in
theorem packet (u v : Packet) (s : ℝ) (h : 0 ≤ s) :
    let A := ScalarTransfer.build ht
    ⟪ket A u,(flow A).T s (ket A v)⟫_ℂ =
      (value t (pair (tensor (fun i => u.f i)) (tensor (fun i => v.f i))
        PlaneReflection.θ (s,0)) : ℂ) := by
  have p := SchwingerBlocks.pure_pair ht hs
    (fun i => PlaneReflection.reflect (u.f i)) v.f (s,0)
  have e : Reads t (pair (tensor (fun i => u.f i)) (tensor (fun i => v.f i))
      PlaneReflection.θ (s,0)) (state ht (back ht u * shifted ht v s)) := p
  exact (FieldProducts.matrix (ScalarTransfer.build ht) u v h).trans
    (congrArg Complex.ofReal (Tendsto.limUnder_eq e).symm)

/-- On products and on arbitrary joint tests, including degree zero.
The frame acts simultaneously by a permutation and a Euclidean motion. -/
structure Euclidean (S : ∀ k, Joint k →L[ℝ] ℝ) : Prop where
  unit : ∀ F : Joint 0, S 0 F = F 0
  centered : ∀ f : Test, state ht (Φ ht f) = 0
  agrees : ∀ k (f : Fin k → Test), Reads t (tensor (fun i => f i)) (state ht (∏ i, Φ ht (f i)))
  joint : ∀ k (F : Joint k), S k F = value t F
  growth : ∀ k (F : Joint k), |S k F| ≤ Real.exp 8192 * (k.factorial:ℝ)^2 * seminorm F
  invariant : ∀ k (F : Joint k) (T : Frame k), Reads t (F ∘ move T) (S k F)
  positive : ∀ {I : Type} [Fintype I] {d : I → ℕ}
    (F : ∀ i, Joint (d i)), (∀ i, Future (F i)) →
      0 ≤ ∑ i, ∑ j, value t (pair (F i) (F j) PlaneReflection.θ 0)
  cluster : ∀ {k l} (R : Rotation) (P : Joint k) (Q : Joint l),
    Tendsto (fun s : ℝ => value t (pair P Q id (FreeKernel.act R (s,0)))) atTop (𝓝 (S k P * S l Q))

theorem euclidean : Euclidean ht (distribution ht hs) where
  unit := normalized ht hs
  centered := BulkDistribution.centered ht
  agrees _ := SchwingerBlocks.pure ht hs
  joint _ _ := rfl
  growth _ := SchwingerFunctions.estimate ht hs
  invariant _ := SchwingerFunctions.covariance ht hs
  positive := SchwingerPositive.positive ht hs
  cluster := SchwingerCluster.cluster ht hs

/-- The transfer semigroup reproduces the reflected packet pairings of
the same joint lattice limit, with a unique vacuum and gap at least 1/16. -/
def Massive (t : ℝ) (ht : Weak t) : Prop :=
  let A := ScalarTransfer.build ht
  IsSelfAdjoint (H A) ∧ (vacuum A,0) ∈ (H A).graph ∧
  (∀ x, (x,0) ∈ (H A).graph → ∃ c : ℂ, x = c • vacuum A) ∧
  (∀ r ∈ Set.Ioo (0:ℝ) (1/16), (r:ℂ) ∉ EuclideanGap.spectrum (H A)) ∧
  ∀ u v : Packet, ∀ s : ℝ, 0 ≤ s →
    ⟪ket A u,(flow A).T s (ket A v)⟫_ℂ =
      (value t (pair (tensor (fun i => u.f i)) (tensor (fun i => v.f i))
        PlaneReflection.θ (s,0)) : ℂ)

include hs in
theorem massive : Massive t ht := by
  let A := ScalarTransfer.build ht
  exact ⟨HeatGenerator.self_adjoint (flow A),(ScalarHamiltonian.gap A).1,
    ScalarHamiltonian.only_vacuum A,(ScalarHamiltonian.gap A).2.2,packet ht hs⟩

open SchwingerDefect (connected cumulant)

/-- One weak interval for a massive Euclidean field and a connected
four-point distribution that is nonzero even away from equal times. -/
theorem construction : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
    ∃ hs : 2*t ≤ UniformClustering.radius,
      Euclidean ht (distribution ht hs) ∧ Massive t ht ∧
      state ht (Φ ht probe ^ 4) - 3*(state ht (Φ ht probe ^ 2))^2 < 0 ∧
      (∀ (f : Fin 4 → Test) (F : Joint 4), (∀ x, F x = ∏ i, f i (x i)) →
        cumulant ht hs F = connected ht f) ∧
      ∃ F : Joint 4, HasCompactSupport ⇑F ∧
        (∀ x ∈ tsupport F, Function.Injective (fun i => (x i).1)) ∧ cumulant ht hs F < 0 := by
  obtain ⟨d,p,w⟩ := SmearFourth.interval
  refine ⟨min d (UniformClustering.radius / 2),lt_min p (half_pos UniformClustering.radius_pos),
    fun t q => ?_⟩
  have ht := w t ⟨q.1,q.2.trans (min_le_left _ _)⟩
  have hs : 2*t ≤ UniformClustering.radius := by
    linarith only [q.2.trans (min_le_right _ _)]
  obtain ⟨F,c,u,a⟩ := SchwingerSeparation.noncontact ht hs
  exact ⟨ht,hs,euclidean ht hs,massive ht hs,BulkDistribution.nonGaussian ht,
    SchwingerDefect.identifies ht hs,F,c,u,neg_lt_zero.mpr a⟩

end
end FromAxioms.SchwingerAxioms
