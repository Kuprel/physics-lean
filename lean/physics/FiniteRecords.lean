import math.FiniteRecords
import physics.SourceReconstruction

namespace Theory
noncomputable section
open StateCount Laboratory Reconstruction QuantumTheory ManyTables ManyBitPauli
open CompleteReadouts Axioms
open scoped TensorProduct

namespace FiniteRecords
open Set Matrix PairTables ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone
open QubitFromModel PairFromModel Products
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System} {T : Laboratory.Tomography F} {L : Labs T} (D : Dynamics L)

theorem grouped (a3 : ∀ k, 1 ≤ k → ∀ Q : CompleteReadouts.Complete ((observed D) k) k,
      Axioms.A3 ((observed D) k) Q.readings) (n : ℕ)
    (Q : Complete (observed D (size n)) (size n)) :
    A3 (observed D (size n)) (MeasuredRegisters.recording D n Q) := by
  intro p hp
  obtain ⟨e,he,read⟩ := a3 _ (Nat.one_le_pow _ _ (by decide)) Q
    (p ∘ (number n).symm) (fun i => hp _)
  refine ⟨e,he,fun x hx => ?_⟩
  rw [read x hx,← (number n).sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,MeasuredRegisters.outcome,
    CompleteReadouts.Complete.diagonal_re]

variable {G H : Type*} [Group G] [Group H] (s : Apparatus F G H)
  (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates s.model K)
  (J : PairWigner.Chart)

local notation "C" => s.m.reduction.chart
local notation "B" => SiteAxes.sites C (And.right s.m.reduction.shape) K J
local notation "X" => s.m.bit s.a6

include hk in
/-- The two pole readings are the two diagonal entries in either port. -/
theorem local_read (k : ℕ) (i : Fin 2) (x : (F 2).Space) :
    (X).p i x = ((B k x).val i i).re := by
  let e := Complex.reCLM.toLinearMap.comp ((Matrix.entryLinearMap ℝ ℂ i i).comp
    ((Submodule.subtype _).comp (B k).toLinearMap))
  suffices (X).p i = e from LinearMap.congr_fun this x
  apply LinearMap.ext_on (WeightedReachability.base_spans (s.m.L.tests 2).weight)
  intro z hz
  let v := ((C).coords z).2
  have eq : (C).coords z = (1,v) := CalibratedPair.unit s.m.D C s.m.calibrated hz
  have axes : blochChart.coords (B k z) = (1,labels.symm (SiteAxes.axis J k (K v))) := by
    let h : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).Nonempty :=
      ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
    let b := bitEquiv blochChart h
    let a := (LinearEquiv.refl ℝ ℝ).prodCongr ((SiteAxes.axis J k).trans labels.symm)
    change b (b.symm (a (SiteAxes.lift K ((C).coords z)))) = _
    rw [b.apply_symm_apply,eq]
    have lifted : SiteAxes.lift K (1,v) = (1,K v) := by
      change ((1 : ℝ),K.linear v + (1 : ℝ) • K 0) = _
      rw [one_smul]
      exact congrArg (fun w => ((1 : ℝ),w)) (congrFun K.toAffineMap.decomp v).symm
    rw [lifted]
    rfl
  let A := (B k z).val
  have total : (A 0 0).re + (A 1 1).re = 1 := congrArg Prod.fst axes
  have diff : (A 0 0).re - (A 1 1).re = K v (Sum.inl ()) := by
    have h := congrArg (fun t => labels t.2 (Sum.inl ())) axes
    simp only [LinearEquiv.apply_symm_apply,pole_fixed] at h
    exact h
  change (X).p i z = (A i i).re
  rw [← PairOmissions.axes s.m.D X C s.m.calibrated s.model.shared s.measured K
    hk.ball hk.pole_eq i,homog_unit C _ eq,ruleOf_apply]
  fin_cases i <;>
    simp [PairOmissions.axis,TwoBits.eval,yes,smul_dotProduct,neg_dotProduct,pole_dotProduct] <;>
    linarith

local notation "T₀" => Laboratory.tables s.m.L
local notation "O₀" => observed s.m.D

include hk in
/-- Iterate the measured binary readout, including its physical tests
and deterministic input states. -/
theorem register (n : ℕ) :
    ∃ Q : Complete (O₀ (size n)) (size n),
      ∀ i x, Q.p (number n i) x = (matrix T₀ B n x i i).re := by
  induction n with
  | zero => exact ⟨X,fun i x => local_read s K hk J 0 (i 0) x⟩
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih
    obtain ⟨u,h⟩ := s.outcomes (size n) (Nat.one_le_pow _ _ (by decide))
    let Y := JointOutcomes.joint s.m.D u Q X h
    obtain ⟨P,hP⟩ := CompleteReadouts.product Q X Y finProdFinEquiv.symm
    refine ⟨P,fun i x => ?_⟩
    let e := Q.p (number n (Fin.init i))
    let f := (X).p (i (Fin.last _))
    have op : P.p (number (n+1) i) =
        TensorProduct.dualDistrib ℝ _ _ (e ⊗ₜ[ℝ] f) ∘ₗ (lastTable T₀ n).table := by
      apply LinearMap.ext_on (WeightedReachability.base_spans (s.m.L.tests (size (n+1))).weight)
      intro z hz
      have eq := hP (number (n+1) i) ⟨z,hz⟩
      have index : (@finProdFinEquiv (size n) 2).symm (number (n+1) i) =
          (number n (Fin.init i),i (Fin.last _)) := by
        exact (@finProdFinEquiv (size n) 2).symm_apply_apply _
      rw [index] at eq
      exact eq.trans (ProductLimits.read _ e f).symm
    rw [op]
    refine (ProductLimits.read ((lastTable T₀ n).table x) e f).trans ?_
    exact split_read T₀ B n i e f (hQ _) (local_read s K hk J _ _) x

include hk in
theorem ports (a3 : ∀ k, 1 ≤ k → ∀ Q : CompleteReadouts.Complete (O₀ k) k,
      Axioms.A3 (O₀ k) Q.readings)
    (a13 : A16 T₀ O₀ B (s.model.changes K) J) :
    MeasuredRegisters.Ports s.m.D B (s.model.changes K) J := by
  choose Q hQ using register s K hk J
  exact ⟨a13,Q,fun n _ => ⟨grouped s.m.D a3 n (Q n),fun _ j => hQ n j _⟩⟩
end FiniteRecords
end
end Theory
