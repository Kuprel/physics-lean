import FromAxioms.SourceReconstruction

/-!
# Register calibration from the actual one-bit readout

The recorded effects are built by appending one bit at a time. No
agreement with matrix entries is postulated. The first measurement
selects the pole, which is fixed by both port conventions. The tensor
product rule then identifies all diagonal readings, even on correlated
preparations. A6 is used only to group the recorded outcomes.
-/
namespace FromAxioms
noncomputable section
open StateCount Laboratory Reconstruction QuantumTheory ManyTables ManyBitPauli
open CompleteReadouts SourceNode
open scoped TensorProduct

/-- A6 on the outcomes of a complete distinguishing measurement.
This is a statement about ordinary frequencies and binary groupings. -/
def SourceNode.A6.complete {F : ℕ → System} (O : Family F) : Prop :=
  ∀ n, 1 ≤ n → ∀ Q : Complete (O n) n, ∀ p : Fin n → ℝ, (∀ i, p i = 0 ∨ p i = 1) →
    ∃ e ∈ (O n).effects, ∀ x ∈ (O n).states, e x = ∑ i, p i * Q.p i x

namespace FiniteRecords
open Set Matrix PairTables ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone
open QubitFromModel PairFromModel Products
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System} {T : Laboratory.Tomography F} {L : Labs T} (D : Dynamics L)

theorem grouped (a6 : A6.complete (observed D)) (n : ℕ)
    (Q : Complete (observed D (size n)) (size n)) :
    A6 (observed D (size n)) (MeasuredRegisters.recording D n Q) := by
  intro p hp
  obtain ⟨e,he,read⟩ := a6 _ (Nat.one_le_pow _ _ (by decide)) Q
    (p ∘ (number n).symm) (fun i => hp _)
  refine ⟨e,he,fun x hx => ?_⟩
  rw [read x hx,← (number n).sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,MeasuredRegisters.outcome]

theorem pole_fixed (J : PairWigner.Chart) (k : ℕ) (v : Coord 2 → ℝ) :
    SiteAxes.axis J k v (Sum.inl ()) = v (Sum.inl ()) := by
  unfold SiteAxes.axis
  split
  · rfl
  · change (aboutPole (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (Sum.inl ()) = _
    simp [Matrix.mulVec,dotProduct,aboutPole,Fintype.sum_sum_type]

variable {I G H : Type*} [Group G] [Group H] (s : Apparatus F I G H)
  (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates s.model K)
  (J : PairWigner.Chart)

local notation "C" => s.m.reduction.chart
local notation "B" => SiteAxes.sites C (And.right s.m.reduction.shape) K J
local notation "X" => s.m.bit s.a12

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

/-- Equality on simple tensors is enough to identify the linear
reading on the entire span of joint preparations. -/
theorem split_read (T : Tables F) (b : Sites F) (n : ℕ) (i : Bits (n+2))
    (e : Module.Dual ℝ (F (size n)).Space) (f : Module.Dual ℝ (F 2).Space)
    (left : ∀ x, e x = (matrix T b n x (Fin.init i) (Fin.init i)).re)
    (right : ∀ y, f y = ((b (n+1) y).val (i (Fin.last _)) (i (Fin.last _))).re)
    (z : (F (size (n+1))).Space) :
    f (slice ((lastTable T n).table z) e) = (matrix T b (n+1) z i i).re := by
  let A := lastTable T n
  let U := LinearEquiv.ofBijective A.table ⟨System.injective _ A.separates,A.onto⟩
  let r := RegisterReadout.output (matrix T b (n+1)) i
  have eq : TensorProduct.dualDistrib ℝ _ _ (e ⊗ₜ[ℝ] f) = r ∘ₗ U.symm.toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have fact : A.table (U.symm (x ⊗ₜ[ℝ] y)) = x ⊗ₜ[ℝ] y := U.apply_symm_apply _
    change e x * f y = (matrix T b (n+1) (U.symm (x ⊗ₜ[ℝ] y)) i i).re
    have im : (matrix T b n x (Fin.init i) (Fin.init i)).im = 0 := by
      have h := congrArg Complex.im ((matrix_hermitian T b x).apply (Fin.init i) (Fin.init i))
      simp at h
      linarith
    rw [split_entry T b fact,left,right,Complex.mul_re,im,zero_mul,sub_zero]
  rw [← ProductLimits.read,eq]
  change r (U.symm (U z)) = r z
  exact congrArg r (U.symm_apply_apply z)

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
theorem ports (a6 : A6.complete O₀)
    (a14 : A14 T₀ O₀ B (s.model.changes K) J) :
    MeasuredRegisters.Ports s.m.D B (s.model.changes K) J := by
  choose Q hQ using register s K hk J
  exact ⟨a14,Q,fun n _ => ⟨grouped s.m.D a6 n (Q n),fun _ j => hQ n j _⟩⟩

end FiniteRecords
end
end FromAxioms
