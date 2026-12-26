import math.SiteAxes
import math.IdleProducts

/-!
# Pair readings in the register axes

The chosen axes on the first two sites give precisely the original
two-bit chart, both for the ordinary orientation and for the reflected
one. The proof works on the full span and does not assume that the
four-level state space has already been identified.
-/
namespace Theory.PairCoordinates
noncomputable section
open StateCount PairTables QuantumCone ManyTables ManyBitPauli ThreeDimensions
open TwoBits Matrix BitCoords PairWigner PairGates QuantumReadings IdlePlacement
open scoped TensorProduct Kronecker ComplexOrder
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "W" => aboutPole (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "Q" => quantumTables 2 2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} {F : ℕ → StateCount.System} (C : WeightedChart (F 2) S)
  (hi : (interior S).Nonempty) (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : Chart)

local notation "B" => SiteAxes.sites C hi K J

theorem coherent : Coherent B := by
  intro n
  have same : SiteAxes.axis J (n+2) = SiteAxes.axis J (n+1) := by
    unfold SiteAxes.axis
    split_ifs <;> first | rfl | grind
  simp only [SiteAxes.sites,same]

theorem bit (i : ℕ) {x : (F 2).Space} {a : V} (hx : C.coords x = (1,a)) :
    blochChart.coords (B i x) = (1,labels.symm (SiteAxes.axis J i (K a))) := by
  let h : (interior (Metric.closedBall (0 : E) 1)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
  let U := bitEquiv blochChart h
  let e := (LinearEquiv.refl ℝ ℝ).prodCongr ((SiteAxes.axis J i).trans labels.symm)
  change U (U.symm (e (SiteAxes.lift K (C.coords x)))) = _
  rw [U.apply_symm_apply,hx]
  have eq : SiteAxes.lift K (1,a) = (1,K a) := by
    change ((1 : ℝ),K.linear a + (1 : ℝ) • K 0) = _
    rw [one_smul]
    exact congrArg (fun v => ((1 : ℝ),v)) (congrFun K.toAffineMap.decomp a).symm
  rw [eq]
  rfl

theorem product_orientation (ho : Orientation J) (a b : Coord 2 → ℝ) :
    J (SwapCnot.prodState a b) = SwapCnot.prodState (SiteAxes.axis J 0 a) (SiteAxes.axis J 1 b) := by
  by_cases eq : J = LinearEquiv.refl ℝ _
  · simp [eq,SiteAxes.axis]
  simp only [SiteAxes.axis,eq,or_false,ite_true,one_ne_zero,ite_false,LinearEquiv.refl_apply]
  rw [ho.resolve_left eq]
  change Turns.localPair 1 W (SwapCnot.prodState a b) = _
  rw [SwapCnot.product_turn,one_mulVec]
  rfl

variable (T : Tables F)
local notation "L" => lastTable T 0
local notation "A" => assemble T B 1

theorem tensor {x y : (F 2).Space} {z : (F 4).Space} (hz : (L).table z = x ⊗ₜ[ℝ] y) :
    (Q).table (A z) = B 0 x ⊗ₜ[ℝ] B 1 y := by
  let P := kronEquiv 2 2
  change P.symm (P (TensorProduct.congr (B 0) (B 1) ((L).table z))) = _
  rw [P.symm_apply_apply,hz,TensorProduct.congr_tmul]

theorem triple (ho : Orientation J) (z : (F 4).Space) :
    J (pairTriple C L K z) = blochPair (unpack (A z)) := by
  rw [← triple_bloch]
  suffices J.toLinearMap ∘ₗ pairTriple C L K =
      pairTriple blochChart Q labels.toAffineEquiv ∘ₗ (A).toLinearMap from
    DFunLike.congr_fun this z
  apply PairTables.product_ext C L hi
  intro a b w hw
  let U := bitEquiv C hi
  have hx : C.coords (U.symm (1,a)) = (1,a) := U.apply_symm_apply _
  have hy : C.coords (U.symm (1,b)) = (1,b) := U.apply_symm_apply _
  change J (pairTriple C L K w) = pairTriple blochChart Q labels.toAffineEquiv (A w)
  rw [pairTriple_product _ _ _ hx hy hw,pairTriple_product _ _ _
    (bit C hi K J 0 hx) (bit C hi K J 1 hy) (tensor C hi K J T hw)]
  simp only [LinearEquiv.coe_toAffineEquiv,labels.apply_symm_apply]
  exact product_orientation J ho _ _

theorem weight (z : (F 4).Space) :
    total C L z = (unpack (A z)).trace.re := by
  rw [← total_trace]
  suffices total C L = total blochChart Q ∘ₗ (A).toLinearMap from
    DFunLike.congr_fun this z
  apply PairTables.product_ext C L hi
  intro a b w hw
  let U := bitEquiv C hi
  have hx : C.coords (U.symm (1,a)) = (1,a) := U.apply_symm_apply _
  have hy : C.coords (U.symm (1,b)) = (1,b) := U.apply_symm_apply _
  let f := AffineMap.const ℝ V (1 : ℝ)
  let g := AffineMap.const ℝ E (1 : ℝ)
  change pairOdds C L w f f = pairOdds blochChart Q (A w) g g
  rw [pairOdds_product _ _ hx hy hw,pairOdds_product _ _
    (bit C hi K J 0 hx) (bit C hi K J 1 hy) (tensor C hi K J T hw)]
  rfl

theorem trace (z : (F 4).Space) :
    (unpack (A z)).trace = (total C L z : ℂ) := by
  have h := ManyBitPauli.trace_real (unpack_hermitian (A z)) Matrix.PosSemidef.one.isHermitian
  rw [Matrix.mul_one] at h
  rw [weight C hi K J T z]
  exact h.symm

theorem entry (z : (F 4).Space) (i j : Bits 2) :
    matrix T B 1 z i j = unpack (A z) (i 0,i 1) (j 0,j 1) := rfl

end
end Theory.PairCoordinates
