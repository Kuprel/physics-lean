import FromAxioms.SliceOrdinary
import FromAxioms.ComplexClock

/-!
# Moving the split in a sharp correlation

The reflected vector gives a holomorphic functional. Equality of
two splittings follows from the ordinary Euclidean state by uniqueness.
The estimate allows an arbitrary complex time in the central gap,
including every real time.
-/
namespace FromAxioms.SliceSplit
open SliceChain SliceTube SliceOrdinary
open BulkState (state)
open ScalarHamiltonian (K flow realTime)
open ScalarTransfer (Model)
open HeatWords (domain)
open FiniteTube (axis)
open SmearFourth (Weak)
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {ι : Type} [Fintype ι] {t : ℝ} {ht : Weak t} (A : Model ht)

def flip : (ι → ℂ) →L⋆[ℂ] (ι → ℂ) := -(starL ℂ).toContinuousLinearMap

theorem flip_apply (z : ι → ℂ) (i : ι) : flip z i = -conj (z i) := rfl

theorem flip_axis (s : ι → ℝ) : flip (axis s) = axis s := by
  funext i
  simp [flip_apply,axis]

theorem flip_im (z : ι → ℂ) (i : ι) : (flip z i).im = (z i).im := by
  simp [flip_apply]

theorem flip_norm (z : ι → ℂ) : ‖flip z‖ = ‖z‖ := by
  change ‖-star z‖ = _
  rw [norm_neg,norm_star]

theorem flip_mem {z : ι → ℂ} (h : z ∈ domain ι) : flip z ∈ domain ι := by
  intro i
  change (flip z i).im < 0
  rw [flip_im]
  exact h i

def dual (w : Word ι) (z : ι → ℂ) := innerSL ℂ (V A w (flip z))

theorem dual_diff (w : Word ι) : DifferentiableOn ℂ (dual A w) (domain ι) := by
  intro z h
  have a := (holomorphic A w).differentiableAt (FiniteTube.open_domain.mem_nhds (flip_mem h))
  have d := DifferentiableAt.comp_semilinear₂ (innerSL ℂ) flip (z := z) (f := V A w) a
  exact d.differentiableWithinAt

abbrev E (z : ℂ) := ComplexClock.E A z

theorem contract (z : ℂ) (x : K A) : ‖E A z x‖ ≤ ‖x‖ :=
  HeatWords.contraction (flow A) (realTime A) (SlabMoments.bounded A) _ _

open ComplexClock (imaginary real zero)

omit [Fintype ι] in
theorem label (g : Option ι) (s : ι → ℝ) (x : K A) :
    E A (fill (axis s) g) x = (flow A).T (fill s g) x := by
  cases g with
  | none => exact (zero A x).trans ((flow A).zero x).symm
  | some i => exact imaginary A (s i) _

def eval (u v : Word ι) (z : ι → ℂ) (r : ℂ) :=
  ⟪V A u (flip z), E A r (V A v z)⟫_ℂ

theorem estimate (u v : Word ι) (z : ι → ℂ) (r : ℂ) :
    ‖eval A u v z r‖ ≤ ‖V A u (flip z)‖ * ‖V A v z‖ :=
  (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left (contract A _ _) (norm_nonneg _))

theorem continuous_gap (u v : Word ι) (z : ι → ℂ) : Continuous (eval A u v z) :=
  (innerSL ℂ (V A u (flip z))).continuous.comp
    (HeatInsertions.incoming_cont (flow A) (realTime A) (V A v z))

theorem at_zero (u v : Word ι) (z : ι → ℂ) :
    eval A u v z 0 = ⟪V A u (flip z),V A v z⟫_ℂ := by rw [eval,zero]

def split (u : Word ι) (g : Option ι) (v : Word ι) (z : ι → ℂ) :=
  eval A u v z (fill z g)

theorem analytic (u : Word ι) (g : Option ι) (v : Word ι) :
    DifferentiableOn ℂ (split A u g v) (domain ι) := by
  have h : DifferentiableOn ℂ (fun z => E A (fill z g) (V A v z)) (domain ι) := by
    cases g with
    | none => exact (E A 0).differentiable.comp_differentiableOn (holomorphic A v)
    | some i =>
      intro z hz
      have e := (holomorphic A v).differentiableAt (FiniteTube.open_domain.mem_nhds hz)
      have a := (differentiableAt_apply i z).prodMk e
      have d := (HeatWords.joint (flow A) (realTime A) (SlabMoments.bounded A)
        (ScalarHamiltonian.generates A) (z i,V A v z) (hz i)).comp z a
      exact d.differentiableWithinAt
  exact (dual_diff A u).clm_apply h

theorem heat (u : Word ι) (g : Option ι) (v : Word ι) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i) :
    split A u g v (axis s) =
      (state ht (product ht s (-1) 0 u * product ht s 1 (fill s g) v) : ℂ) := by
  have p := fun i => (hs i).le
  rw [split,eval,flip_axis,identify A u s hs,identify A v s hs,label,euclidean,euclidean,
    SliceLift.advance A _ (nonneg p g),SliceLift.matrix,PositiveTime.symm,
    PositiveTime.pairing,mul_comm]
  have l := ((assembled ht s p u).act BulkSymmetry.mirror).trans (reflected ht s u)
  have r := ((assembled ht s p v).act (ForwardShift.tick (BulkPackets.clock (fill s g)))).trans
    (later ht s v (nonneg p g))
  exact congrArg Complex.ofReal (l.mul r).eq

theorem change_split {u v u' v' : Word ι} {g g' : Option ι}
    (q : ∀ s : ι → ℝ, (∀ i, 0 < s i) →
      state ht (product ht s (-1) 0 u * product ht s 1 (fill s g) v) =
      state ht (product ht s (-1) 0 u' * product ht s 1 (fill s g') v'))
    {z : ι → ℂ} (p : z ∈ domain ι) :
    split A u g v z = split A u' g' v' z :=
  FiniteIdentity.identity (analytic A _ _ _) (analytic A _ _ _)
    (fun s hs => by rw [heat A _ _ _ s hs,heat A _ _ _ s hs,q s hs]) p

theorem transfer (u v : Word ι) (f : BulkDistribution.Test) {z : ι → ℂ} (p : z ∈ domain ι) :
    split A ((none,f)::u) none v z = split A u none ((none,f)::v) z := by
  apply change_split A _ p
  intro s _
  simp only [product,fill,mul_zero,add_zero]
  congr 1
  ring

theorem commute (u w : Word ι) (f g : BulkDistribution.Test) {z : ι → ℂ} (p : z ∈ domain ι) :
    split A u none ((none,f)::(none,g)::w) z =
      split A u none ((none,g)::(none,f)::w) z := by
  apply change_split A _ p
  intro s _
  simp only [product,fill,mul_zero,add_zero]
  congr 1
  ring

end
end FromAxioms.SliceSplit
