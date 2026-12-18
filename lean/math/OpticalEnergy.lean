import math.OpticalDensity

/-!
# Energy variables of a two-form and its Maxwell defects
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

variable (F : Frame) (l : Scalar) (U : TensorField)

def electric : Triplet := fun i p => electricFlux (F.Z p) (F.W p) (U p) i
def magnetic : Triplet := fun i p => magneticFlux (U p) i

def state : Sextet :=
  join3 (apply3 F.Z (electric F U)) (apply3 F.Z (magnetic U))

def electricError : Triplet := fun i => divergence4 (CurvedMaxwell.upper F l U) (spaceIdx i)

def magneticError : Triplet := fun i =>
  CurvedMaxwell.exterior U timeIdx (spaceIdx (i+2)) (spaceIdx (i+1))

def defect : Sextet :=
  join3 (-(apply3 F.Z (electricError F l U))) (apply3 F.Z (magneticError U))

theorem rebuild (hs : ∀ p, (U p)ᵀ = -U p) :
    field F (electric F U) (magnetic U) = U := by
  funext p
  rw [field,pairField,eval_apply3]
  exact reconstruct (F.inv p) (hs p)

theorem regular_components (hu : SmoothTensor U) (hs : ∀ p, (U p)ᵀ = -U p) :
    Regular (electric F U) ∧ Regular (magnetic U) :=
  smooth_flux (by rwa [rebuild F U hs])

theorem state_smooth (hu : SmoothTensor U) (hs : ∀ p, (U p)ᵀ = -U p) :
    ∀ i, ContDiff ℝ ∞ (state F U i) := by
  obtain ⟨hd,hb⟩ := regular_components F U hu hs
  rintro (i|i)
  · exact smooth_apply3 F.z hd i
  exact smooth_apply3 F.z hb i

theorem error_e (hl : ∀ p, l p ≠ 0) (D B) :
    electricError F l (field F D B) = -diff T D + rot (apply3 F.G B) := by
  funext i
  rw [electricError,upper_eq F _ _ hl,div_space]
  rfl

theorem error_b (D B) :
    magneticError (field F D B) = diff T B + rot (apply3 F.G D) := by
  funext i
  rw [magneticError,field,mixed]
  rfl

theorem defect_smooth (hl : ∀ p, l p ≠ 0) (hu : SmoothTensor U) (hs : ∀ p, (U p)ᵀ = -U p) :
    ∀ i, ContDiff ℝ ∞ (defect F l U i) := by
  obtain ⟨hd,hb⟩ := regular_components F U hu hs
  rw [← rebuild F U hs,defect,error_e F l hl,error_b]
  rintro (i|i)
  · exact (smooth_apply3 F.z ((hd.diff T).neg.add (smooth_apply3 F.smooth_G hb).rot) i).neg
  exact smooth_apply3 F.z ((hb.diff T).add (smooth_apply3 F.smooth_G hd).rot) i

theorem energy_equation (hl : ∀ p, l p ≠ 0) (hu : SmoothTensor U)
    (hs : ∀ p, (U p)ᵀ = -U p) : Evolves F.operator (defect F l U) (state F U) := by
  obtain ⟨hd,hb⟩ := regular_components F U hu hs
  have b : defect F l U = join3
      (-(apply3 F.Z (-diff T (electric F U) + rot (apply3 F.G (magnetic U)))))
      (apply3 F.Z (diff T (magnetic U) + rot (apply3 F.G (electric F U)))) := by
    unfold defect
    conv_lhs => rw [← rebuild F U hs,error_e F l hl,error_b]
  rw [b,state]
  intro s
  funext p
  have step {x : Triplet} (hx : Regular x) (i) :
      (F.Z p *ᵥ eval3 (diff T x) p) i =
        (F.H p *ᵥ eval3 (apply3 F.Z x) p) i + dir T (apply3 F.Z x i) p := by
    have h := F.temporal (smooth_apply3 F.z hx) p
    rw [F.pull] at h
    exact congrFun h i
  have curl {x : Triplet} (hx : Regular x) :
      F.Z p *ᵥ eval3 (rot (apply3 F.G x)) p = F.crossTerm (apply3 F.Z x) p := by
    rw [F.constitutive,F.spatial (smooth_apply3 F.z hx)]
  cases s with
  | inl i =>
    rw [Pi.add_apply,F.left_block]
    change dir T (apply3 F.Z (electric F U) i) p = _ +
      -(eval3 (apply3 F.Z (-diff T (electric F U) + rot (apply3 F.G (magnetic U)))) p i)
    rw [eval_apply3 F.Z (_ + _) p,show eval3 (-diff T (electric F U) + rot (apply3 F.G (magnetic U))) p =
      -eval3 (diff T (electric F U)) p + eval3 (rot (apply3 F.G (magnetic U))) p from rfl,
      mulVec_add,mulVec_neg,curl hb,Pi.add_apply,Pi.neg_apply,step hd]
    abel
  | inr i =>
    rw [Pi.add_apply,F.right_block]
    change dir T (apply3 F.Z (magnetic U) i) p = _ +
      eval3 (apply3 F.Z (diff T (magnetic U) + rot (apply3 F.G (electric F U)))) p i
    rw [eval_apply3 F.Z (_ + _) p,show eval3 (diff T (magnetic U) + rot (apply3 F.G (electric F U))) p =
      eval3 (diff T (magnetic U)) p + eval3 (rot (apply3 F.G (electric F U))) p from rfl,
      mulVec_add,curl hd,Pi.add_apply,step hb]
    abel


theorem apply3_scale (M : Array3) (z : Scalar) {x y : Triplet}
    (h : ∀ j, x j = z * y j) (i) : apply3 M x i = z * apply3 M y i := by
  simp only [apply3,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Chart.packet_defect (C : Chart) {S : Fn} {A : ℕ → Two} {N : ℕ} {ε : ℝ}
    (h : C.Matching S A N) (he : ε ≠ 0) (θ) (i) :
    defect C.frame C.l (tensor (packet S A N ε θ)) i =
      realize (oscillation S ε θ N) * defect C.frame C.l (tensor (A N)) i := by
  cases i with
  | inl j =>
    simp only [defect,join3,elim_inl,Pi.neg_apply,mul_neg]
    exact congrArg Neg.neg (apply3_scale _ _ (fun k => C.packet_div h he θ (spaceIdx k)) j)
  | inr j =>
    exact apply3_scale _ _ (fun k => C.packet_d h he θ timeIdx (spaceIdx (k+2)) (spaceIdx (k+1))) j

theorem exact_state (hl : ∀ p, l p ≠ 0) (h : Laws F l 0 0 U) :
    Evolves F.operator 0 (state F U) := by
  have hz : defect F l U = 0 := by
    funext i
    have e (k) : electricError F l U k = 0 := h.source (spaceIdx k)
    have b (k) : magneticError U k = 0 := h.homogeneous ..
    cases i <;> simp [defect,join3,apply3,e,b]
  rw [← hz]
  exact energy_equation F l U hl h.smooth h.skew


end
end Theory.WKB
