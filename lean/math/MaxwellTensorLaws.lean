import math.MaxwellExterior

/-!
# The complete Maxwell system in tensor and flux variables
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

def SmoothTensor (U : TensorField) := ∀ i j, ContDiff ℝ ∞ (coeff U i j)

structure Laws (F : Frame) (l : Scalar) (j : Triplet) (ρ : Scalar) (U : TensorField) :
    Prop where
  smooth : SmoothTensor U
  skew : ∀ p, (U p)ᵀ = -U p
  homogeneous : Closed U
  source : Inhomogeneous F l j ρ U

variable {F : Frame} {l ρ : Scalar} {D B j : Triplet} {U : TensorField}

theorem smooth_pair {e b : Triplet} (he : Regular e) (hb : Regular b) :
    SmoothTensor (pairField e b) := by
  rintro (a|i) (c|k)
  · cases a; cases c; exact contDiff_const
  · cases a; exact he k
  · cases c; exact (he i).neg
  change ContDiff ℝ ∞ (fun p => (unit i ⨯₃ eval3 b p) k)
  fin_cases k <;> simp [cross_apply,eval3] <;>
    exact (contDiff_const.mul (hb _)).sub (contDiff_const.mul (hb _))

theorem smooth_flux (h : SmoothTensor (field F D B)) : Regular D ∧ Regular B := by
  have he : Regular (apply3 F.G D) := fun i => h timeIdx (spaceIdx i)
  have e : apply3 (fun p => (F.W p)ᵀ) (apply3 F.G D) = apply3 F.Z D := by
    rw [F.constitutive]
    apply field_ext
    intro p
    rw [eval_apply3,eval_apply3,mulVec_mulVec,← transpose_mul,F.inv,transpose_one,one_mulVec]
  constructor
  · have hs := smooth_apply3 F.w.transpose he
    rw [e] at hs
    simpa only [F.pull] using smooth_apply3 F.w hs
  intro i
  have eq : coeff (field F D B) (spaceIdx (i+2)) (spaceIdx (i+1)) = B i :=
    funext fun _ => magnetic ..
  rw [← eq]
  exact h _ _

theorem tensor_iff (hl : ∀ p, l p ≠ 0) :
    Laws F l j ρ (field F D B) ↔ MaxwellField F j ρ D B := by
  constructor
  · intro h
    obtain ⟨hd,hb⟩ := smooth_flux h.smooth
    obtain ⟨g,a⟩ := (source_iff _ _ _ _ _ hl).mp h.source
    obtain ⟨c,f⟩ := (closed_iff _ _).mp h.homogeneous
    refine ⟨⟨hd,hb,fun p => ?_⟩,g,c⟩
    rw [EvolutionAt,a,f]
    exact ⟨rfl,rfl⟩
  intro h
  exact ⟨smooth_pair (smooth_apply3 F.smooth_G h.electric) h.magnetic,
    fun _ => skew_lowered ..,
    (closed_iff _ _).mpr ⟨h.closed,h.faraday⟩,
    (source_iff _ _ _ _ _ hl).mpr ⟨h.gauss,h.ampere⟩⟩

theorem tensor_eq (F : Frame) (D B D' B') (p) :
    field F D B p = field F D' B' p ↔
    eval3 D p = eval3 D' p ∧ eval3 B p = eval3 B' p := by
  simp only [field,pairField,eval_apply3]
  exact ⟨flux_injective (F.inv p),fun h => by rw [h.1,h.2]⟩

/-- No gauge choice or topological condition on a potential occurs in the
passage from the tensor equations to the constrained evolution problem. -/
theorem laws_iff (hl : ∀ p, l p ≠ 0) :
    Laws F l j ρ U ↔ ∃ D B, U = field F D B ∧ MaxwellField F j ρ D B := by
  constructor
  · intro h
    let d : Triplet := fun i p => electricFlux (F.Z p) (F.W p) (U p) i
    let b : Triplet := fun i p => magneticFlux (U p) i
    have he : U = field F d b := by
      funext p
      rw [field,pairField,eval_apply3]
      exact (reconstruct (F.inv p) (h.skew p)).symm
    exact ⟨d,b,he,(tensor_iff hl).mp (he ▸ h)⟩
  rintro ⟨d,b,rfl,h⟩
  exact (tensor_iff hl).mpr h

theorem gauge_laws {A : OneForm} (ha : SmoothForm A) {χ : Scalar} (hχ : ContDiff ℝ ∞ χ) :
    Laws F l j ρ (curvature (shift A χ)) ↔ Laws F l j ρ (curvature A) := by
  rw [gauge ha hχ]


end
end Theory.CurvedMaxwell
