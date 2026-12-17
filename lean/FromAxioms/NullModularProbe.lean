import FromAxioms.NullPointSplit

/-!
# Modular transport of the second field

Conjugation by the actual modular unitary acts on Weyl probes by the
one-particle boost. This gives a point-split kernel with one modular
time argument, computed without a stress input.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

variable {C : Cut}

def transport (V : Space C ≃ₗᵢ[ℂ] Space C) (P : Observable C) : Observable C :=
  fun b => V.conjStarAlgEquiv (P b)

theorem transported (V : Space C ≃ₗᵢ[ℂ] Space C) (A : One →ₗᵢ[ℂ] One)
    (h : ∀ w, V (C.coherent w) = C.coherent (A w)) (e : One) :
    transport V (field C e) = field C (A e) := by
  funext b
  let L := V.toLinearIsometry.toContinuousLinearMap
  have k : L.comp (field C e b) = (field C (A e) b).comp L := by
    apply WeylConstruction.determine C.coherent C.coherent_total
    intro w
    change V (C.W _ (C.coherent w)) = C.W _ (V (C.coherent w))
    rw [C.W_apply,map_smul,h,h,C.W_apply,map_add,map_smul,
      ← A.inner_map_map ((I*b) • e) w,map_smul]
  apply ContinuousLinearMap.ext
  intro x
  rw [transport,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have j := DFunLike.congr_fun k (V.symm x)
  change V (field C e b (V.symm x)) = field C (A e) b (V (V.symm x)) at j
  rwa [V.apply_symm_apply] at j

def modular (C : Cut) (B : Region) (m t s : ℝ) : Space C ≃ₗᵢ[ℂ] Space C :=
  (B.motion C m).about t (-s)

def mixed (x : Space C) (ℏ : ℝ) (z : ℂ) (w u : ℝ)
    (V : Space C ≃ₗᵢ[ℂ] Space C) (n : ℕ) :=
  normal x (field C (probe C ℏ z w 0 n)) (transport V (field C (probe C ℏ z u 0 n)))

theorem mixed_eq (x : Space C) (B : Region) (ℏ m t b : ℝ) (z : ℂ)
    (h : ∀ᶠ n in atTop, ∀ p ∈ window z n, (B.moveBy C t).height p = C.height p + b)
    (w u s : ℝ) :
    mixed x ℏ z w u (modular C B m t s) =ᶠ[atTop]
      regulated x ℏ z w (zoom b u s) (π*s) := by
  filter_upwards [h] with n hn
  rw [mixed,modular,transported _ ((B.moveBy C t).boostAt (-s)) (B.vacuum_boost C m t (-s)),
    probe_motion C _ ℏ z u b s n hn]
  rfl

def orbit (x : Space C) (B : Region) (ℏ m t : ℝ) (z : ℂ) (u s : ℝ) :=
  deriv (fun w => limUnder atTop (mixed x ℏ z w u (modular C B m t s))) u

theorem orbit_eq {x : Space C} (B : Region) {ℏ : ℝ} (m t b : ℝ) {z : ℂ}
    (k : SmoothAt x ℏ z)
    (h : ∀ᶠ n in atTop, ∀ p ∈ window z n, (B.moveBy C t).height p = C.height p + b)
    (u s : ℝ) : orbit x B ℏ m t z u s = first x ℏ z u (zoom b u s) := by
  have e (w : ℝ) : limUnder atTop (mixed x ℏ z w u (modular C B m t s)) =
      covariance x ℏ z w (zoom b u s) :=
    ((k.limit w _ (π*s)).congr' (mixed_eq x B ℏ m t b z h w u s).symm).limUnder_eq
  simp only [orbit,first,e]

/-- The null canonical momentum paired with the infinitesimal modular
variation of the scalar. -/
def generator (x : Space C) (B : Region) (ℏ m t u : ℝ) (z : ℂ) :=
  deriv (orbit x B ℏ m t z u) 0

theorem generator_eq {x : Space C} (B : Region) {ℏ : ℝ} (m t b : ℝ) {z : ℂ}
    (k : SmoothAt x ℏ z)
    (h : ∀ᶠ n in atTop, ∀ p ∈ window z n, (B.moveBy C t).height p = C.height p + b)
    (u : ℝ) : generator x B ℏ m t u z = 2*π*((u-b) * stress x ℏ u z) := by
  have d : HasDerivAt (first x ℏ z u) (stress x ℏ u z) (zoom b u 0) := by
    rw [zoom_zero]
    exact (k.mixed u).hasDerivAt
  have j := d.comp 0 (zoom_deriv b u)
  rw [generator,show orbit x B ℏ m t z u = first x ℏ z u ∘ zoom b u from
    funext (orbit_eq B m t b k h u),j.deriv]
  ring

end
end FromAxioms.NullStress
