import math.MaxwellTensorLaws

/-!
# Covariant derivatives and tensor densities
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

/-- The two properties of the connection used by the Maxwell operator. -/
structure VolumeConnection (μ : Scalar) where
  Γ : Event → Four → Four → Four → ℝ
  torsion : ∀ p a b c, Γ p a b c = Γ p a c b
  volume : ∀ p a, der4 a μ p = μ p * ∑ c, Γ p c c a

variable {μ : Scalar} (C : VolumeConnection μ) (U : TensorField)

/-- ∇ᵢ Uʲᵏ with two contravariant indices. -/
def VolumeConnection.derive (i j k : Four) (p : Event) :=
  der4 i (coeff U j k) p + (∑ r, C.Γ p j i r * U p r k) +
    ∑ r, C.Γ p k i r * U p j r

def VolumeConnection.divergence (k : Four) (p : Event) :=
  ∑ i, C.derive U i i k p

/-- ∇ᵢ Uⱼₖ with two covariant indices. -/
def VolumeConnection.lower (i j k : Four) (p : Event) :=
  der4 i (coeff U j k) p - (∑ r, C.Γ p r i j * U p r k) -
    ∑ r, C.Γ p r i k * U p j r

theorem covariant_exterior (hs : ∀ p, (U p)ᵀ = -U p) (p i j k) :
    C.lower U i j k p + C.lower U j k i p + C.lower U k i j p =
    exterior U i j k p := by
  have cancel (i j k) : (∑ r, C.Γ p r i j * U p k r) =
      -(∑ r, C.Γ p r j i * U p r k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by
      rw [C.torsion,show U p k r = -U p r k from
        congrArg (fun m : Tensor => m r k) (hs p),mul_neg]
  simp only [VolumeConnection.lower,exterior,Pi.add_apply]
  rw [cancel i k j,cancel j i k,cancel k j i]
  abel

theorem covariant_divergence (hμ : ContDiff ℝ ∞ μ) (hu : SmoothTensor U)
    (hs : ∀ p, (U p)ᵀ = -U p) (p k) :
    divergence4 (fun q => μ q • U q) k p = μ p * C.divergence U k p := by
  have z : (∑ i, ∑ r, C.Γ p k i r * U p i r) = 0 := by
    have e : (∑ i, ∑ r, C.Γ p k i r * U p i r) =
        -(∑ i, ∑ r, C.Γ p k i r * U p i r) := by
      refine (Finset.sum_comm (f:=fun i r => C.Γ p k i r * U p i r)).trans ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by
        rw [C.torsion p k r i,show U p r i = -U p i r from
          congrArg (fun m : Tensor => m i r) (hs p),mul_neg]
    linarith
  have tr : (∑ i, ∑ r, C.Γ p i i r * U p r k) =
      ∑ r, (∑ i, C.Γ p i i r) * U p r k := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have e (i) : coeff (fun q => μ q • U q) i k = μ * coeff U i k := rfl
  simp only [VolumeConnection.divergence,VolumeConnection.derive,Finset.sum_add_distrib,z,
    add_zero,tr,divergence4,Finset.sum_apply,e]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [der4,dir_product hμ (hu i k),← der4,C.volume]
  simp only [coeff]
  ring

/-- All four source equations and all components of the Bianchi identity,
with an ordinary current instead of its coordinate density. -/
theorem covariant_laws {F : Frame} {l ρ : Scalar} {j : Triplet}
    (V : TensorField) (J : OneForm)
    (hμ : ContDiff ℝ ∞ μ) (hp : ∀ p, μ p ≠ 0)
    (hv : SmoothTensor V) (hs : ∀ p, (V p)ᵀ = -V p)
    (hu : SmoothTensor U) (ht : ∀ p, (U p)ᵀ = -U p)
    (raised : upper F l U = fun p => μ p • V p)
    (density : ∀ i p, densityCurrent ρ j i p = μ p * J i p) :
    Laws F l j ρ U ↔
      (∀ i j k p, C.lower U i j k p + C.lower U j k i p + C.lower U k i j p = 0) ∧
      (∀ i p, C.divergence V i p = J i p) := by
  simp only [covariant_exterior C U ht]
  have e (i p) : divergence4 (upper F l U) i p = densityCurrent ρ j i p ↔
      C.divergence V i p = J i p := by
    rw [raised,covariant_divergence C V hμ hv hs,density,mul_right_inj' (hp p)]
  exact ⟨fun h => ⟨fun i j k p => congrFun (h.homogeneous i j k) p,
    fun i p => (e i p).mp (congrFun (h.source i) p)⟩,
    fun ⟨a,b⟩ => ⟨hu,ht,fun i j k => funext (a i j k),
      fun i => funext fun p => (e i p).mpr (b i p)⟩⟩


end
end Theory.CurvedMaxwell
