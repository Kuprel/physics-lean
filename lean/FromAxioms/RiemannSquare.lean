import FromAxioms.CurvatureOrders

/-!
# Two curvature factors with no internal traces

Contract all four slots of one tensor against the other. The first
Bianchi identity and antisymmetry reduce the two crossed contractions
to plus or minus one half of the usual square.
-/
namespace FromAxioms.RiemannSquare
noncomputable section
open Matrix Curvature FirstOrderAction CharacteristicForm EulerContractions EulerDensity CurvatureOrders
variable {A : Type*} [CommRing A]

def full (U R : Tensor A) :=
  ∑ k, ∑ l, ∑ i, ∑ j, U i j k l * R i j k l

theorem crossed {R U : Tensor A} (h : Riemann R)
    (hu : ∀ i j k l, U i j k l = -U i j l k) :
    2 * full U (view R .across) = full U R ∧
    2 * full U (view R .twist) = -full U R := by
  have h₁ : full U (view R .across) = full U R + full U (view R .twist) := by
    simp only [full,view,Matrix.of_apply,← Finset.sum_add_distrib,← mul_add,h.cyclic]
  have h₂ : full U (view R .twist) = -full U (view R .across) := by
    unfold full
    rw [Finset.sum_comm]
    simp only [view,Matrix.of_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hu i j l k,neg_mul]
  constructor
  · linear_combination h₁ + h₂
  · linear_combination h₂ - h₁

theorem classify {R U : Tensor A} (h : Riemann R)
    (hu : ∀ i j k l, U i j k l = -U i j l k) (σ : Equiv.Perm J) :
    ∃ c : A, (c = 2 ∨ c = -2 ∨ c = 1 ∨ c = -1) ∧
      2 * full U (permute R σ) = c * full U R := by
  obtain ⟨s,u,hs,he⟩ := order h σ
  have hh : full U (permute R σ) = u * full U (view R s) := by
    simp only [full,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hh,mul_left_comm]
  obtain ⟨h₁,h₂⟩ := crossed h hu
  cases s with
  | direct =>
    refine ⟨u*2,by rcases hs with rfl|rfl <;> simp,?_⟩
    rw [view,mul_assoc]
  | across => exact ⟨u,by tauto,by rw [h₁]⟩
  | twist => exact ⟨-u,by rcases hs with rfl|rfl <;> simp,by rw [h₂,mul_neg,neg_mul]⟩

theorem exchange (f : J → J → J → J → A) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simp_rw [Finset.sum_comm (f := fun j k => ∑ l, f _ j k l)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [Finset.sum_comm (f := fun j l => f _ j k l)]
  rw [Finset.sum_comm]

variable [Algebra ℝ A] (δ : J → Derivation ℝ A A) (Γ : Conn 4 A) (g q : Block A)

def upper : Tensor A := fun i j => Matrix.of fun k l =>
  ∑ x, ∑ y, q x i * mixed δ Γ q x y k l * q j y

theorem raising (hi : g*q = 1) (k l x y : J) :
    (∑ i, ∑ j, q x i * lower δ Γ g i j k l * q j y) = mixed δ Γ q k l x y := by
  have h : q * (g * curvature δ Γ k l) * q = mixed δ Γ q k l := by
    rw [← Matrix.mul_assoc,inverse_left g q hi,Matrix.one_mul,mixed]
  rw [← h,Matrix.mul_apply]
  simp only [lower,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem standard (hi : g*q = 1) :
    full (upper δ Γ q) (lower δ Γ g) = kretschmann δ Γ q := by
  unfold full kretschmann riemannSq
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [upper,Matrix.of_apply,Finset.sum_mul]
  rw [exchange]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← raising δ Γ g q hi k l x y,Finset.sum_mul]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem upper_skew (hδ : Commuting δ) (hg : gᵀ = g) (hi : g*q = 1)
    (hc : Compatible δ Γ g) (i j k l : J) :
    upper δ Γ q i j k l = -upper δ Γ q i j l k := by
  simp only [upper,Matrix.of_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h : mixed δ Γ q x y k l = -mixed δ Γ q x y l k :=
    congrFun (congrFun (Maxwell.raised_curvature_antisymm δ Γ g q hδ hg hi hc x y) l) k
  rw [h,mul_neg,neg_mul]

theorem no_trace (hδ : Commuting δ) (ht : TorsionFree Γ) (hg : gᵀ = g)
    (hi : g*q = 1) (hc : Compatible δ Γ g) (σ : Equiv.Perm J) :
    ∃ c : A, (c = 2 ∨ c = -2 ∨ c = 1 ∨ c = -1) ∧
    2 * full (upper δ Γ q) (permute (lower δ Γ g) σ) = c * kretschmann δ Γ q := by
  rw [← standard δ Γ g q hi]
  exact classify (symmetries δ Γ g hδ ht hg hc) (upper_skew δ Γ g q hδ hg hi hc) σ

end
end FromAxioms.RiemannSquare
