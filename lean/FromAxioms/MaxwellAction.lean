import FromAxioms.EinsteinForce

/-!
# The Maxwell term of the action, varied in both fields

The quadratic remainder is retained. The same density yields the Maxwell
equation when varying the potential and the electromagnetic stress when
varying the inverse metric. Work in local coordinates with an explicit
divergence term. The sign convention is δS/δA = J.
-/
namespace FromAxioms.MaxwellAction
open Matrix Curvature Maxwell FirstOrderAction PalatiniVariation
noncomputable section
variable {n : ℕ} {A : Type*} [CommRing A]

theorem trace_pair (X Y : Mat n A) : pair X Y = (Xᵀ * Y).trace := by
  rw [pair,sum_mul_eq_trace,← trace_transpose,transpose_mul,transpose_transpose,trace_mul_comm]

theorem contraction (gi F : Mat n A) (hi : giᵀ = gi) :
    invariant gi F = pair F (gi * F * gi) := by
  simp only [invariant,trace_pair,hi,mul_assoc]

theorem field_increment (gi F H : Mat n A) (hi : giᵀ = gi) :
    invariant gi (F+H) =
      invariant gi F + 2 * pair H (gi * F * gi) + invariant gi H := by
  have h : pair F (gi * H * gi) = pair H (gi * F * gi) := by
    rw [pair_comm,trace_pair,trace_pair,transpose_mul,transpose_mul,hi,mul_assoc gi (Hᵀ * gi),
      trace_mul_comm gi]
    simp only [mul_assoc]
  rw [contraction _ _ hi,contraction _ _ hi,contraction _ _ hi,mul_add,add_mul,
    add_pair,pair_add,pair_add,h]
  ring

theorem metric_increment (gi F B : Mat n A) (hi : giᵀ = gi) (hb : Bᵀ = B)
    (hf : Fᵀ = -F) :
    invariant (gi+B) F =
      invariant gi F + 2 * pair B (F * gi * Fᵀ) + invariant B F := by
  have h₁ : pair F (B * F * gi) = pair B (F * gi * Fᵀ) := by
    rw [trace_pair,trace_pair,hb,trace_mul_comm]
    simp only [mul_assoc]
  have h₂ : pair F (gi * F * B) = pair B (F * gi * Fᵀ) := by
    rw [trace_pair,trace_pair,hb,← mul_assoc,trace_mul_comm _ B,hf]
    simp only [mul_assoc,mul_neg,neg_mul]
  rw [contraction _ _ (by rw [transpose_add,hi,hb]),contraction _ _ hi,contraction _ _ hb,
    add_mul,add_mul,mul_add,mul_add,pair_add,pair_add,pair_add,h₁,h₂]
  ring

variable [Algebra ℝ A] (δ : Fin n → Derivation ℝ A A) (Γ : Conn n A)
  (g gi : Mat n A) (s : A)

def density (P : Fin n → A) := (-1/4 : ℝ) • (s * invariant gi (fieldStrength δ P))

theorem gauge (hδ : Commuting δ) (P : Fin n → A) (χ : A) :
    density δ gi s (P + grad δ χ) = density δ gi s P := by
  rw [density,gauge_invariant δ hδ,density]

/-- Vary both the inverse metric in the contraction and the volume factor.
The two terms together give precisely the stress used in the force law. -/
theorem metric_stress (F B : Mat n A) :
    (-1/4 : ℝ) • (s * (2 * pair B (F * gi * Fᵀ)) -
      (1/2 : ℝ) • (s * pair B g) * invariant gi F) =
    (-1/2 : ℝ) • (s * pair B (stress g gi F)) := by
  rw [stress,pair_sub,pair_comm B (_ • g),pair_smul,pair_comm g B]
  rw [smul_mul_assoc,smul_mul_assoc,mul_sub,mul_smul_comm, two_mul,mul_add,
    show s * (invariant gi F * pair B g) = s * pair B g * invariant gi F by ring]
  module

def flux (F : Mat n A) (Z : Fin n → A) :=
  ∑ c, ∑ e, δ e (s * (gi * F * gi) e c * Z c)

def source (J Z : Fin n → A) := s * ∑ c, ∑ d, gi c d * J d * Z c

theorem integration (ht : TorsionFree Γ) (hg : gᵀ = g) (hi : g * gi = 1)
    (hc : Compatible δ Γ g) (hv : Volume δ Γ s) (F : Mat n A) (hf : Fᵀ = -F)
    (Z : Fin n → A) :
    flux δ gi s F Z = source gi s (Maxwell.current δ Γ gi F) Z +
      s * ∑ c, ∑ e, (gi * F * gi) e c * δ e (Z c) := by
  unfold flux source
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,raise_current δ Γ g gi ht hg hi hc F hf]
  simp only [Finset.sum_mul,Finset.mul_sum,add_mul,mul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Derivation.leibniz,smul_eq_mul,hv e]
  ring


theorem antisym_pair (U : Mat n A) (hU : Uᵀ = -U) (Z : Fin n → A) :
    pair (fieldStrength δ Z) U = 2 * ∑ c, ∑ e, U e c * δ e (Z c) := by
  have hm (c e) : U c e = - U e c := congrFun (congrFun hU e) c
  simp only [pair,fieldStrength_apply,sub_mul,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun e c => δ e (Z c) * U e c),← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [hm c e]; ring

theorem increment (ht : TorsionFree Γ) (hg : gᵀ = g) (hi : g * gi = 1)
    (hc : Compatible δ Γ g) (hv : Volume δ Γ s) (P Z : Fin n → A) :
    density δ gi s (P+Z) - density δ gi s P - density δ gi s Z =
      source gi s (Maxwell.current δ Γ gi (fieldStrength δ P)) Z -
        flux δ gi s (fieldStrength δ P) Z := by
  have hf := fieldStrength_antisymm δ P
  have ha : fieldStrength δ (P + Z) = fieldStrength δ P + fieldStrength δ Z := by
    ext i j
    simp only [fieldStrength_apply,Pi.add_apply,map_add,Matrix.add_apply]
    ring
  unfold density
  rw [ha,field_increment _ _ _ (inverse_symm g gi hg hi),
    antisym_pair _ _ (raised_antisymm g gi hg hi _ hf),
    integration δ Γ g gi s ht hg hi hc hv _ hf]
  simp only [two_mul,mul_add]
  module

/-- The equation is equivalent to local stationarity with an arbitrary
test potential after discarding precisely the displayed divergence. -/
theorem maxwell_iff (ht : TorsionFree Γ) (hg : gᵀ = g) (hi : g * gi = 1)
    (hc : Compatible δ Γ g) (hs : IsUnit s) (hv : Volume δ Γ s) (P J : Fin n → A) :
    (∀ Z, density δ gi s (P+Z) - density δ gi s P - density δ gi s Z =
      source gi s J Z - flux δ gi s (fieldStrength δ P) Z) ↔
    Maxwell.current δ Γ gi (fieldStrength δ P) = J := by
  constructor
  · intro h
    have test (c : Fin n) :
        (gi *ᵥ Maxwell.current δ Γ gi (fieldStrength δ P)) c = (gi *ᵥ J) c := by
      have hz := h (Pi.single c 1)
      rw [increment δ Γ g gi s ht hg hi hc hv,sub_left_inj] at hz
      simp only [source,← Finset.sum_mul] at hz
      simpa [Pi.single_apply,mul_ite,mulVec,dotProduct] using hs.mul_left_cancel hz
    have hi' := congrArg (fun x => g *ᵥ x) (funext test)
    simpa only [mulVec_mulVec,hi,one_mulVec] using hi'
  · intro h Z
    rw [increment δ Γ g gi s ht hg hi hc hv,h]

end
end FromAxioms.MaxwellAction

