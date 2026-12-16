import FromAxioms.RiemannSquare

/-!
# All metric traces on two Riemann factors

If t pairs of slots are contracted internally on the first curvature,
4−2t slots connect it to the other curvature. The other factor has
the same number of internal traces. The no-trace case was proved in
RiemannSquare. Here the permutations of the untraced slots include
both orders in the remaining cross-contractions.
-/
namespace FromAxioms.RicciTraces
noncomputable section
open Matrix Curvature FirstOrderAction CharacteristicForm EulerContractions
open CurvatureOrders EulerDensity

theorem patterns (s t k : ℕ) (h : 2*s+k = 4) (h' : 2*t+k = 4) :
    s = t ∧ (s = 0 ∨ s = 1 ∨ s = 2) := by omega

variable {A : Type*} [CommRing A] (q : Block A)

def traceTwo (R : Tensor A) : Block A :=
  Matrix.of fun b d => ∑ x, ∑ y, q x y * R y x b d

variable [Algebra ℝ A]

theorem skew_zero {R : Tensor A} (hr : Riemann R) (hq : qᵀ = q) : traceTwo q R = 0 := by
  ext b d
  rw [traceTwo,Matrix.of_apply,Matrix.zero_apply]
  apply eq_zero_of_eq_neg
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [hr.first x y,show q y x = q x y from congrFun (congrFun hq x) y,mul_neg]

variable (δ : J → Derivation ℝ A A) (Γ : Conn 4 A) (g : Block A)
  (hd : Commuting δ) (ht : TorsionFree Γ) (hg : gᵀ = g) (hi : g*q = 1)
  (hc : Compatible δ Γ g)

def contracted (σ : Equiv.Perm J) := traceTwo q (permute (lower δ Γ g) σ)

include hd ht hg hi hc in
theorem reduce (σ : Equiv.Perm J) :
    ∃ c : A, (c = 0 ∨ c = 1 ∨ c = -1) ∧ contracted q δ Γ g σ = c • ricci δ Γ := by
  have hr := symmetries δ Γ g hd ht hg hc
  obtain ⟨s,u,hs,he⟩ := order hr σ
  have ht' : contracted q δ Γ g σ = u • traceTwo q (view (lower δ Γ g) s) := by
    ext i j
    simp only [contracted,traceTwo,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [ht']
  cases s with
  | direct => exact ⟨0,.inl rfl,by rw [view,skew_zero q hr (inverse_symm g q hg hi),
      smul_zero,zero_smul]⟩
  | across =>
    refine ⟨u,.inr hs,congrArg (u • ·) ?_⟩
    ext i j
    exact (ricci_eq_sum_lowered δ Γ g q hi i j).symm
  | twist =>
    refine ⟨u,.inr hs,congrArg (u • ·) ?_⟩
    ext i j
    exact (ricci_eq_sum_lowered δ Γ g q hi j i).symm.trans (ricci_symm δ Γ g q hd ht hg hi hc j i)

def oneTrace (σ τ : Equiv.Perm J) :=
  pair (q * contracted q δ Γ g σ * q) (contracted q δ Γ g τ)

def twoTraces (σ τ : Equiv.Perm J) :=
  pair q (contracted q δ Γ g σ) * pair q (contracted q δ Γ g τ)

include hd ht hg hi hc in
theorem traced (σ τ : Equiv.Perm J) :
    ∃ c : A, (c = 0 ∨ c = 1 ∨ c = -1) ∧
    oneTrace q δ Γ g σ τ = c * ricciSquared δ Γ q ∧
    twoTraces q δ Γ g σ τ = c * (Curvature.scalar δ Γ q)^2 := by
  obtain ⟨x,hx,ha⟩ := reduce q δ Γ g hd ht hg hi hc σ
  obtain ⟨y,hy,hb⟩ := reduce q δ Γ g hd ht hg hi hc τ
  refine ⟨x*y,by rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp,?_,?_⟩
  · rw [oneTrace,ha,hb,Matrix.mul_smul,Matrix.smul_mul,pair_smul,pair_comm _ (y • _),
      pair_smul,pair_comm (ricci δ Γ),ricciSquared,mul_assoc x y]
  · rw [twoTraces,ha,hb,pair_comm q (x • _),pair_comm q (y • _),pair_smul,pair_smul,
      pair_comm (ricci δ Γ),show Curvature.scalar δ Γ q = pair q (ricci δ Γ) from rfl]
    ring

end
end FromAxioms.RicciTraces
