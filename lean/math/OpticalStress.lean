import math.OpticalPolarization

/-!
# The gauge-independent intensity is the coefficient of the null stress tensor
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
  (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
  (g q : Matrix (Fin n) (Fin n) A)

variable {k a : Fin n → A}

section
omit [Algebra ℝ A]

theorem product_entry (W : Form n A) (i j) :
    (W * q * Wᵀ) i j = pair q (W i) (W j) := by
  simp only [Matrix.mul_apply,transpose_apply,pair,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pairing_wedge (k a b : Fin n → A) (j) :
    pair q b (wedge k a j) = k j * pair q b a - a j * pair q b k := by
  simp only [pair,wedge_apply,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem stress_part (hs : qᵀ = q) (hk : pair q k k = 0) (ha : pair q k a = 0) :
    wedge k a * q * (wedge k a)ᵀ = (-intensity q a) • outer k k := by
  ext i j
  rw [product_entry,pairing_wedge,swap q hs _ a,pairing_wedge,
    swap q hs (wedge k a i) k,pairing_wedge,swap q hs a k,ha,hk,Matrix.smul_apply,
    smul_eq_mul,intensity]
  simp only [outer]
  ring

theorem null_invariant (hs : qᵀ = q) (hk : pair q k k = 0) (ha : pair q k a = 0) :
    Maxwell.invariant q (wedge k a) = 0 := by
  have t : Matrix.trace (q * outer k k) = pair q k k := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,outer,pair]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Maxwell.invariant,hs,show (wedge k a)ᵀ * q * wedge k a * q =
    (wedge k a)ᵀ * (q * (wedge k a * q)) from by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,Matrix.mul_assoc,stress_part q hs hk ha,
    mul_smul_comm,Matrix.trace_smul,t,hk,smul_zero]

end

theorem null_stress (hs : qᵀ = q) (hk : pair q k k = 0) (ha : pair q k a = 0) :
    stress g q (wedge k a) = (-intensity q a) • outer k k := by
  rw [stress,null_invariant q hs hk ha,smul_zero,zero_smul,sub_zero,stress_part q hs hk ha]

/-- Optical laws from the leading and first subleading coefficients of
the two Maxwell equations. No gauge or potential enters the hypotheses. -/
theorem geometric_optics (hd : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (S : A) {r : Fin n} (hr : IsUnit (grad δ S r)) {F H : Form n A}
    (hf : RegularWave F) (h : Principal q (grad δ S) F) (l : Next δ Γ q (grad δ S) F H) :
    let k := grad δ S
    pair q k k = 0 ∧ (∀ d, along δ Γ q k k d = 0) ∧
    (∃ a, F = wedge k a) ∧
    ∀ a, F = wedge k a →
      pair q k a = 0 ∧
      (∀ b, F = wedge k b ↔ ∃ v : A, b = a + v • k) ∧
      (∀ v : A, intensity q (a + v • k) = intensity q a) ∧
      stress g q F = (-intensity q a) • outer k k ∧
      covDiv δ Γ q (intensity q a • k) = 0 ∧
      ∀ R : A, R * R * intensity q a = 1 →
        pair q k (R • a) = 0 ∧ pair q (R • a) (R • a) = -1 ∧
        ∀ v : A, ParallelMod δ Γ q k (R • a + v • k) := by
  intro k
  have hs := inverse_symm g q hg hi
  have f := factor hr h.skew h.bianchi
  have hk := characteristic q h hf f.choose_spec
  have ray := geodesic δ Γ g q hd ht hg hi hc S hk
  refine ⟨hk,ray,f,fun a e => ?_⟩
  have ha := transverse q h hf hr e
  obtain ⟨z,t⟩ := transport_mod δ Γ g q hd ht hg hi hc S hr hf h l e
  have law := continuity δ Γ g q hg hi hc ha t
  refine ⟨ha,fun b => ?_,gauge_intensity q hs hk ha,?_,law,fun R hR => ?_⟩
  · rw [e]
    exact gauge_iff hr
  · rw [e]
    exact null_stress g q hs hk ha
  exact ⟨(normalized q hs ha hR).1,(normalized q hs ha hR).2,
    parallel_gauge δ Γ q (parallel_scale δ Γ q law t hR) ray⟩


end
end Theory.FieldOptics
