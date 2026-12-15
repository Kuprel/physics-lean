import FromAxioms.AdSGravity

/-!
# Vacuum rigidity in three spacetime dimensions

Use arbitrary coordinates and the project's curvature convention. Raising
the second index turns the Riemann tensor into two skew pairs. In dimension
three contraction is injective on these arrays. This argument needs no
diagonal metric or ansatz for the connection.
-/
namespace FromAxioms.VacuumRigidity

open Matrix Curvature
noncomputable section

abbrev I := Fin 3
abbrev Mat (A : Type*) := Matrix I I A
variable {A : Type*} [CommRing A]

theorem sum_three (f : I → A) {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ i, f i = f a + f b + f c := by
  have he : (Finset.univ : Finset I) = {a,b,c} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    unfold I at *
    omega
  rw [he, Finset.sum_insert (by simp [hab,hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

variable [Algebra ℝ A]

/-- The contraction detects every component in dimension three. There is
no need even to impose the exchange symmetry between the two pairs. -/
theorem no_kernel (T : I → I → I → I → A)
    (left : ∀ a b c d, T a b c d = -T b a c d)
    (right : ∀ a b c d, T a b c d = -T a b d c)
    (trace : ∀ b d, ∑ a, T a b a d = 0) : ∀ a b c d, T a b c d = 0 := by
  have l (a c d) := Curvature.eq_zero_of_eq_neg (left a a c d)
  have r (a b c) := Curvature.eq_zero_of_eq_neg (right a b c c)
  have flip (a b) : T a b a b = T b a b a := by
    rw [left, right b a, neg_neg]
  have pair (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      T a b a b + T a c a c = 0 := by
    have h := trace a a
    rw [sum_three _ hab hac hbc, l, zero_add, flip b a, flip c a] at h
    exact h
  have diag (a b : I) (hab : a ≠ b) : T a b a b = 0 := by
    have third : ∃ c : I, a ≠ c ∧ b ≠ c := by
      fin_cases a <;> fin_cases b <;> decide
    obtain ⟨c,hac,hbc⟩ := third
    have h1 := pair a b c hab hac hbc
    have h2 := pair b a c hab.symm hbc hac
    have h3 := pair c a b hac.symm hbc.symm hab
    rw [flip b a] at h2
    rw [flip c a, flip c b] at h3
    apply Curvature.eq_zero_of_eq_neg
    linear_combination h1 + h2 - h3
  have repeatIndex (a b d : I) : T a b a d = 0 := by
    by_cases h : a = b
    · subst b; exact l _ _ _
    by_cases e : a = d
    · subst d; exact r _ _ _
    by_cases f : b = d
    · subst d; exact diag a b h
    have ht := trace b d
    rw [sum_three _ h e f, l, r d, add_zero, add_zero] at ht
    exact ht
  intro a b c d
  by_cases hab : a = b
  · subst b; exact l _ _ _
  by_cases hcd : c = d
  · subst d; exact r _ _ _
  have overlap : a = c ∨ a = d ∨ b = c ∨ b = d := by
    unfold I at *
    omega
  rcases overlap with h | h | h | h
  · subst c; exact repeatIndex _ _ _
  · subst d; rw [right, repeatIndex, neg_zero]
  · subst c; rw [left, repeatIndex, neg_zero]
  · subst d; rw [left, right b a, repeatIndex, neg_zero, neg_zero]

/-- In dimension d+1 the curvature −1/L² fixes Λ, in any chart. -/
theorem radius {d : ℕ} [Nontrivial A] (δ : Fin (d+1) → Derivation ℝ A A)
    (Γ : Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) A)
    (g gi : Matrix (Fin (d+1)) (Fin (d+1)) A) (hg : gᵀ = g) (hi : g * gi = 1)
    (L Λ : ℝ) (hL : 0 < L)
    (hc : ∀ a b c e, curvature δ Γ c e a b =
      (-(1 : ℝ) / L^2) • ((if a = c then g e b else 0) - (if a = e then g c b else 0))) :
    einstein δ Γ g gi + Λ • g = 0 ↔ Λ = AntiDeSitter.cosmological d L := by
  have h := AntiDeSitter.vacuum_of_ricci δ Γ g gi _ (AntiDeSitter.cosmological d L)
    hg hi (AntiDeSitter.ricci_of_curvature δ Γ g _ hc hg) (by
      unfold AntiDeSitter.cosmological
      push_cast
      field_simp
      ring)
  have hn : g ≠ 0 := by
    intro he
    rw [he, zero_mul] at hi
    exact zero_ne_one hi
  constructor
  · intro ha
    exact smul_left_injective ℝ hn (add_left_cancel (ha.trans h.symm))
  · rintro rfl; exact h

/-- The constant-sectional-curvature model with one raised index. -/
def form (g : Mat A) (Λ : ℝ) (c d : I) : Mat A :=
  Matrix.of fun a b => Λ • ((if a = c then g d b else 0) - (if a = d then g c b else 0))

theorem form_trace (g : Mat A) (Λ : ℝ) (hg : gᵀ = g) (b d : I) :
    ∑ a, form g Λ a d a b = (2 * Λ) • g b d := by
  have hs : g d b = g b d := congrFun (congrFun hg b) d
  simp only [form, Matrix.of_apply, if_true, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Finset.sum_ite_eq', Finset.mem_univ, hs]
  rw [show Fintype.card I = 3 from rfl, mul_comm (2 : ℝ), mul_smul,
    two_smul]
  congr 1
  abel

theorem form_lower (g : Mat A) (Λ : ℝ) (a b c d : I) :
    (g * form g Λ c d) a b = Λ • (g a c * g d b - g a d * g c b) := by
  simp only [Matrix.mul_apply, form, Matrix.of_apply, mul_smul_comm, mul_sub, mul_ite,
    mul_zero, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem lower_skew (g : Mat A) (Λ : ℝ) (hg : gᵀ = g) (c d : I) :
    (g * form g Λ c d)ᵀ = -(g * form g Λ c d) := by
  have hs (a b : I) : g a b = g b a := congrFun (congrFun hg b) a
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, form_lower, form_lower, ← smul_neg]
  rw [hs b c, hs b d, hs d a, hs c a]
  congr 1
  ring

theorem zero_of_trace (T : I → I → Mat A) (g gi : Mat A) (hg : gᵀ = g)
    (hi : g * gi = 1) (hl : ∀ c d, (g * T c d)ᵀ = -(g * T c d))
    (hr : ∀ c d, T c d = -T d c) (ht : ∀ b d, ∑ a, T a d a b = 0) :
    ∀ c d, T c d = 0 := by
  have il := inverse_left g gi hi
  have hs := inverse_symm g gi hg hi
  have sk (c d) : (T c d * gi)ᵀ = -(T c d * gi) := by
    have he : T c d * gi = gi * (g * T c d) * gi := by rw [← Matrix.mul_assoc, il, one_mul]
    rw [he, transpose_mul, transpose_mul, hl, hs]
    simp only [mul_neg, neg_mul, Matrix.mul_assoc]
  have hz : ∀ a b c d, (T c d * gi) a b = 0 := by
    apply no_kernel (fun a b c d => (T c d * gi) a b)
    · intro a b c d
      exact congrFun (congrFun (sk c d) b) a
    · intro a b c d
      rw [hr c d, neg_mul, Matrix.neg_apply]
    · intro b d
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ht, zero_mul, Finset.sum_const_zero]
  intro c d
  have he : T c d * gi = 0 := Matrix.ext fun a b => hz a b c d
  calc
    T c d = (T c d * gi) * g := by rw [Matrix.mul_assoc, il, mul_one]
    _ = 0 := by rw [he, zero_mul]

/-- Every vacuum metric, with no stationarity or boundary conditions,
has sectional curvature Λ in three spacetime dimensions. -/
theorem vacuum_iff (δ : I → Derivation ℝ A A) (Γ : I → Mat A)
    (g gi : Mat A) (hg : gᵀ = g) (hi : g * gi = 1) (hδ : Commuting δ)
    (hc : Compatible δ Γ g) (Λ : ℝ) :
    einstein δ Γ g gi + Λ • g = 0 ↔ ∀ c d, curvature δ Γ c d = form g Λ c d := by
  rw [AdSGravity.einstein_iff_ricci δ Γ g gi hg hi Λ]
  constructor
  · intro h
    let T := fun c d => curvature δ Γ c d - form g Λ c d
    have hl (c d) : (g * T c d)ᵀ = -(g * T c d) := by
      unfold T
      rw [Matrix.mul_sub, Matrix.transpose_sub, lowered_curvature_antisymm δ Γ g hδ hg hc,
        lower_skew g _ hg, neg_sub']
    have hr (c d) : T c d = -T d c := by
      have he : form g Λ c d = -form g Λ d c := by
        ext a b
        rw [Matrix.neg_apply, form, form, Matrix.of_apply, Matrix.of_apply, ← smul_neg, neg_sub]
      unfold T
      rw [curvature_antisymm δ Γ c d, he]
      abel
    have ht (b d) : ∑ a, T a d a b = 0 := by
      simp only [T, Matrix.sub_apply, Finset.sum_sub_distrib, form_trace g Λ hg]
      exact sub_eq_zero.mpr (congrFun (congrFun h b) d)
    exact fun c d => sub_eq_zero.mp (zero_of_trace T g gi hg hi hl hr ht c d)
  · intro h
    ext b d
    simp only [ricci, h, form_trace g Λ hg, Matrix.smul_apply]

theorem negative_vacuum (δ : I → Derivation ℝ A A)
    (g gi : Mat A) (hg : gᵀ = g) (hi : g * gi = 1) (hδ : Commuting δ)
    {Λ : ℝ} (hΛ : Λ < 0)
    (vac : einstein δ (leviCivita δ g gi) g gi + Λ • g = 0) :
    ∃ L : ℝ, 0 < L ∧ Λ = -1 / L^2 ∧
      ∀ c d, curvature δ (leviCivita δ g gi) c d = form g (-1 / L^2) c d := by
  have hp : 0 < (-Λ)⁻¹ := inv_pos.mpr (neg_pos.mpr hΛ)
  have he : Λ = -1 / (Real.sqrt (-Λ)⁻¹)^2 := by
    rw [Real.sq_sqrt hp.le, div_inv_eq_mul, neg_one_mul, neg_neg]
  refine ⟨Real.sqrt (-Λ)⁻¹, Real.sqrt_pos.2 hp, he, ?_⟩
  rw [← he]
  exact (vacuum_iff δ _ g gi hg hi hδ (leviCivita_compatible δ g gi hg hi) Λ).mp vac

end
end FromAxioms.VacuumRigidity
