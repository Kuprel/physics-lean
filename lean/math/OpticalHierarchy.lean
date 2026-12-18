import math.OpticalNormalization

/-!
# Exact residuals for real short-wave expansions of arbitrary order
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
  (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
  (g q : Matrix (Fin n) (Fin n) A)

/-- The factors include the powers of wavelength. Differentiating a
factor of positive order produces precisely the preceding factor. -/
structure Carrier (k : Fin n → A) (c : ℕ → A) : Prop where
  leading : ∃ b, ∀ i, δ i (c 0) = b * k i
  step : ∀ m i, δ i (c (m+1)) = c m * k i

structure Matched (k : Fin n → A) (F : ℕ → Form n A) (N : ℕ) : Prop where
  first : Principal q k (F 0)
  steps : ∀ m, m < N → Next δ Γ q k (F m) (F (m+1))

def series (c : ℕ → A) (F : ℕ → Form n A) : ℕ → Form n A
  | 0 => c 0 • F 0
  | m+1 => series c F m + c (m+1) • F (m+1)

variable {k : Fin n → A} {c : ℕ → A} {F : ℕ → Form n A} {N : ℕ}

theorem Matched.lower (h : Matched δ Γ q k F N) {M} (hm : M ≤ N) :
    Matched δ Γ q k F M := ⟨h.first,fun m l => h.steps m (l.trans_le hm)⟩

theorem Matched.skew (h : Matched δ Γ q k F N) : (F N)ᵀ = -F N := by
  cases N with
  | zero => exact h.first.skew
  | succ m => exact (h.steps m (Nat.lt_succ_self _)).skew

theorem series_skew (h : Matched δ Γ q k F N) (c) :
    (series c F N)ᵀ = -series c F N := by
  induction N with
  | zero => rw [series,transpose_smul,h.skew,smul_neg]
  | succ m ih =>
    rw [series,transpose_add,ih (h.lower δ Γ q (Nat.le_succ _)),transpose_smul,
      h.skew,smul_neg,neg_add]

theorem exterior_add (U V : Form n A) i j l :
    exterior δ (U+V) i j l = exterior δ U i j l + exterior δ V i j l := by
  simp only [exterior,Matrix.add_apply,map_add]
  abel

theorem exterior_scale (U : Form n A) {x y : A} (h : ∀ i, δ i x = y * k i) i j l :
    exterior δ (x • U) i j l =
    x * exterior δ U i j l + y * exteriorSymbol k U i j l := by
  simp only [exterior,exteriorSymbol,Matrix.smul_apply,smul_eq_mul,Derivation.leibniz,h]
  ring

theorem current_scale (hs : qᵀ = q) (U : Form n A) {x y : A} (h : ∀ i, δ i x = y * k i) d :
    current δ Γ q (x • U) d = x * current δ Γ q U d + y * contract q k U d := by
  rw [contract,swap q hs k]
  simp only [current,divergence,nablaLow_smul,h,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,pair,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exterior_residual (a : Carrier δ k c) (h : Matched δ Γ q k F N) (i j l) :
    exterior δ (series c F N) i j l = c N * exterior δ (F N) i j l := by
  induction N with
  | zero =>
    obtain ⟨_,b⟩ := a.leading
    rw [series,exterior_scale δ _ b,h.first.bianchi,mul_zero,add_zero]
  | succ m ih =>
    rw [series,exterior_add,ih (h.lower δ Γ q (Nat.le_succ _)),
      exterior_scale δ _ (a.step m)]
    linear_combination c m * (h.steps m (Nat.lt_succ_self m)).bianchi i j l

theorem current_residual (hs : qᵀ = q) (a : Carrier δ k c) (h : Matched δ Γ q k F N) (d) :
    current δ Γ q (series c F N) d = c N * current δ Γ q (F N) d := by
  induction N with
  | zero =>
    obtain ⟨_,b⟩ := a.leading
    rw [series,current_scale δ Γ q hs _ b,h.first.source,mul_zero,add_zero]
  | succ m ih =>
    have add (U V : Form n A) : current δ Γ q (U+V) d =
        current δ Γ q U d + current δ Γ q V d := divergence_add ..
    rw [series,add,ih (h.lower δ Γ q (Nat.le_succ _)),
      current_scale δ Γ q hs _ (a.step m)]
    linear_combination c m * (h.steps m (Nat.lt_succ_self m)).source d


end
end Theory.FieldOptics
