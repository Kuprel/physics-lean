import math.AdSDelayTransport
import math.AdSDelayRadius

/-!
# Delayed propagation of a mass level

Starting with a sphere (t,x), at any other time u in the solution
the same amount of mass is enclosed by a sphere of radius at least
delayRadius x (A(t,x)) K |B(u)−B(t)|, subject to the small-radius
condition on that larger sphere. No extension of the solution is used.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {T t u x y K a b D σ : ℝ} (h : s.solves T)
  (p : t ∈ Icc (0:ℝ) T) (l : x ∈ interiorRadius) (r : y ∈ interiorRadius)
  (k : 0 < K) (cap : (K+2)*y^2 ≤ K-2)
  (room : delayRadius x (s.A (t,x)) K D ≤ y)
include h p l r k cap room

theorem guide_level (i : 0 ≤ a) (j : a ≤ b) (o : b ≤ T)
    (sign : σ = 1 ∨ σ = -1) (e : ∀ z ∈ Icc a b, travel s t σ z ∈ Icc (0:ℝ) D) :
    (σ = 1 → t = a → mass s t x ≤ mass s b y) ∧
    (σ = -1 → t = b → mass s t x ≤ mass s a y) := by
  let c := s.A (t,x)
  let g := guide s t σ x c K
  have w : 0 < c := pos h p (Ioo_subset_Icc_self l)
  have m := delay_mono l.1 w.le k
  have f (z) (hz : z ∈ Icc a b) : g z ∈ Icc x y :=
    ⟨(delay_zero x c K).symm.le.trans (m (e z hz).1),(m (e z hz).2).trans room⟩
  have v (z) (hz : z ∈ Icc a b) : g z ∈ interiorRadius := between l r (f z hz)
  have e₀ : g t = x := guide_start _ _ _ _ _ _
  have g₀ : mass s t x ≤ mass s t (g t) := by rw [e₀]
  have b₀ (z) (hz : z ∈ Icc a b) :
      mass s z (g z) ≤ mass s z y :=
    mass_mono h (Icc_subset_Icc i o hz) (Ioo_subset_Ico_self (v z hz))
      (Ioo_subset_Ico_self r) (f z hz).2
  have q := level_transport (M := mass s t x) h i j o sign v (guide_deriv s t σ l.1 k c)
  have d (z) (hz : z ∈ Ioo a b) :
      s.speed (z,π/2)*(factor (g z)-mass s t x) ≤
      σ * (σ * s.speed (z,π/2) * (c + K*(g z-x)/x)) * factor (g z) := by
    have a₀ := Ioo_subset_Icc_self hz
    have m₀ := v z a₀
    have j₀ := f z a₀
    have k₀ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m₀.1.le j₀.2 2)
      (by positivity : 0 ≤ K+2)).trans cap
    have u₀ := delay_geometry l m₀ j₀.1 k k₀ w.le
    have m₁ := speed_pos h (Icc_subset_Icc i o a₀) (right_mem_Icc.mpr (by positivity))
    have w₀ : σ*σ = 1 := by rcases sign with e'|e' <;> rw [e'] <;> norm_num
    rw [← mul_assoc σ,← mul_assoc σ,w₀,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left u₀ m₁.le
  constructor
  · intro s₀ t₀
    exact ((q d).1 s₀ (by rw [← t₀]; exact g₀)).trans (b₀ _ (right_mem_Icc.mpr j))
  intro s₀ t₀
  exact ((q d).2 s₀ (by rw [← t₀]; exact g₀)).trans (b₀ _ (left_mem_Icc.mpr j))

theorem delay_mass (w : u ∈ Icc (0:ℝ) T) (z : |boundaryTime s u-boundaryTime s t| ≤ D) :
    mass s t x ≤ mass s u y := by
  rcases le_total t u with e|e
  · have q (v) (j : v ∈ Icc t u) : travel s t 1 v ∈ Icc (0:ℝ) D := by
      have f := Icc_subset_Icc p.1 w.2 j
      rw [travel,one_mul]
      exact ⟨sub_nonneg.mpr (clock_mono h p f j.1),
        (sub_le_sub_right (clock_mono h f w j.2) _).trans (abs_le.mp z).2⟩
    exact (guide_level h p l r k cap room p.1 e w.2 (Or.inl rfl) q).1 rfl rfl
  have q (v) (j : v ∈ Icc u t) : travel s t (-1) v ∈ Icc (0:ℝ) D := by
    have f := Icc_subset_Icc w.1 p.2 j
    rw [travel,neg_one_mul,neg_sub]
    exact ⟨sub_nonneg.mpr (clock_mono h f p j.2),
      by linarith only [clock_mono h w f j.1,(abs_le.mp z).1]⟩
  exact (guide_level h p l r k cap room w.1 e p.2 (Or.inr rfl) q).2 rfl rfl

theorem delay_bound (w : u ∈ Icc (0:ℝ) T) (z : |boundaryTime s u-boundaryTime s t| ≤ D) :
    s.A (u,y) ≤ s.A (t,x) + K*(y-x)/x := by
  have v := delay_mass h p l r k cap room w z
  have c := (pos h p (Ioo_subset_Icc_self l)).le
  have e := (delay_zero x (s.A (t,x)) K).symm.le.trans
    ((delay_mono l.1 c k ((abs_nonneg _).trans z)).trans room)
  have a₁ := delay_geometry l r e k cap c
  rw [mass,mass] at v
  apply le_of_mul_le_mul_right _ (coeff r).1
  linarith only [v,a₁]

end
end Theory.AdSConcentration
