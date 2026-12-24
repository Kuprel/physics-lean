import math.WilsonNoiseStage
import math.WilsonFrobenius

/-!
# The sum over the links with noise

The factors g_l are put on the links one after the other. The change of a line of level J in one step
is bounded by `change`, and the changes of many steps are added with `Small.walk`: the second
differences add up, and the first differences add up in quadrature. The result is the bound
`walk_size` in `WilsonNoiseSum` for the distance between the line with noise and the line without it.
-/

set_option autoImplicit false

namespace Theory.WilsonNoise
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonBump Theory.WilsonSmear Theory.WilsonFrobenius
open scoped Matrix Matrix.Norms.Frobenius Theory.WilsonPairNoise
noncomputable section

section
variable [Extra] (A : Finset Axis) (m : ℕ) (N : Type) [Fintype N] [DecidableEq N]

/-- The statement of `change` with the constants c and C. -/
def Effect (c C : ℝ) : Prop := ∀ (u v w τ : Cell → Uni N) (g : Uni N) (l : Cell),
  l.2 ∈ A → (∀ c ∉ A, l.1 c = 0) → u l = τ l → v l = τ l * g → w l = τ l * g⁻¹ →
  (∀ e, e ≠ l → v e = u e ∧ w e = u e) → ∀ (J : ℕ) (e : Cell), e.2 ∈ A →
    ‖(follow A m v τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)‖ ≤
      ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ *
        grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) J ∧
    ‖(follow A m w τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)‖ ≤
      ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ *
        grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) J ∧
    ‖(follow A m v τ J e : Matrix N N ℂ) + (follow A m w τ J e : Matrix N N ℂ) -
        (2:ℝ) • (follow A m u τ J e : Matrix N N ℂ)‖ ≤
      (ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖)^2 + ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖^2 *
        (grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) J^4 *
          (C * (‖(g : Matrix N N ℂ) - 1‖ +
            ∑ i ∈ range J, ratio A m^i * unrest A m l.1 τ u v w i))) ∧
    (e ∉ near A (home m J l.1) → follow A m v τ J e = follow A m u τ J e ∧
      follow A m w τ J e = follow A m u τ J e)

variable {A m N} in
theorem effect (hm : 1 ≤ m) (h2 : 2 ≤ A.card) :
    ∃ c C : ℝ, 0 ≤ c ∧ 0 ≤ C ∧ Effect A m N c C := by
  obtain ⟨c,C,c0,C0,h⟩ := change (m := m) A N hm h2
  exact ⟨c,C,c0,C0,fun u v w τ g l h1 h2 h3 h4 h5 h6 J e he => h h1 h2 h3 h4 h5 h6 J he⟩

end

theorem walk_number {M q V t x σ D β : ℝ} {k : ℕ} (hk : 1 ≤ k) (M0 : 0 ≤ M) (hq : 1 ≤ q)
    (hM : M ≤ q * V) (t0 : 0 ≤ t) (h2 : V * t^2 ≤ 1) (h1 : V * t = β) (σ0 : 0 ≤ σ)
    (σ1 : σ ≤ 1) (D0 : 0 ≤ D) (hx : x = k * σ) (hD : 2048 * (β * σ * D) ≤ 1) :
    M * (1/2 * (4*(t^2*x^2) + 4096*(t*x^2*D))) + √((4*k+1) * (M * (8*(t*x))^2)) ≤
      21*q*(k^2*σ) := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have q0 : 0 ≤ q := zero_le_one.trans hq
  have ks : 0 ≤ (k:ℝ)^2 * σ := by positivity
  have e1 : x^2 = k^2*σ*σ := by rw [hx]; ring
  have a1 : M * (t^2 * x^2) ≤ q * (k^2*σ) := by
    calc M * (t^2 * x^2) ≤ q * V * (t^2 * x^2) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = q * x^2 * (V * t^2) := by ring
      _ ≤ q * x^2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = q * (k^2*σ) * σ := by rw [e1]; ring
      _ ≤ q * (k^2*σ) * 1 := mul_le_mul_of_nonneg_left σ1 (by positivity)
      _ = _ := mul_one _
  have a2 : 2048 * (M * (t * x^2 * D)) ≤ q * (k^2*σ) := by
    calc 2048 * (M * (t * x^2 * D)) ≤ 2048 * (q * V * (t * x^2 * D)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (by positivity)) (by norm_num)
      _ = q * (k^2*σ) * (2048 * (β * σ * D)) := by rw [← h1,e1]; ring
      _ ≤ q * (k^2*σ) * 1 := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := mul_one _
  have a3 : √((4*k+1) * (M * (8*(t*x))^2)) ≤ 18*q*(k^2*σ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have b1 : M * (8*(t*x))^2 ≤ 64*(q*x^2) := by
      calc M * (8*(t*x))^2 ≤ q * V * (8*(t*x))^2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
        _ = 64*(q*x^2) * (V * t^2) := by ring
        _ ≤ 64*(q*x^2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := mul_one _
    have b2 : (4*(k:ℝ)+1) * (M * (8*(t*x))^2) ≤ (5*k) * (64*(q*x^2)) :=
      mul_le_mul (by linarith only [k1]) b1 (by positivity) (by positivity)
    have b3 : (18*q*(k^2*σ))^2 = 324*(q*k)*(q*k*x^2) := by rw [e1]; ring
    have qk : 1 ≤ q*k := one_le_mul_of_one_le_of_one_le hq k1
    have b4 : 320*1*(q*k*x^2) ≤ 324*(q*k)*(q*k*x^2) :=
      mul_le_mul_of_nonneg_right (by linarith only [qk]) (by positivity)
    rw [b3]
    linarith only [b2,b4]
  linarith only [a1,a2,a3]

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) {E : Finset Cell} (A : Finset Axis) (m : ℕ)

/-- The change of a line of level J by the noise on the links S. -/
def stir (J : ℕ) (e : Cell) (S : Finset E) (ω : (E → Uni N) × (Cell → G)) : Matrix N N ℂ :=
  (follow A m (part R S ω) (field R ω.2) J e : Matrix N N ℂ) -
    (knits A m J (field R ω.2) e : Matrix N N ℂ)

/-- The distances from a flat field for the three fields of one step. -/
def strain (S : Finset E) (l : E) (i : ℕ) (ω : (E → Uni N) × (Cell → G)) : ℝ :=
  unrest A m l.1.1 (field R ω.2) (part R S ω) (part R (insert l S) ω)
    (part R (insert l S) (mirror l ω)) i

variable {R A m}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem stir_cont (J : ℕ) (e : Cell) (S : Finset E) : Continuous (stir R A m J e S) := by
  have cy : Continuous fun ω : (E → Uni N) × (Cell → G) => field R ω.2 :=
    (field_cont R).comp continuous_snd
  exact (continuous_subtype_val.comp ((continuous_apply e).comp (follow_cont A m (part_cont S) cy J))).sub
    (continuous_subtype_val.comp ((continuous_apply e).comp ((knits_cont A m J).comp cy)))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem stir_empty (J : ℕ) (e : Cell) (ω : (E → Uni N) × (Cell → G)) :
    stir R A m J e ∅ ω = 0 := by
  rw [stir,part_empty,follow_self,sub_self]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The bounds of `change` for one step of the sum over the links. -/
theorem stir_step {c C : ℝ} (h : Effect A m N c C) (hE : ∀ l ∈ E, l.2 ∈ A ∧ ∀ c ∉ A, l.1 c = 0)
    {S : Finset E} {l : E} (hl : l ∉ S) (J : ℕ) {e : Cell} (he : e.2 ∈ A)
    (ω : (E → Uni N) × (Cell → G)) :
    ‖(1/2 : ℝ) • (stir R A m J e (insert l S) ω - stir R A m J e (insert l S) (mirror l ω))‖ ≤
      ratio A m^J * ‖(ω.1 l : Matrix N N ℂ) - 1‖ *
        grow c ‖(ω.1 l : Matrix N N ℂ) - 1‖ (fun i => strain R A m S l i ω) J ∧
    ‖(1/2 : ℝ) • ((stir R A m J e (insert l S) ω - stir R A m J e S ω) +
        (stir R A m J e (insert l S) (mirror l ω) - stir R A m J e S ω))‖ ≤
      1/2 * ((ratio A m^J * ‖(ω.1 l : Matrix N N ℂ) - 1‖)^2 +
        ratio A m^J * ‖(ω.1 l : Matrix N N ℂ) - 1‖^2 *
          (grow c ‖(ω.1 l : Matrix N N ℂ) - 1‖ (fun i => strain R A m S l i ω) J^4 *
            (C * (‖(ω.1 l : Matrix N N ℂ) - 1‖ + ∑ i ∈ range J, ratio A m^i * strain R A m S l i ω)))) ∧
    (e ∉ near A (home m J l.1.1) → stir R A m J e (insert l S) ω = stir R A m J e S ω ∧
      stir R A m J e (insert l S) (mirror l ω) = stir R A m J e S ω) := by
  have hi : l ∈ insert l S := mem_insert_self l S
  have em : (mirror l ω).2 = ω.2 := rfl
  obtain ⟨h1,h2,h3,h4⟩ := h (part R S ω) (part R (insert l S) ω) (part R (insert l S) (mirror l ω))
    (field R ω.2) (ω.1 l) l.1 (hE l.1 l.2).1 (hE l.1 l.2).2
    (part_out fun i hi q => hl (Subtype.ext q ▸ hi)) (part_in hi)
    (by rw [part_in hi,mirror_same,em])
    (fun f hf => ⟨part_insert hf,by rw [part_insert hf,part_mirror hl]⟩) J e he
  refine ⟨?_,?_,fun hn => ?_⟩
  · have x := norm_sub_le ((follow A m (part R (insert l S) ω) (field R ω.2) J e : Matrix N N ℂ) -
      (follow A m (part R S ω) (field R ω.2) J e : Matrix N N ℂ))
        ((follow A m (part R (insert l S) (mirror l ω)) (field R ω.2) J e : Matrix N N ℂ) -
          (follow A m (part R S ω) (field R ω.2) J e : Matrix N N ℂ))
    rw [sub_sub_sub_cancel_right] at x
    rw [norm_smul,Real.norm_of_nonneg (by norm_num),stir,stir,em,sub_sub_sub_cancel_right]
    change _ ≤ ratio A m^J * ‖(ω.1 l : Matrix N N ℂ) - 1‖ * grow c ‖(ω.1 l : Matrix N N ℂ) - 1‖
      (unrest A m l.1.1 (field R ω.2) (part R S ω) (part R (insert l S) ω)
        (part R (insert l S) (mirror l ω))) J
    linarith only [x,h1,h2]
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num),stir,stir,stir,em]
    refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans h3) (by norm_num)
    congr 1
    rw [two_smul]
    abel
  · obtain ⟨o1,o2⟩ := h4 hn
    rw [stir,stir,stir,em,o1,o2]
    exact ⟨rfl,rfl⟩

end

end
end Theory.WilsonNoise
