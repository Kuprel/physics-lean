import math.WilsonNoiseWalk

/-!
# The change of a line by noise on many links

If the lines of the lower levels are close to flat fields, then independent noise of the size σ on
the links changes a line of level J in L^(2k) by at most a constant times k² σ (`walk_size`). The
constant depends only on the size of the blocks.
-/

set_option autoImplicit false

namespace Theory.WilsonNoise
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonBump Theory.WilsonSmear Theory.WilsonFrobenius
open scoped Matrix Matrix.Norms.Frobenius Theory.WilsonPairNoise
noncomputable section

variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {E : Finset Cell} {A : Finset Axis} {m : ℕ}
  {γ : Measure (Uni N)} [IsProbabilityMeasure γ] {P : Measure (Cell → G)} [IsProbabilityMeasure P]

theorem near_card (hE : ∀ l ∈ E, l.2 ∈ A ∧ ∀ c ∉ A, l.1 c = 0) (J : ℕ) (e : Cell) (S : Finset E) :
    ((S.filter fun l => e ∈ near A (home m J l.1.1)).card : ℝ) ≤
      crowd A * ((brick A m).card : ℝ)^J := by
  classical
  have a : (S.filter fun l => e ∈ near A (home m J l.1.1)).card ≤ (sources A m J E e).card := by
    refine card_le_card_of_injOn Subtype.val (fun l hl => ?_) Subtype.val_injective.injOn
    exact mem_filter.mpr ⟨l.2,(mem_filter.mp hl).2⟩
  exact_mod_cast a.trans (source_card hE J e)

omit [IsTopologicalGroup G] [T2Space G] in
/-- **The change of a line by the noise.** -/
theorem walk_size {c C : ℝ} (c0 : 0 ≤ c) (C0 : 0 ≤ C) (h : Effect A m N c C) (h2 : 2 ≤ A.card)
    (hE : ∀ l ∈ E, l.2 ∈ A ∧ ∀ c ∉ A, l.1 c = 0) (hγ : MeasurePreserving (fun g => g⁻¹) γ γ)
    {σ : ℝ} (σ0 : 0 ≤ σ) (ha : ∀ j : ℕ, 1 ≤ j → Small γ (2*j) (fun g => (g : Matrix N N ℂ) - 1) (j*σ))
    {J k : ℕ} (hk : 1 ≤ k) {e : Cell} (he : e.2 ∈ A) {W V : ℕ → ℝ} {v : ℝ}
    (hW : ∀ (S : Finset E) l, l ∉ S → ∀ i < J,
      Small (stage γ E P) (2^(J-i)*(64*k)) (strain R A m S l i) (W i))
    (hV : ∀ (S : Finset E) l, l ∉ S → ∀ i < J,
      Small (stage γ E P) (8*k) (strain R A m S l i) (V i))
    (hP : ∏ i ∈ range J, (1 + c*W i) ≤ 2) (v0 : 0 ≤ v) (hv : ∑ i ∈ range J, ratio A m^i * V i ≤ v)
    (hσ : 32*k*σ ≤ 1) (small : 2048 * ((2*m+1)^J * σ * (C * (4*(k*σ) + v))) ≤ 1) (S : Finset E) :
    Small (stage γ E P) (2*k) (stir R A m J e S) (21*crowd A*(k^2*σ)) := by
  classical
  let t : ℝ := ratio A m^J
  let x : ℝ := k*σ
  let b : ℝ := 1/2 * (4*(t^2*x^2) + 4096*(t*x^2*(C*(4*x + v))))
  let d : ℝ := 8*(t*x)
  have t0 : 0 ≤ t := pow_nonneg ratio_nonneg J
  have x0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg k) σ0
  have b0 : 0 ≤ b := by positivity
  have d0 : 0 ≤ d := by positivity
  let near' (l : E) : Prop := e ∈ near A (home m J l.1.1)
  have hf (l : E) (j : ℕ) (hj : 1 ≤ j) : Small (stage γ E P) (2*j)
      (fun ω => ‖(ω.1 l : Matrix N N ℂ) - 1‖) (j*σ) := ((ha j hj).comp (factor_law l)).norm
  have cm (S : Finset E) (l : E) : Continuous fun ω => stir R A m J e S (mirror l ω) :=
    (stir_cont J e S).comp (mirror_cont l)
  have w := Small.walk (μ := stage γ E P) (T := mirror) (mirror_law hγ) (X := stir R A m J e)
    (stir_empty J e) (fun S l hl ω => by
      rw [stir,stir,part_mirror hl]
      rfl) hk (b := fun l => if near' l then b else 0) (c := fun l => if near' l then d else 0)
    (fun S l hl => by
      split_ifs with hn
      · have z := (second_size (θ := ratio A m) c0 C0 ratio_nonneg hk (hf l) (hW S l hl) hP hσ
          (hV S l hl) hv).const_mul (by norm_num : (0:ℝ) ≤ 1/2)
        exact z.of_le (cont_strong (((((stir_cont J e _).sub (stir_cont J e S)).add
          ((cm _ l).sub (stir_cont J e S)))).const_smul (1/2 : ℝ))) fun ω => (stir_step h hE hl J he ω).2.1
      · refine Small.zero.of_eq fun ω => ?_
        obtain ⟨o1,o2⟩ := (stir_step (R := R) h hE hl J he ω).2.2 hn
        rw [o1,o2,sub_self,add_zero,smul_zero])
    (fun S l hl => by
      split_ifs with hn
      · exact (first_size (θ := ratio A m) c0 ratio_nonneg hk (hf l) (hW S l hl) hP hσ).of_le
          (cont_strong (((stir_cont J e _).sub (cm _ l)).const_smul (1/2 : ℝ)))
            fun ω => (stir_step h hE hl J he ω).1
      · refine Small.zero.of_eq fun ω => ?_
        obtain ⟨o1,o2⟩ := (stir_step (R := R) h hE hl J he ω).2.2 hn
        rw [o1,o2,sub_self,smul_zero]) S
  refine w.mono ?_
  have s1 : ∑ l ∈ S, (if near' l then b else 0) = (S.filter near').card * b := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have s2 : ∑ l ∈ S, (if near' l then d else 0)^2 = (S.filter near').card * d^2 := by
    have : ∀ l ∈ S, (if near' l then d else 0)^2 = if near' l then d^2 else 0 := fun l _ => by
      split_ifs
      · rfl
      · exact zero_pow two_ne_zero
    rw [sum_congr rfl this,← sum_filter,sum_const,nsmul_eq_mul]
  rw [s1,s2]
  have q1 : (1:ℝ) ≤ crowd A := by
    exact_mod_cast crowd_pos (card_pos.mp (by omega : 0 < A.card))
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have σ1 : σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right k1 σ0
    linarith only [this,hσ,σ0]
  exact walk_number hk (Nat.cast_nonneg _) q1 (near_card hE J e S) t0 (ratio_sq h2 J) (ratio_one J)
    σ0 σ1 (mul_nonneg C0 (by positivity)) rfl small

end
end Theory.WilsonNoise
