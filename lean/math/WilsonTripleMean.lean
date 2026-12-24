import math.WilsonTriple

/-!
# Averages of jets

The unitary average of finitely many jets is a jet. Its linear part is the mean of the linear parts
(`Jet.cay`, `Jet.mid`).
-/

set_option autoImplicit false

namespace Theory.WilsonTriple
open Finset Theory.WilsonCayley Theory.WilsonUpTo
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable {D : Type*} {N : Type} [Fintype N] [DecidableEq N]

section
variable (M : Matrix N N ℂ)

/-- The resolvent of the skew part. -/
def res : Matrix N N ℂ := (1 - part M)⁻¹

theorem part_res : part M * res M = res M - 1 := by
  have h : res M - part M * res M = 1 := by
    rw [← res_left (part_skew M),res,Matrix.sub_mul,Matrix.one_mul]
  calc part M * res M = res M - (res M - part M * res M) := by abel
    _ = _ := by rw [h]

theorem cay_res : (cay M : Matrix N N ℂ) = (2:ℝ) • res M - 1 := by
  rw [cay_val,← res,part_res]
  simp only [two_smul]
  abel

theorem res_sub (M M' : Matrix N N ℂ) : res M - res M' = res M * (part M - part M') * res M' := by
  have h := res_right (part_skew M)
  have k := res_left (part_skew M')
  have e : part M - part M' = (1 - part M') - (1 - part M) := by abel
  rw [e,Matrix.mul_sub,Matrix.sub_mul]
  unfold res
  rw [h,Matrix.mul_assoc,k,Matrix.mul_one,Matrix.one_mul]

theorem norm_res_sub_one : ‖res M - 1‖ ≤ ‖part M‖ := by
  rw [← part_res]
  exact norm_mul_res (part_skew M) _

omit [Fintype N] [DecidableEq N] in
theorem part_diff (M M' : Matrix N N ℂ) :
    part M - part M' = (1/4 : ℝ) • ((M - M') - (M - M')ᴴ) := by
  simp only [part,Matrix.conjTranspose_sub,← smul_sub]
  congr 1
  abel

end

variable {A : Scale D N}

theorem up_res {M : D → Matrix N N ℂ} {f : D → Matrix N N ℂ} {g : D → ℝ} (h : UpTo f g) :
    UpTo (fun d => f d * res (M d)) g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d => (norm_mul_res (part_skew _) _).trans (h d)⟩

/-- Products with resolvents of small skew matrices. -/
theorem sandwich {M M' f : D → Matrix N N ℂ} {g : D → ℝ} (h : UpTo f g)
    (a : UpTo (fun d => res (M d) - 1) A.ε) (b : UpTo (fun d => res (M' d) - 1) A.ε) :
    UpTo (fun d => res (M d) * f d * res (M' d) - f d) fun d => A.ε d * g d :=
  ((up_res (M := M') (a.mul h)).add ((h.mul b).mono (g₂ := fun d => A.ε d * g d) fun d =>
    (mul_comm _ _).le)).congr fun d => by noncomm_ring

/-- The mean of linear parts, written with its components. -/
def mean4 {ι : Type*} (s : Finset ι) (L : ι → D → Lin N) (d : D) : Lin N :=
  (𝔼 i ∈ s, (L i d).1,𝔼 i ∈ s, (L i d).2.1,𝔼 i ∈ s, (L i d).2.2.1,𝔼 i ∈ s, (L i d).2.2.2)

omit [Fintype N] [DecidableEq N] in
theorem mean4_eq {ι : Type*} (s : Finset ι) (L : ι → D → Lin N) (d : D) :
    mean4 s L d = 𝔼 i ∈ s, L i d := by
  have f1 := map_expect (LinearMap.fst ℚ≥0 ℝ (Matrix N N ℂ × Matrix N N ℂ × Matrix N N ℂ))
    (fun i => L i d) s
  have g := map_expect (LinearMap.snd ℚ≥0 ℝ (Matrix N N ℂ × Matrix N N ℂ × Matrix N N ℂ))
    (fun i => L i d) s
  have f2 := map_expect (LinearMap.fst ℚ≥0 (Matrix N N ℂ) (Matrix N N ℂ × Matrix N N ℂ))
    (fun i => (L i d).2) s
  have g2 := map_expect (LinearMap.snd ℚ≥0 (Matrix N N ℂ) (Matrix N N ℂ × Matrix N N ℂ))
    (fun i => (L i d).2) s
  have f3 := map_expect (LinearMap.fst ℚ≥0 (Matrix N N ℂ) (Matrix N N ℂ)) (fun i => (L i d).2.2) s
  have g3 := map_expect (LinearMap.snd ℚ≥0 (Matrix N N ℂ) (Matrix N N ℂ)) (fun i => (L i d).2.2) s
  simp only [LinearMap.fst_apply,LinearMap.snd_apply] at f1 g f2 g2 f3 g3
  refine Prod.ext f1.symm (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [g,f2]; rfl
  · rw [g,g2,f3]; rfl
  · rw [g,g2,g3]; rfl

omit [Fintype N] [DecidableEq N] in
theorem mean_smul {ι : Type*} (s : Finset ι) (r : ι → ℝ) (K : Matrix N N ℂ) :
    (𝔼 i ∈ s, r i) • K = 𝔼 i ∈ s, r i • K := by
  have a := map_expect ((LinearMap.toSpanSingleton ℝ (Matrix N N ℂ) K).restrictScalars ℚ≥0) r s
  simpa using a

section
variable {ι : Type*} {s : Finset ι} {E : ι → D → Uni N × Uni N × Uni N} {L : ι → D → Lin N}

/-- The unitary average of three unitary matrices each. -/
def cay3 (s : Finset ι) (E : ι → D → Uni N × Uni N × Uni N) (d : D) : Uni N × Uni N × Uni N :=
  (cay (𝔼 i ∈ s, ((E i d).1 : Matrix N N ℂ)),cay (𝔼 i ∈ s, ((E i d).2.1 : Matrix N N ℂ)),
    cay (𝔼 i ∈ s, ((E i d).2.2 : Matrix N N ℂ)))

theorem near_mean (hs : s.Nonempty) {u : ι → D → Uni N}
    (h : ∀ i ∈ s, UpTo (fun d => (u i d : Matrix N N ℂ) - 1) A.ε) :
    UpTo (fun d => (𝔼 i ∈ s, (u i d : Matrix N N ℂ)) - 1) A.ε :=
  (UpTo.mean s h).congr fun d => by rw [expect_sub_distrib,expect_const hs]

theorem near_cay {M : D → Matrix N N ℂ} (h : UpTo (fun d => M d - 1) A.ε) :
    UpTo (fun d => (cay (M d) : Matrix N N ℂ) - 1) A.ε := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d => (norm_cay_sub_one _).trans (h d)⟩

theorem near_res {M : D → Matrix N N ℂ} (h : UpTo (fun d => M d - 1) A.ε) :
    UpTo (fun d => res (M d) - 1) A.ε := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun d => (norm_res_sub_one _).trans ?_⟩
  rw [← part_sub_one]
  exact ((norm_part _).trans (half_le_self (norm_nonneg _))).trans (h d)

/-- The first difference of the skew parts. -/
theorem half_diff {M M' P : D → Matrix N N ℂ} (a : UpTo (fun d => M d - M' d - P d) A.e1)
    (b : UpTo (fun d => P d + (P d)ᴴ) A.e1) :
    UpTo (fun d => part (M d) - part (M' d) - (1/2 : ℝ) • P d) A.e1 :=
  (((a.smul (1/4)).sub ((up_star a).smul (1/4))).sub (b.smul (1/4))).congr fun d => by
    rw [part_diff]
    simp only [Matrix.conjTranspose_sub]
    module

/-- The second difference of the skew parts. -/
theorem half_second {M M₁ M₂ Q S : D → Matrix N N ℂ} (sq : ∀ d, (Q d)ᴴ = Q d)
    (a : UpTo (fun d => M₁ d + M₂ d - (2:ℝ) • M d - Q d - S d) A.e2)
    (b : UpTo (fun d => S d + (S d)ᴴ) A.e2) :
    UpTo (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d)) - (1/2 : ℝ) • S d) A.e2 :=
  (((a.smul (1/4)).sub ((up_star a).smul (1/4))).sub (b.smul (1/4))).congr fun d => by
    rw [part_diff,part_diff]
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,sq d,
      star_trivial]
    module

/-- The first difference of the averages. -/
theorem cay_first {M M' P : D → Matrix N N ℂ} (a : UpTo (fun d => res (M d) - 1) A.ε)
    (b : UpTo (fun d => res (M' d) - 1) A.ε)
    (h : UpTo (fun d => part (M d) - part (M' d) - (1/2 : ℝ) • P d) A.e1)
    (w : UpTo (fun d => part (M d) - part (M' d)) A.w) :
    UpTo (fun d => (cay (M d) : Matrix N N ℂ) - cay (M' d) - P d) A.e1 :=
  (((sandwich w a b).smul 2).add (h.smul 2)).congr fun d => by
    have e := res_sub (M d) (M' d)
    rw [cay_res,cay_res,← e]
    module

/-- One of the two quadratic terms of the second difference. -/
theorem cay_square {M M' T : D → Matrix N N ℂ} (a : UpTo (fun d => res (M d) - 1) A.ε)
    (b : UpTo (fun d => res (M' d) - 1) A.ε) (w : UpTo (fun d => part (M d) - part (M' d)) A.w)
    (t : UpTo T A.w) (h : UpTo (fun d => part (M d) - part (M' d) - T d) fun d => A.ρ d + A.e1 d) :
    UpTo (fun d => res (M d) * ((part (M d) - part (M' d)) * res (M' d) *
      (part (M d) - part (M' d))) * res (M' d) - T d * T d) A.e2 := by
  have h1 := (sandwich ((up_res (M := M') w).mul w) a b).mono (g₂ := A.e2) fun d => by
    have c1 := mul_nonneg (A.ε0 d) (A.s0 d)
    have c2 := mul_nonneg (A.w0 d) (A.ρ0 d)
    have c3 := pow_nonneg (A.w0 d) 3
    unfold Scale.e2
    linarith only [c1,c2,c3,mul_assoc (A.ε d) (A.w d) (A.w d),pow_two (A.w d),
      congrArg (A.ε d * ·) (pow_two (A.w d))]
  have h2 := ((w.mul b).mul w).mono (g₂ := A.e2) fun d => by
    have c1 := mul_nonneg (A.ε0 d) (A.s0 d)
    have c2 := mul_nonneg (A.w0 d) (A.ρ0 d)
    have c3 := pow_nonneg (A.w0 d) 3
    unfold Scale.e2
    linarith only [c1,c2,c3,(by ring : A.w d * A.ε d * A.w d = A.ε d * A.w d^2)]
  have h3 := (h.mul w).mono (g₂ := A.e2) fun d => (mul_comm _ _).trans_le (A.cross d)
  have h4 := (t.mul h).mono (g₂ := A.e2) A.cross
  exact (((h1.add h2).add h3).add h4).congr fun d => by noncomm_ring

/-- The second difference of the averages. -/
theorem cay_second {M M₁ M₂ S T : D → Matrix N N ℂ} (a : UpTo (fun d => res (M d) - 1) A.ε)
    (a₁ : UpTo (fun d => res (M₁ d) - 1) A.ε) (a₂ : UpTo (fun d => res (M₂ d) - 1) A.ε)
    (w₁ : UpTo (fun d => part (M₁ d) - part (M d)) A.w)
    (w₂ : UpTo (fun d => part (M₂ d) - part (M d)) A.w) (t : UpTo T A.w) (b : UpTo S A.s)
    (h₁ : UpTo (fun d => part (M₁ d) - part (M d) - (1/2 : ℝ) • T d) fun d => A.ρ d + A.e1 d)
    (h₂ : UpTo (fun d => part (M₂ d) - part (M d) + (1/2 : ℝ) • T d) fun d => A.ρ d + A.e1 d)
    (y : UpTo (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d)) -
      (1/2 : ℝ) • S d) A.e2) :
    UpTo (fun d => (cay (M₁ d) : Matrix N N ℂ) + cay (M₂ d) - (2:ℝ) • (cay (M d) : Matrix N N ℂ) -
      T d * T d - S d) A.e2 := by
  have Y : UpTo (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d)))
      fun d => A.w d^2 + A.s d :=
    ((y.trans A.e2_size).add ((b.smul (1/2)).mono fun d =>
      le_add_of_nonneg_left (sq_nonneg _))).congr fun d => by abel
  have s1 := (sandwich Y a a).mono (g₂ := A.e2) fun d => (mul_comm _ _).trans_le (A.size_ε d)
  have q1 := cay_square a₁ a w₁ (t.smul (1/2)) h₁
  have q2 := cay_square a₂ a w₂ (t.smul (-(1/2))) (h₂.congr fun d => by module)
  refine ((((s1.smul 2).add (y.smul 2)).add (q1.smul 2)).add (q2.smul 2)).congr fun d => ?_
  have e1 := res_sub (M₁ d) (M d)
  have e2 := res_sub (M₂ d) (M d)
  have f1 : res (M₁ d) = res (M d) + (res (M₁ d) - res (M d)) := by abel
  have f2 : res (M₂ d) = res (M d) + (res (M₂ d) - res (M d)) := by abel
  have g1 : res (M₁ d) - res (M d) = res (M d) * (part (M₁ d) - part (M d)) * res (M d) +
      res (M₁ d) * ((part (M₁ d) - part (M d)) * res (M d) * (part (M₁ d) - part (M d))) *
        res (M d) := by
    calc _ = res (M₁ d) * (part (M₁ d) - part (M d)) * res (M d) := e1
      _ = (res (M d) + (res (M₁ d) - res (M d))) * (part (M₁ d) - part (M d)) * res (M d) := by
        rw [← f1]
      _ = _ := by
        rw [e1]
        noncomm_ring
  have g2 : res (M₂ d) - res (M d) = res (M d) * (part (M₂ d) - part (M d)) * res (M d) +
      res (M₂ d) * ((part (M₂ d) - part (M d)) * res (M d) * (part (M₂ d) - part (M d))) *
        res (M d) := by
    calc _ = res (M₂ d) * (part (M₂ d) - part (M d)) * res (M d) := e2
      _ = (res (M d) + (res (M₂ d) - res (M d))) * (part (M₂ d) - part (M d)) * res (M d) := by
        rw [← f2]
      _ = _ := by
        rw [e2]
        noncomm_ring
  have c : (cay (M₁ d) : Matrix N N ℂ) + cay (M₂ d) - (2:ℝ) • (cay (M d) : Matrix N N ℂ) =
      (2:ℝ) • (res (M₁ d) - res (M d)) + (2:ℝ) • (res (M₂ d) - res (M d)) := by
    rw [cay_res,cay_res,cay_res]
    module
  rw [c,g1,g2]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul]
  module

/-- **The average of jets.** -/
theorem Jet.cay (hs : s.Nonempty) (h : ∀ i ∈ s, Jet A (E i) (L i)) :
    Jet A (cay3 s E) (mean4 s L) := by
  have n0 := near_mean hs fun i hi => (h i hi).n0
  have n1 := near_mean hs fun i hi => (h i hi).n1
  have n2 := near_mean hs fun i hi => (h i hi).n2
  have k : UpTo (fun d => (𝔼 i ∈ s, (L i d).1) • A.K d) A.w :=
    (UpTo.mean s fun i hi => (h i hi).k).congr fun d => mean_smul s _ _
  have l1 : UpTo (fun d => (𝔼 i ∈ s, (L i d).2.1) - (𝔼 i ∈ s, (L i d).1) • A.K d) A.ρ :=
    (UpTo.mean s fun i hi => (h i hi).l1).congr fun d => by
      rw [mean_smul,← expect_sub_distrib]
  have l2 : UpTo (fun d => (𝔼 i ∈ s, (L i d).2.2.1) + (𝔼 i ∈ s, (L i d).1) • A.K d) A.ρ :=
    (UpTo.mean s fun i hi => (h i hi).l2).congr fun d => by
      rw [mean_smul,← expect_add_distrib]
  have h1 : UpTo (fun d => (𝔼 i ∈ s, (L i d).2.1) + (𝔼 i ∈ s, (L i d).2.1)ᴴ) A.e1 :=
    (UpTo.mean s fun i hi => (h i hi).h1).congr fun d => by
      rw [star_expect,← expect_add_distrib]
  have h2 : UpTo (fun d => (𝔼 i ∈ s, (L i d).2.2.1) + (𝔼 i ∈ s, (L i d).2.2.1)ᴴ) A.e1 :=
    (UpTo.mean s fun i hi => (h i hi).h2).congr fun d => by
      rw [star_expect,← expect_add_distrib]
  have h3 : UpTo (fun d => (𝔼 i ∈ s, (L i d).2.2.2) + (𝔼 i ∈ s, (L i d).2.2.2)ᴴ) A.e2 :=
    (UpTo.mean s fun i hi => (h i hi).h3).congr fun d => by
      rw [star_expect,← expect_add_distrib]
  have b : UpTo (fun d => 𝔼 i ∈ s, (L i d).2.2.2) A.s := UpTo.mean s fun i hi => (h i hi).b
  have a1 : UpTo (fun d => (𝔼 i ∈ s, ((E i d).2.1 : Matrix N N ℂ)) -
      (𝔼 i ∈ s, ((E i d).1 : Matrix N N ℂ)) - 𝔼 i ∈ s, (L i d).2.1) A.e1 :=
    (UpTo.mean s fun i hi => (h i hi).p1).congr fun d => by
      rw [expect_sub_distrib,expect_sub_distrib]
  have a2 : UpTo (fun d => (𝔼 i ∈ s, ((E i d).2.2 : Matrix N N ℂ)) -
      (𝔼 i ∈ s, ((E i d).1 : Matrix N N ℂ)) - 𝔼 i ∈ s, (L i d).2.2.1) A.e1 :=
    (UpTo.mean s fun i hi => (h i hi).p2).congr fun d => by
      rw [expect_sub_distrib,expect_sub_distrib]
  have t1 := half_diff a1 h1
  have t2 := half_diff a2 h2
  have P1 : UpTo (fun d => 𝔼 i ∈ s, (L i d).2.1) A.w :=
    ((l1.trans A.ρ_w).add k).congr fun d => by abel
  have P2 : UpTo (fun d => 𝔼 i ∈ s, (L i d).2.2.1) A.w :=
    ((l2.trans A.ρ_w).sub k).congr fun d => by abel
  have w1 := ((t1.trans A.e1_w).add (P1.smul (1/2))).congr
    (f₂ := fun d => part (𝔼 i ∈ s, ((E i d).2.1 : Matrix N N ℂ)) -
      part (𝔼 i ∈ s, ((E i d).1 : Matrix N N ℂ))) fun d => by abel
  have w2 := ((t2.trans A.e1_w).add (P2.smul (1/2))).congr
    (f₂ := fun d => part (𝔼 i ∈ s, ((E i d).2.2 : Matrix N N ℂ)) -
      part (𝔼 i ∈ s, ((E i d).1 : Matrix N N ℂ))) fun d => by abel
  have ρ1 (d : D) : A.e1 d ≤ A.ρ d + A.e1 d := le_add_of_nonneg_left (A.ρ0 d)
  have ρ2 (d : D) : A.ρ d ≤ A.ρ d + A.e1 d := le_add_of_nonneg_right (A.e1_nonneg d)
  have sq (d : D) : (𝔼 i ∈ s, ((L i d).1 • A.K d) * ((L i d).1 • A.K d))ᴴ =
      𝔼 i ∈ s, ((L i d).1 • A.K d) * ((L i d).1 • A.K d) := by
    rw [star_expect]
    refine expect_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,A.skew d]
    simp
  have q : UpTo (fun d => (𝔼 i ∈ s, ((E i d).2.1 : Matrix N N ℂ)) +
      (𝔼 i ∈ s, ((E i d).2.2 : Matrix N N ℂ)) - (2:ℝ) • (𝔼 i ∈ s, ((E i d).1 : Matrix N N ℂ)) -
        (𝔼 i ∈ s, ((L i d).1 • A.K d) * ((L i d).1 • A.K d)) - 𝔼 i ∈ s, (L i d).2.2.2) A.e2 :=
    (UpTo.mean s fun i hi => (h i hi).q).congr fun d => by
      simp only [expect_sub_distrib,expect_add_distrib,two_smul]
  exact {
    n0 := near_cay n0
    n1 := near_cay n1
    n2 := near_cay n2
    p1 := cay_first (near_res n1) (near_res n0) t1 w1
    p2 := cay_first (near_res n2) (near_res n0) t2 w2
    k := k
    l1 := l1
    l2 := l2
    b := b
    q := cay_second (T := fun d => (𝔼 i ∈ s, (L i d).1) • A.K d) (near_res n0) (near_res n1)
      (near_res n2) w1 w2 k b
      (((t1.mono ρ1).add ((l1.smul (1/2)).mono ρ2)).congr fun d => by module)
      (((t2.mono ρ1).add ((l2.smul (1/2)).mono ρ2)).congr fun d => by module)
      (half_second sq q h3)
    h1 := h1
    h2 := h2
    h3 := h3 }

/-- The averages of three families of unitary matrices with a common base point. -/
def mid3 (s : Finset ι) (o : ι) (E : ι → D → Uni N × Uni N × Uni N) (d : D) :
    Uni N × Uni N × Uni N :=
  (mid s o fun i => (E i d).1,mid s o fun i => (E i d).2.1,mid s o fun i => (E i d).2.2)

/-- **Averages with a base point.** -/
theorem Jet.mid {o : ι} (ho : o ∈ s) (h : ∀ i ∈ s, Jet A (E i) (L i)) :
    Jet A (mid3 s o E) fun d => 𝔼 i ∈ s, L i d := by
  have hs : s.Nonempty := ⟨o,ho⟩
  have a := (h o ho).mul (Jet.cay hs fun i hi => (h o ho).inv.mul (h i hi))
  have e : (fun d => L o d + mean4 s (fun i d => -L o d + L i d) d) = fun d => 𝔼 i ∈ s, L i d := by
    funext d
    rw [mean4_eq,expect_add_distrib,expect_const hs]
    abel
  rw [e] at a
  exact a

end

end
end Theory.WilsonTriple
