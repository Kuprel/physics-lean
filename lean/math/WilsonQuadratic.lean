import math.WilsonEveryLevel
import math.WilsonFatString
import math.WilsonSharp

/-!
# The string tension is at most a constant times λ²

In every dimension d ≥ 3 and for every compact gauge group in U(N) the string tension is at most
C λ², where λ = N²/β ≤ 1/4 and C depends only on N and d (`Limit.tension_quadratic`). For SU(N) with
N ≥ 2 and d = 3 this is the power of λ which is expected.
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonFat Theory.WilsonSlip Theory.WilsonTension Theory.WilsonBeak
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

/-- The choice of the level and of the distance. -/
theorem choose_level {x η B : ℝ} (x0 : 0 < x) (hx : x ≤ η) (hB : 2 ≤ B) : ∃ J s : ℕ, 1 ≤ s ∧
    x*B^J ≤ η ∧ s*x ≤ η ∧ η^2 ≤ 2*B*(B^J*s)*x^2 := by
  have B1 : 1 < B := by linarith only [hB]
  have q1 : 1 ≤ η/x := (one_le_div x0).mpr hx
  obtain ⟨J,j1,j2⟩ := exists_nat_pow_near q1 B1
  rw [le_div_iff₀ x0] at j1
  rw [div_lt_iff₀ x0] at j2
  have s1 : 1 ≤ ⌊η/x⌋₊ := Nat.le_floor (by exact_mod_cast q1)
  have s2 : (⌊η/x⌋₊ : ℝ)*x ≤ η := by
    rw [← le_div_iff₀ x0]
    exact Nat.floor_le (zero_le_one.trans q1)
  have s3 : η ≤ 2*⌊η/x⌋₊*x := by
    have a := Nat.lt_floor_add_one (η/x)
    rw [div_lt_iff₀ x0] at a
    have b : (1:ℝ) ≤ ⌊η/x⌋₊ := by exact_mod_cast s1
    have := mul_le_mul_of_nonneg_right b x0.le
    linarith only [a,this]
  refine ⟨J,⌊η/x⌋₊,s1,by linarith only [j1],s2,?_⟩
  have η0 : 0 ≤ η := x0.le.trans hx
  calc η^2 = η*η := sq η
    _ ≤ (B^(J+1)*x)*(2*⌊η/x⌋₊*x) := mul_le_mul j2.le s3 η0 (η0.trans j2.le)
    _ = 2*B*(B^J*⌊η/x⌋₊)*x^2 := by rw [pow_succ]; ring

/-- From the bound for the loop to the bound for the string tension. -/
theorem rate_number {n t : ℝ} (hn : 1 ≤ n) {e : ℝ} (he : e^2 ≤ 1) (h : n - e^2/2 ≤ n*Real.exp (-t)) :
    t ≤ 1 := by
  by_contra k
  rw [not_le] at k
  have a : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [k])
  have b : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg,inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num
    linarith only [this]
  have c := mul_lt_mul_of_pos_left (a.trans_lt b) (zero_lt_one.trans_le hn)
  linarith only [h,c,he,hn]

/-- The bound for small x = 1/β. -/
theorem quadratic_small [Extra] (N : Type) [Fintype N] [DecidableEq N] [Nonempty N] :
    ∃ B : ℝ, 0 < B ∧ ∃ η : ℝ, 0 < η ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
      [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P → 0 < β →
      4*((Fintype.card N : ℝ)^2/β) ≤ 1 → 1/β ≤ η → tension R P * η^2 ≤ B * (1/β)^2 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 256^10 ≤ 2*m+1 :=
    ⟨256^10,(Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_succ _)⟩
  obtain ⟨C₀,c0,C₁,c1,ε,e0,lev⟩ := Limit.levels N le_rfl hm
  obtain ⟨Cb,cb,beaks⟩ := Limit.beak_small m
  obtain ⟨Cd,cd,far⟩ := slips_drag N
  let W : ℝ := 1 + 16*(Cb*C₀) + 8*(Cd*C₁)
  have W0 : 0 < W := by positivity
  have hB : (4:ℝ) ≤ 2*m+1 := by
    have : 4 ≤ 2*m+1 := le_trans (by norm_num) hm
    exact_mod_cast this
  have n1 : (1:ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  refine ⟨2*m+1,by linarith only [hB],min ε ((1/W)^2),by positivity,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h hβ small hx
  set η := min ε ((1/W)^2) with hη
  have rη : √η ≤ 1/W := (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have x0 : 0 < 1/β := by positivity
  obtain ⟨J,s,s1,h1,h2,h3⟩ := choose_level (B := 2*m+1) x0 hx (by linarith only [hB])
  have B1 : (1:ℝ) ≤ 2*m+1 := by linarith only [hB]
  have fit (i : ℕ) (hi : i ≤ J) : ((1:ℕ):ℝ)^10 * (1/β * (2*m+1)^i) ≤ ε := by
    rw [Nat.cast_one,one_pow,one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 hi) x0.le).trans
      (h1.trans (min_le_left _ _))
  have path := beaks h (A := others 1) (c := 0) (mem_others.mpr axis10.symm) (j := J) (q := 2)
    one_le_two (δ := fun i => C₀ * (((1:ℕ):ℝ)^3 * √(1/β * (2*m+1)^i))) (fun i hi c hc c' hc' =>
      (lev h hβ i).1 1 1 le_rfl (fit i hi.le) 0 c hc c' hc') 0
  have move := drag_matrix h (far h (lev h hβ J).2 (a := 1) (c := 0) axis10.symm le_rfl
    (fit J le_rfl) s)
  have loop := h.fat_string hβ small s1 path move
  have r1 : √(1/β * (2*m+1)^J) ≤ 1/W := (Real.sqrt_le_sqrt h1).trans rη
  have r2 : √|((s:ℤ):ℝ)| * √(1/β) ≤ 1/W := by
    rw [← Real.sqrt_mul (abs_nonneg _),Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg s)]
    exact (Real.sqrt_le_sqrt h2).trans rη
  have p1 : Cb * ∑ i ∈ range J, C₀ * (((1:ℕ):ℝ)^3 * √(1/β * (2*m+1)^i)) ≤ Cb*C₀*(1/W) := by
    simp only [Nat.cast_one,one_pow,one_mul]
    rw [← mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((root_sum hB J).trans r1) (by positivity)
  have p2 : Cd * C₁ * (((1:ℕ):ℝ)^3 * (√|((s:ℤ):ℝ)| * √(1/β))) ≤ Cd*C₁*(1/W) := by
    rw [Nat.cast_one,one_pow,one_mul]
    exact mul_le_mul_of_nonneg_left r2 (by positivity)
  have q1 : 0 ≤ Cb * ∑ i ∈ range J, C₀ * (((1:ℕ):ℝ)^3 * √(1/β * (2*m+1)^i)) := path.nonneg
  have q2 : 0 ≤ Cd * C₁ * (((1:ℕ):ℝ)^3 * (√|((s:ℤ):ℝ)| * √(1/β))) := move.nonneg
  have e1 : 8*(Cb*C₀*(1/W)) + 4*(Cd*C₁*(1/W)) ≤ 1 := by
    have : (8*(Cb*C₀) + 4*(Cd*C₁))*(1/W) ≤ 1 := by
      rw [mul_one_div,div_le_one W0]
      have a : 0 ≤ Cb*C₀ := by positivity
      have b : 0 ≤ Cd*C₁ := by positivity
      simp only [W]
      linarith only [a,b]
    linarith only [this]
  have t := rate_number n1 (e := 8*(Cb * ∑ i ∈ range J, C₀ * (((1:ℕ):ℝ)^3 * √(1/β * (2*m+1)^i))) +
    4*(Cd * C₁ * (((1:ℕ):ℝ)^3 * (√|((s:ℤ):ℝ)| * √(1/β)))))
      (pow_le_one₀ (by positivity) (by linarith only [p1,p2,e1])) loop
  have w : (wide m : ℝ) = 2*m+1 := by
    unfold wide
    push_cast
    ring
  rw [w] at t
  have σ0 := WilsonTension.tension_nonneg h hβ.le
  calc tension R P * η^2 ≤ tension R P * (2*(2*m+1)*((2*m+1)^J*s)*(1/β)^2) :=
        mul_le_mul_of_nonneg_left h3 σ0
    _ = tension R P * (2*(2*m+1)^J*s) * ((2*m+1)*(1/β)^2) := by ring
    _ ≤ 1 * ((2*m+1)*(1/β)^2) := mul_le_mul_of_nonneg_right t (by positivity)
    _ = (2*m+1)*(1/β)^2 := one_mul _

/-- **The string tension is at most a constant times λ².** This holds in every dimension d ≥ 3, in
every infinite-volume limit and for every compact gauge group in U(N). The constant depends only on N
and d. -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_quadratic [Extra] (N : Type) [Fintype N]
    [DecidableEq N] [Nonempty N] : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
      [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P → 0 < β →
      4*((Fintype.card N : ℝ)^2/β) ≤ 1 → tension R P ≤ C * ((Fintype.card N : ℝ)^2/β)^2 := by
  obtain ⟨B,B0,η,η0,key⟩ := quadratic_small N
  refine ⟨B/η^2 + 10*(Extra.D+2)/η,by positivity,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h hβ small
  have n1 : (1:ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  have x0 : 0 < 1/β := by positivity
  set l := (Fintype.card N : ℝ)^2/β with hl
  have xl : 1/β ≤ l := by
    rw [hl]
    exact div_le_div_of_nonneg_right (one_le_pow₀ n1) hβ.le
  have l0 : 0 < l := x0.trans_le xl
  have a0 : 0 ≤ B/η^2*l^2 := by positivity
  have b0 : 0 ≤ 10*((Extra.D:ℝ)+2)/η*l^2 := by positivity
  rcases le_or_gt (1/β) η with s | s
  · have a := key h hβ small s
    have b : tension R P ≤ B/η^2*l^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le xl 2) B0.le)
    linarith only [b,b0]
  · have a := WilsonSharp.box_first h hβ small le_rfl
    rw [one_pow,mul_one,← hl] at a
    have b : 10*((Extra.D:ℝ)+2)*l ≤ 10*((Extra.D:ℝ)+2)/η*l^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ η0]
      have : l*η ≤ l*l := mul_le_mul_of_nonneg_left (s.le.trans xl) l0.le
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 10*((Extra.D:ℝ)+2))
      linarith only [this]
    linarith only [a,b,a0]

end
end Theory.WilsonSquares
