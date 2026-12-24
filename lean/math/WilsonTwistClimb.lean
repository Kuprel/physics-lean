import math.WilsonTwistNext

/-!
# The step to the next level

If the lines of type a and the symmetric lines differ little at all levels up to j, then they differ
little at the level j+1 (`turned_succ`). The constant D is chosen so large that the gain by reflection
covers the terms of the second order, and then ε so small that it covers all others.
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonFat Theory.WilsonKnit Theory.WilsonSlack Theory.WilsonTwist Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

/-- The bounds of all terms in one step. -/
theorem step_number {k D H T₀ U S M s r E x B e : ℝ} {j : ℕ} (hk : 1 ≤ k) (D0 : 0 ≤ D) (H0 : 0 ≤ H)
    (T0 : 0 ≤ T₀) (x0 : 0 ≤ x) (B0 : 0 ≤ B) (hs : s = √(x*B^j)) (hr : r = √(x*B^(j+1)))
    (hU : 0 ≤ U) (hS : 0 ≤ S) (hE : E = 8*(3*U+4) + 8 + 8*U + S) (he : k^5*s ≤ e)
    (e1 : e ≤ 1) (h1 : 65536*(H*e) ≤ 1) (h2 : 16777216*(D*e) ≤ 1) (hT : 16*(T₀*(E^2+M)) ≤ D) :
    B*(1 - 1/(8*k))*(D*(k^8*(x*B^j))) + 8*B*(H*(k^3*s)*(D*((2*k)^8*(x*B^j))) +
      (D*((2*k)^8*(x*B^j)))^2) + T₀*((E*(k^3*r))^2 + M*(k^7*(x*B^(j+1)))) ≤ D*(k^8*(x*B^(j+1))) := by
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have s0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have s2 : s^2 = x*B^j := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have r2 : r^2 = B*s^2 := by
    rw [s2,hr,Real.sq_sqrt (by positivity),pow_succ]
    ring
  have y2 : x*B^(j+1) = B*s^2 := by
    rw [s2,pow_succ]
    ring
  have key := twist_number hk D0 H0 s0 B0 he e1 h1 h2 hT
  rw [y2,← s2]
  refine le_trans (add_le_add_right ?_ _) key
  have a : (E*(k^3*r))^2 ≤ E^2*(k^7*(B*s^2)) := by
    calc (E*(k^3*r))^2 = E^2*(k^6*r^2) := by ring
      _ = E^2*(k^6*(B*s^2)) := by rw [r2]
      _ ≤ E^2*(k^7*(B*s^2)) := by
        have : k^6 ≤ k^7 := pow_le_pow_right₀ hk (by norm_num)
        gcongr
  calc T₀*((E*(k^3*r))^2 + M*(k^7*(B*s^2))) ≤ T₀*(E^2*(k^7*(B*s^2)) + M*(k^7*(B*s^2))) := by gcongr
    _ = T₀*(E^2+M)*(k^7*(B*s^2)) := by ring

/-- The bound for the paths at a distance of at most B^(j+1). -/
theorem slack_number {S k x B : ℝ} {n : ℕ} {t : ℝ} (hS : 0 ≤ S) (hk : 0 ≤ k) (x0 : 0 ≤ x)
    (ht : t ≤ B^n) : S*(k^3*√x)*√t ≤ S*(k^3*√(x*B^n)) := by
  have : √x*√t ≤ √(x*B^n) := by
    rw [← Real.sqrt_mul x0]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht x0)
  calc S*(k^3*√x)*√t = S*(k^3*(√x*√t)) := by ring
    _ ≤ _ := by gcongr

/-- **The step from the level j to the level j+1.** -/
theorem turned_succ [Extra] (N : Type) [Fintype N] [DecidableEq N] [Nonempty N] (m : ℕ) (hm : 3 ≤ m)
    {U S M : ℝ} (hU : 0 ≤ U) (hS : 0 ≤ S) (hM : 0 ≤ M) : ∃ D : ℝ, 0 < D ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
    D*√ε₁ ≤ 1 ∧ ∀ {ε : ℝ}, ε ≤ ε₁ → ∀ {κ : ℕ}, 10 ≤ κ → 256^κ ≤ 2*m+1 → ∀ {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P →
    ∀ {x : ℝ}, 0 ≤ x → ∀ {j : ℕ}, (∀ i ≤ j, Dragged R P m κ U ε x i) →
    (∀ i ≤ j, Turned R P m κ D ε x i) → Slacks R P m κ S ε x j → Means R P m κ M ε x j →
    Turned R P m κ D ε x (j+1) := by
  obtain ⟨T₀,T0,step⟩ := Limit.twist_step N m
  obtain ⟨H,H0,fold⟩ := fold_level m hm hU
  let E : ℝ := 8*(3*U+4) + 8 + 8*U + S
  let D : ℝ := 16*(T₀*(E^2+M)) + 1
  have D1 : 0 < D := by positivity
  let W : ℝ := 1 + 65536*H + 16777216*D
  have W0 : 0 < W := by positivity
  have rW : √((1/W)^2) = 1/W := Real.sqrt_sq (by positivity)
  have DW : D*(1/W) ≤ 1 := by
    rw [mul_one_div,div_le_one W0]
    simp only [W]
    linarith only [H0,D1]
  refine ⟨D,D1,(1/W)^2,by positivity,by rw [rW]; exact DW,?_⟩
  intro ε hε κ hκ hκm G _ _ _ _ _ _ _ _ R ν _ _ β P h x x0 j d t sl me a c k hk fit
  have e0 : 0 ≤ √ε := Real.sqrt_nonneg ε
  have e : √ε ≤ 1/W := (Real.sqrt_le_sqrt hε).trans_eq rW
  have frac {z : ℝ} (z0 : 0 ≤ z) (hz : z ≤ W) : z*√ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left e z0).trans (by rwa [mul_one_div,div_le_one W0])
  have e1 : √ε ≤ 1 := by
    have := frac zero_le_one (by simp only [W]; linarith only [H0,D1])
    rwa [one_mul] at this
  have De : D*√ε ≤ 1 := frac D1.le (by simp only [W]; linarith only [H0,D1])
  have He : 65536*(H*√ε) ≤ 1 := by
    have := frac (z := 65536*H) (by positivity) (by simp only [W]; linarith only [D1])
    linarith only [this]
  have De' : 16777216*(D*√ε) ≤ 1 := by
    have := frac (z := 16777216*D) (by positivity) (by simp only [W]; linarith only [H0])
    linarith only [this]
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) ≤ k := zero_le_one.trans k1
  have B1 : (1:ℝ) ≤ 2*m+1 := by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hB : (256:ℝ)^κ ≤ 2*m+1 := by exact_mod_cast hκm
  have low (L : ℝ) (L0 : 0 ≤ L) (hL : L ≤ 256) : (L*k)^κ * (x * (2*m+1)^j) ≤ ε :=
    fit_down k0 x0 ((pow_le_pow_left₀ L0 hL κ).trans hB) B1 (Nat.lt_succ_self j) fit
  have ε0 : 0 ≤ ε := le_trans (by positivity) fit
  have f1 : (k:ℝ)^κ * (x * (2*m+1)^j) ≤ ε := by
    have := low 1 zero_le_one (by norm_num)
    rwa [one_mul] at this
  have f2 := low 2 zero_le_two (by norm_num)
  have f2' : ((2*k : ℕ) : ℝ)^κ * (x * (2*m+1)^j) ≤ ε := by exact_mod_cast f2
  have f8 : (8*k:ℝ)^κ * (x * (2*m+1)^j) ≤ 4^κ * ε :=
    (low 8 (by norm_num) (by norm_num)).trans (le_mul_of_one_le_left ε0 (one_le_pow₀ (by norm_num)))
  have k2 : 1 ≤ 2*k := by omega
  set s : ℝ := √(x * (2*m+1)^j) with hs
  set r : ℝ := √(x * (2*m+1)^(j+1)) with hr
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have sr : s ≤ r := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 (Nat.le_succ j)) x0)
  have K8 : ((2*k : ℕ) : ℝ)^3 * s ≤ 8*(k^3*r) := by
    push_cast
    calc (2*(k:ℝ))^3*s = 8*(k^3*s) := by ring
      _ ≤ 8*(k^3*r) := by gcongr
  have K0 : 0 ≤ (k:ℝ)^3*r := by positivity
  have q : 2*(2*k) = 4*k := by ring
  have b1 (c c' : Axis) := hub_level h hκ x0 D1.le De (d j le_rfl) (t j le_rfl) k2 f2' 0 c c'
  have b2 (c : Axis) := (skew_matrix h (t j le_rfl a c (2*k) k2 f2')).mono
    ((skew_number hκ (by exact_mod_cast k2) (by positivity) f2').2 D1.le De)
  have b3 (c : Axis) (hc : c ≠ a) (z : ℤ) (hz : |z| ≤ wide m ^ j) :=
    drag_matrix h (d j le_rfl a c hc (2*k) k2 f2' z hz)
  simp only [q,← hs] at b1 b2 b3
  have key := step h hk (η := E*(k^3*r)) (fun c c' => (b1 c c').mono ?_) (fun c => (b2 c).mono ?_)
    (fun c hc z hz => (b3 c hc z hz).mono ?_) (fun z hz b hb => (sl a k hk f8 z b hb).mono ?_)
    ((me a k hk f8 ((2*m+1)^(j+1))).of_eq fun y => by rw [wide_cast]) c
    (fun X => fold h hκ x0 D1.le De (fun i hi => d i hi.le) t hk f1 f2 a c X)
  · refine key.norm.mono (le_trans (le_of_eq ?_) (step_number (s := s) (r := r) (e := √ε) (S := S)
      k1 D1.le H0.le T0.le x0 (zero_le_one.trans B1) hs hr hU hS rfl
        (skew_number (D := D) hκ k1 (by positivity) f1).1 e1 He De' (by simp only [D]; linarith only)))
    push_cast
    ring
  · have := mul_le_mul_of_nonneg_left K8 (by positivity : 0 ≤ 3*U+4)
    refine this.trans ?_
    simp only [E]
    have u : 0 ≤ (8 + 8*U + S)*(k^3*r) := by positivity
    linarith only [u]
  · refine K8.trans ?_
    simp only [E]
    have u : 0 ≤ (8*(3*U+4) + 8*U + S)*(k^3*r) := by positivity
    linarith only [u]
  · have := mul_le_mul_of_nonneg_left K8 hU
    refine this.trans ?_
    simp only [E]
    have u : 0 ≤ (8*(3*U+4) + 8 + S)*(k^3*r) := by positivity
    linarith only [u]
  · have zr : |(z:ℝ)| ≤ (2*m+1:ℝ)^(j+1) := by
      rw [← wide_real]
      exact_mod_cast hz
    refine (slack_number hS k0 x0 zr).trans ?_
    simp only [E]
    have u : 0 ≤ (8*(3*U+4) + 8 + 8*U)*(k^3*r) := by positivity
    linarith only [u]

end
end Theory.WilsonSquares
