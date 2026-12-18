import math.StateEffects
import math.StateExtension

/-!
# Probabilities on the matrix interval

A normalized, finitely additive assignment on effects determines one
density operator, even in dimension two. We derive real homogeneity from
positivity. There is no measurability or continuity hypothesis.

Conversely, the same argument with a two-outcome record represents any
bounded mixture-preserving reading on densities by a unique effect.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateEffects StateAutomorphisms KadisonWigner StateExtension
open scoped MatrixOrder ComplexOrder

/-- Additivity on the unit interval plus positivity already gives the real
scalar law. The lower estimate uses rational subdivisions from below. -/
private theorem interval_linear (f : ℝ → ℝ)
    (pos : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → f (x+y) = f x + f y)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : f x = x * f 1 := by
  have zero : f 0 = 0 := by
    have h := add 0 0 le_rfl le_rfl (by norm_num)
    rw [zero_add] at h
    linarith
  have multiple (y : ℝ) (hy : 0 ≤ y) (k : ℕ) (hk : k * y ≤ 1) :
      f (k * y) = k * f y := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hk
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hy hk,
        ih (by linarith), add_mul, one_mul]
  have lower (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : t * f 1 ≤ f t := by
    by_contra! bad
    obtain ⟨n,hn⟩ := exists_nat_gt (f 1 / (t * f 1 - f t))
    have hp := pos 1 zero_le_one le_rfl
    have hd : 0 < t * f 1 - f t := sub_pos.mpr bad
    have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg hp hd.le) hn
    have big := (div_lt_iff₀ hd).mp hn
    let k := ⌊(n : ℝ) * t⌋₊
    have hk : (k : ℝ) ≤ n * t := Nat.floor_le (by positivity)
    have hk' : (n : ℝ) * t < k + 1 := Nat.lt_floor_add_one _
    have hq : (k : ℝ) * (n : ℝ)⁻¹ ≤ t := by
      rw [← div_eq_mul_inv, div_le_iff₀ hn', mul_comm t]
      exact hk
    have h1 := multiple (n : ℝ)⁻¹ (by positivity) n (by rw [mul_inv_cancel₀ hn'.ne'])
    rw [mul_inv_cancel₀ hn'.ne'] at h1
    let q := (k : ℝ) * (n : ℝ)⁻¹
    have hq0 : 0 ≤ q := by unfold q; positivity
    have le : f q ≤ f t := by
      have ha := add q (t-q) hq0 (sub_nonneg.mpr hq) (by linarith)
      rw [← add_sub_assoc,add_sub_cancel_left] at ha
      linarith [pos (t-q) (sub_nonneg.mpr hq) (by linarith)]
    have eq : n * f q = k * f 1 := by
      unfold q
      rw [multiple _ (by positivity) k (hq.trans ht'), h1]
      ring
    linarith [mul_le_mul_of_nonneg_left le hn'.le, mul_le_mul_of_nonneg_right hk'.le hp]
  have a := lower x hx hx'
  have b := lower (1-x) (by linarith) (by linarith)
  have c := add x (1-x) hx (by linarith) (by linarith)
  rw [← add_sub_assoc,add_sub_cancel_left] at c
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- Only values on the order interval from zero to the identity matter. -/
structure Probability (p : M → ℝ) : Prop where
  total : p 1 = 1
  nonneg : ∀ E, Effect E → 0 ≤ p E
  add : ∀ E F, Effect E → Effect F → Effect (E+F) → p (E+F) = p E + p F

omit [Fintype ι] in
theorem scaled_effect {E : M} (he : Effect E) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Effect (a • E) := by
  refine ⟨he.1.smul ha, ?_⟩
  rw [show 1 - a • E = (1 - E) + (1-a) • E by rw [sub_smul,one_smul]; abel]
  exact he.2.add (he.1.smul (sub_nonneg.mpr ha'))

omit [Fintype ι] in
theorem Probability.scale {p : M → ℝ} (h : Probability p) {E : M} (he : Effect E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : p (a • E) = a * p E := by
  have l := interval_linear (fun x => p (x • E))
    (fun _ hx hx' => h.nonneg _ (scaled_effect he hx hx')) (by
      intro x y hx hy hxy
      rw [add_smul]
      exact h.add _ _ (scaled_effect he hx (by linarith))
        (scaled_effect he hy (by linarith)) (by
          rw [← add_smul]
          exact scaled_effect he (add_nonneg hx hy) hxy)) a ha ha'
  rwa [one_smul] at l

/-- Density matrices separate Hermitian operators. Testing pure states
alone suffices for each of the two matrix inequalities. -/
theorem separate {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (eq : ∀ X ∈ densities ι, odds A X = odds B X) : A = B := by
  have aux {D E : M} (hd : D.IsHermitian) (he : E.IsHermitian)
      (h : ∀ X ∈ densities ι, odds D X = odds E X) : E ≤ D := by
    apply positive_of_pure (hd.sub he)
    intro v hv
    rw [sub_mul,trace_sub,Complex.sub_re]
    exact sub_nonneg.mpr (h _ (ketbra_mem hv)).ge
  exact le_antisymm (aux hb ha fun X hx => (eq X hx).symm) (aux ha hb eq)

/-- A binary reading can be tested for affinity before any effect operator
is supplied. -/
structure Reading (p : M → ℝ) : Prop where
  bounded : Set.MapsTo p (densities ι) (Set.Icc (0 : ℝ) 1)
  mix : ∀ X Y, X ∈ densities ι → Y ∈ densities ι → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a + b = 1 → p (a • X + b • Y) = a * p X + b * p Y

private def coin (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  r • basisP 0 + (1-r) • basisP 1

private theorem coin_zero (r : ℝ) : (coin r 0 0).re = r := by
  simp [coin,basisP_eq,Complex.real_smul]

/-- Encode the reading in two classical diagonal entries. Linear extension
of this state transformation gives a linear functional on the original
probability slice. -/
theorem Reading.represented {p : M → ℝ} (h : Reading p) :
    ∃! E : M, Effect E ∧ ∀ X ∈ densities ι, p X = odds E X := by
  have mix : Mixtures (fun X => coin (p X)) := by
    constructor
    · intro X hx
      have hb (i : Fin 2) : basisP i ∈ densities (Fin 2) := ketbra_mem (by simp)
      exact convex_densities (hb 0) (hb 1) (h.bounded hx).1
        (sub_nonneg.mpr (h.bounded hx).2) (by ring)
    · intro X Y hx hy a b ha hb hab
      rw [h.mix X Y hx hy a b ha hb hab]
      unfold coin
      rw [show 1 - (a * p X + b * p Y) = a * (1-p X) + b * (1-p Y) by linarith]
      simp only [smul_add,smul_smul,add_smul]
      abel
  obtain ⟨Φ,⟨agree,_,_⟩,_⟩ := extension mix
  let L : M →ₗ[ℝ] ℝ := Complex.reLm.comp
    ((Matrix.entryLinearMap ℝ ℂ 0 0).comp (Φ.restrictScalars ℝ))
  have he (X : M) (hx : X ∈ densities ι) : L X = p X := by
    change (Φ X 0 0).re = _
    rw [agree X hx,coin_zero]
  obtain ⟨E,hE,eq⟩ := affine_effect L.toAffineMap (by
    intro X hx
    change L X ∈ _
    rw [he X hx]
    exact h.bounded hx)
  have rep (X : M) (hx : X ∈ densities ι) : p X = odds E X :=
    (he X hx).symm.trans (eq hx)
  exact ⟨E,⟨hE,rep⟩,fun F hF => separate hF.1.1.isHermitian hE.1.isHermitian
    fun X hx => (hF.2 X hx).symm.trans (rep X hx)⟩

theorem Probability.reading {p : M → ℝ} (h : Probability p) : Reading p where
  bounded := by
    intro X hx
    have he : Effect X := ⟨hx.1,complement_density hx⟩
    have hc : Effect (1-X) := ⟨he.2,by rw [sub_sub_cancel]; exact he.1⟩
    have heq := h.add X (1-X) he hc (by
      rw [← add_sub_assoc,add_sub_cancel_left]
      exact ⟨.one,by rw [sub_self]; exact .zero⟩)
    rw [← add_sub_assoc,add_sub_cancel_left,h.total] at heq
    exact ⟨h.nonneg _ he,by linarith [h.nonneg _ hc]⟩
  mix := by
    intro X Y hx hy a b ha hb hab
    have e : Effect X := ⟨hx.1,complement_density hx⟩
    have f : Effect Y := ⟨hy.1,complement_density hy⟩
    have hz := convex_densities hx hy ha hb hab
    have ha' : a ≤ 1 := by linarith
    have hb' : b ≤ 1 := by linarith
    rw [h.add _ _ (scaled_effect e ha ha') (scaled_effect f hb hb')
      ⟨hz.1,complement_density hz⟩,h.scale e ha ha',h.scale f hb hb']

/-- The finite generalized Gleason theorem for arbitrary effects. -/
theorem Probability.born {p : M → ℝ} (h : Probability p) :
    ∃! ρ : M, ρ ∈ densities ι ∧ ∀ E, Effect E → p E = odds ρ E := by
  obtain ⟨ρ,⟨hr,agree⟩,_⟩ := h.reading.represented
  have full (E : M) (he : Effect E) : p E = odds ρ E := by
    obtain ⟨_,⟨rfl,_⟩|⟨t,X,ht,hx,rfl,_⟩⟩ := Ray.total id he.1
    · have hh := h.scale he (a := 0) le_rfl zero_le_one
      simpa using hh
    have hX : Effect X := ⟨hx.1,complement_density hx⟩
    rcases le_total t 1 with small|large
    · rw [h.scale hX ht.le small,agree _ hx,map_smul,smul_eq_mul]
    · have hh := h.scale he (a := t⁻¹) (by positivity) (inv_le_one_of_one_le₀ large)
      rw [inv_smul_smul₀ ht.ne',agree _ hx] at hh
      rw [map_smul,smul_eq_mul,hh,mul_inv_cancel_left₀ ht.ne']
  have ht := full 1 ⟨.one,by rw [sub_self]; exact .zero⟩
  change p 1 = (ρ * 1).trace.re at ht
  rw [h.total,mul_one] at ht
  refine ⟨ρ,⟨⟨hr.1,Complex.ext ht.symm ?_⟩,full⟩,?_⟩
  · exact (Complex.nonneg_iff.mp hr.1.trace_nonneg).2.symm
  · rintro σ ⟨hs,ha⟩
    exact separate hs.1.isHermitian hr.1.isHermitian fun X hx =>
      (ha X ⟨hx.1,complement_density hx⟩).symm.trans (agree X hx)

end
end Theory.FrameTheory
