import Mathlib

/-!
# Removing the vector-dependent prefactor in Euclidean decay

Reflection about the midpoint and Cauchy–Schwarz give the doubling
inequality. A bounded function satisfying it cannot exceed its value
at zero. This observation also applies before completing a reflection
positive form.
-/
namespace FromAxioms.EuclideanDecay
open Filter Topology Real
open scoped InnerProductSpace
noncomputable section

theorem doubling (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → f t ^ 2 ≤ a * f (t+t))
    (b : ℝ) (hb : ∀ t, 0 ≤ t → f t ≤ b) (t : ℝ) (ht : 0 ≤ t) : f t ≤ a := by
  rcases ha.eq_or_lt with ha|ha
  · have := h t ht
    rw [← ha] at this ⊢
    nlinarith
  by_contra! bad
  have grows (n : ℕ) : ∃ u, 0 ≤ u ∧ f t + n*(f t-a) ≤ f u := by
    induction n with
    | zero => exact ⟨t,ht,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu,le⟩ := ih
      have gap : f t ≤ f u := by
        have : 0 ≤ (n:ℝ)*(f t-a) := mul_nonneg (by positivity) (by linarith)
        linarith
      have d : 2*f u - a ≤ f (u+u) := by
        apply le_of_mul_le_mul_left _ ha
        nlinarith [sq_nonneg (f u-a),h u hu]
      exact ⟨u+u,by linarith,by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-f t)/(f t-a))
  obtain ⟨u,hu,le⟩ := grows n
  linarith [(div_lt_iff₀ (sub_pos.mpr bad)).mp hn,hb u hu]

theorem sharpen (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → f t ^ 2 ≤ a * f (t+t))
    (b d : ℝ) (hb : ∀ t, 0 ≤ t → f t ≤ b * exp (-d*t)) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ a * exp (-d*t) := by
  let g := fun s => f s * exp (d*s)
  have hg (s) (hs : 0 ≤ s) : g s ^ 2 ≤ a * g (s+s) := by
    simp only [g,mul_pow,mul_add,exp_add,sq (exp _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h s hs) (exp_pos _).le) (exp_pos _).le
  have bg (s) (hs : 0 ≤ s) : g s ≤ b := by
    simpa [g,neg_mul,exp_neg,mul_assoc,(exp_pos _).ne'] using
      mul_le_mul_of_nonneg_right (hb s hs) (exp_pos (d*s)).le
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact doubling a ha g hg b bg t ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Euclidean time translation T(t) = exp(−tH), specified by its
semigroup and strong right derivative on the domain of H. -/
structure Heat (H : E →ₗ.[ℂ] E) where
  T : ℝ → E →L[ℂ] E
  zero : ∀ x, T 0 x = x
  add : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, T (t+s) x = T t (T s x)
  symmetry : ∀ t, 0 ≤ t → ∀ x y, ⟪T t x,y⟫_ℂ = ⟪x,T t y⟫_ℂ
  velocity : ∀ x : H.domain, HasDerivWithinAt (fun t => T t x.val) (-H x) (Set.Ici 0) 0

variable {H : E →ₗ.[ℂ] E} (S : Heat H)

def corr (x : E) (t : ℝ) := (⟪x,S.T t x⟫_ℂ).re

theorem midpoint (x : E) (t : ℝ) (ht : 0 ≤ t) :
    corr S x (t+t) = ‖S.T t x‖^2 := by
  rw [corr,S.add t t ht ht,← S.symmetry t ht,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem cs (x : E) (t : ℝ) (ht : 0 ≤ t) :
    corr S x t ^ 2 ≤ ‖x‖^2 * corr S x (t+t) := by
  rw [midpoint S x t ht,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm x (S.T t x))) _

variable {Ω : E} {Δ : ℝ} {D : Set E}

/-- Density is expressed by inclusion in the closure in the full space. -/
def denseAway (Ω : E) (D : Set E) :=
  (∀ x ∈ D, ⟪Ω,x⟫_ℂ = 0) ∧ ∀ x, ⟪Ω,x⟫_ℂ = 0 → x ∈ closure D

def decays (D : Set E) (Δ : ℝ) :=
  ∀ x ∈ D, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → corr S x t ≤ C * exp (-Δ*t)

theorem extend_bound (hd : denseAway Ω D) (hb : decays S D Δ)
    (x : E) (hx : ⟪Ω,x⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    corr S x t ≤ ‖x‖^2 * exp (-Δ*t) := by
  have closed : IsClosed {y | corr S y t ≤ ‖y‖^2 * exp (-Δ*t)} :=
    isClosed_le (by unfold corr; fun_prop) (by fun_prop)
  apply closure_minimal _ closed (hd.2 x hx)
  intro y hy
  obtain ⟨c,hc⟩ := hb y hy
  exact sharpen _ (sq_nonneg _) _ (cs S y) c Δ hc t ht

theorem form_bound (hd : denseAway Ω D) (hb : decays S D Δ)
    {x y : E} (h : (x,y) ∈ H.graph) (hx : ⟪Ω,x⟫_ℂ = 0) :
    Δ * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨v,rfl,hv⟩ := (H.mem_graph_iff.mp h :
    ∃ v : H.domain, v.val = x ∧ H v = y)
  change H v = y at hv
  subst y
  let L := Complex.reCLM.comp ((innerSL ℂ v.val).restrictScalars ℝ)
  have d : HasDerivWithinAt (corr S v.val) (-(⟪v.val,H v⟫_ℂ).re) (Set.Ici 0) 0 := by
    have der := L.hasFDerivAt.comp_hasDerivWithinAt 0 (S.velocity v)
    rw [map_neg] at der
    exact der
  have e : HasDerivWithinAt (fun t => ‖v.val‖^2 * exp (-Δ*t)) (‖v.val‖^2 * -Δ)
      (Set.Ici 0) 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).const_mul (-Δ)).exp).const_mul
      (‖v.val‖^2)).hasDerivWithinAt (s := Set.Ici 0)
  have eq : Set.Ici (0:ℝ) \ {0} = Set.Ioi 0 := by ext; simp
  rw [hasDerivWithinAt_iff_tendsto_slope,eq] at d e
  have b : -(⟪v.val,H v⟫_ℂ).re ≤ ‖v.val‖^2 * -Δ := by
    apply le_of_tendsto_of_tendsto d e
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : 0 < t := ht
    have eq0 : corr S v.val 0 = ‖v.val‖^2 := by simpa [S.zero] using midpoint S v.val 0 le_rfl
    rw [slope_def_field,slope_def_field,eq0]
    simp only [mul_zero,exp_zero,mul_one,sub_zero]
    exact div_le_div_of_nonneg_right (sub_le_sub
      (extend_bound S hd hb _ hx t hn.le) le_rfl) hn.le
  linarith

end
end FromAxioms.EuclideanDecay
