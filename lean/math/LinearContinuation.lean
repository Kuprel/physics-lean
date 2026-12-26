import Mathlib
import math.Irreducible

/-!
# Linear evolution along a finite interval

For continuous operator coefficients the Picard time step can be fixed
independently of the current state. We use an initial ball whose radius
scales with that state. Extending the coefficients by their endpoint
values supplies ordinary two-sided derivatives even at the two cuts.
-/
namespace Theory.LinearContinuation
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Solves (f : ℝ → E → E) (y : ℝ → E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivAt y (f t (y t)) t

/-- Match the ordinary derivatives on both sides of the joint. -/
theorem join {f : ℝ → E → E} {y z : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hy : Solves f y a b) (hz : Solves f z b c)
    (h : z b = y b) :
    ∃ u, u a = y a ∧ Solves f u a c := by
  let u := fun t => if t ≤ b then y t else z t
  have left (t : ℝ) (ht : t ≤ b) : u t = y t := ite_eq_left ht
  have right (t : ℝ) (ht : b ≤ t) : u t = z t := by
    rcases ht.eq_or_lt with rfl | hlt
    · exact (left _ le_rfl).trans h.symm
    · exact ite_eq_right hlt.not_ge
  refine ⟨u, left a hab, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with h₁ | rfl | h₂
  · rw [left t h₁.le]
    exact (hy t ⟨ht.1, h₁.le⟩).congr_of_eventuallyEq
      ((gt_mem_nhds h₁).mono fun r hr => left r (le_of_lt hr))
  · have hl : HasDerivWithinAt u (f t (u t)) (Iic t) t := by
      rw [left t le_rfl]
      exact (hy t ⟨hab, le_rfl⟩).hasDerivWithinAt.congr left (left t le_rfl)
    have hr : HasDerivWithinAt u (f t (u t)) (Ici t) t := by
      rw [right t le_rfl]
      exact (hz t ⟨le_rfl, hbc⟩).hasDerivWithinAt.congr right (right t le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [right t h₂.le]
    exact (hz t ⟨h₂.le, ht.2⟩).congr_of_eventuallyEq
      ((lt_mem_nhds h₂).mono fun r hr => right r (le_of_lt hr))

theorem march {f : ℝ → E → E} {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ (a : ℝ) (x : E), ∃ y, y a = x ∧ Solves f y a (a+δ))
    (x : E) (n : ℕ) : ∃ y, y 0 = x ∧ Solves f y 0 ((n+1 : ℝ) * δ) := by
  induction n with
  | zero => simpa using step 0 x
  | succ n ih =>
    obtain ⟨y, hy, dy⟩ := ih
    let b := (n + 1 : ℝ) * δ
    obtain ⟨z, hz, dz⟩ := step b (y b)
    obtain ⟨u, hu, du⟩ := join (by positivity) (le_add_of_nonneg_right hδ.le) dy dz hz
    refine ⟨u, hu.trans hy, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact du

variable [CompleteSpace E]

theorem uniform_step (A : ℝ → E →L[ℝ] E) (hc : Continuous A) (K : ℝ≥0)
    (hk : ∀ t, ‖A t‖ ≤ (K : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) (x : E),
      ∃ y, y a = x ∧ Solves (fun t => A t) y a (a+δ) := by
  let r := (2 * (K : ℝ) + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r / 2, by positivity, ?_⟩
  intro a x
  let t₀ : Icc (a-r) (a+r) := ⟨a, by constructor <;> linarith⟩
  have h : IsPicardLindelof (fun t => A t) t₀ x ‖x‖₊ 0 (2 * K * ‖x‖₊) K := by
    constructor
    · intro t _
      exact ((A t).lipschitzWith.weaken (by exact_mod_cast hk t)).lipschitzOnWith
    · intro y _
      exact (hc.clm_apply continuous_const).continuousOn
    · intro t _ y hy
      have hb : dist y x ≤ ‖x‖ := mem_closedBall.mp hy
      have hn : ‖y‖ ≤ 2 * ‖x‖ := by
        rw [dist_eq_norm] at hb
        linarith [norm_sub_norm_le y x]
      push_cast
      exact ((A t).le_opNorm y).trans
        ((mul_le_mul (hk t) hn (norm_nonneg _) K.coe_nonneg).trans_eq (by ring))
    · simp only [t₀, add_sub_cancel_left, sub_sub_cancel, max_self]
      push_cast
      unfold r
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg x]
  obtain ⟨y, hy, dy⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨y, hy, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo (a-r) (a+r) := by constructor <;> linarith [ht.1, ht.2]
  exact (dy t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

theorem solve {A : ℝ → E →L[ℝ] E} {L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn A (Icc 0 L)) (x : E) :
    ∃ y, y 0 = x ∧ ∀ t ∈ Icc 0 L, HasDerivAt y (A t (y t)) t := by
  let B := fun t => A (projIcc 0 L hL t)
  have hb : Continuous B := (continuousOn_iff_continuous_domRestrict.mp hc).comp
    continuous_projIcc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hk (t : ℝ) : ‖B t‖ ≤ (C.toNNReal : ℝ) :=
    (hC _ (projIcc 0 L hL t).2).trans (Real.le_coe_toNNReal _)
  obtain ⟨δ, hδ, hstep⟩ := uniform_step B hb _ hk
  obtain ⟨n, hn⟩ := exists_nat_gt (L / δ)
  obtain ⟨y, h0, hy⟩ := march hδ hstep x n
  have hlen : L ≤ (n + 1 : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (by linarith)
  refine ⟨y, h0, ?_⟩
  intro t ht
  have he : B t = A t := by simp [B, projIcc_of_mem _ ht]
  rw [← he]
  exact hy t (Icc_subset_Icc_right hlen ht)

end
end Theory.LinearContinuation
