import FromAxioms.GreenImpulse

/-!
# The causal propagator after spatial smearing

Both responses are parametrized by elapsed time s ≥ 0 from the source.
For the advanced response this corresponds to coordinate time −s.
Only continuity of the smeared responses is needed. The wave equation
and its twice differentiable time dependence across zero are conclusions.
-/

namespace FromAxioms.GreenResponse
noncomputable section
open GreenImpulse Set
open scoped SchwartzMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The spatial operator A acts on tests. For Klein–Gordon it is m² − Δ.
Values at negative elapsed time play no role. -/
structure Green (A : 𝓢(X, ℝ) →L[ℝ] 𝓢(X, ℝ)) where
  U : ℝ → 𝓢(X, ℝ) →L[ℝ] ℝ
  cont : ∀ g, Continuous fun s => U s g
  cone : ∀ s, 0 ≤ s → ∀ g, (∀ x, ‖x‖ ≤ s → g x = 0) → U s g = 0
  source : ∀ g, Source (fun s => U s g) (fun s => U s (A g)) (g 0)

variable {A : 𝓢(X, ℝ) →L[ℝ] 𝓢(X, ℝ)} (R B : Green A) (g : 𝓢(X, ℝ))

theorem initial : R.U 0 g = 0 := value (R.cont g) (R.cont _) (R.source g)

def delta (g : 𝓢(X, ℝ)) (t : ℝ) := if 0 ≤ t then R.U t g else -B.U (-t) g

theorem forward {t : ℝ} (ht : 0 ≤ t) : delta R B g t = R.U t g := if_pos ht

theorem backward {t : ℝ} (ht : t ≤ 0) : delta R B g t = -B.U (-t) g := by
  rcases ht.eq_or_lt with rfl | h
  · rw [forward _ _ _ le_rfl, neg_zero, initial, initial, neg_zero]
  exact if_neg (not_le.mpr h)

theorem zero : delta R B g 0 = 0 := (forward _ _ _ le_rfl).trans (initial R g)

theorem continuous : Continuous (delta R B g) := by
  apply (R.cont g).if_le ((B.cont g).comp continuous_id.neg).neg continuous_const continuous_id
  intro x hx
  change (0 : ℝ) = x at hx
  subst x
  simp [initial]

theorem support (t : ℝ) (h : ∀ x, ‖x‖ ≤ |t| → g x = 0) : delta R B g t = 0 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    rw [forward R B g ht, R.cone t ht g h]
  rw [abs_of_nonpos ht] at h
  rw [backward R B g ht, B.cone (-t) (neg_nonneg.mpr ht) g h, neg_zero]

theorem integral_eq (t : ℝ) :
    delta R B g t = t * g 0 - moment 1 (delta R B (A g)) t := by
  rcases le_total 0 t with ht | ht
  · rw [forward R B g ht, integrated (R.cont g) (R.cont _) (R.source g) t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only [forward R B _ hs.1]
  have neg : moment 1 (delta R B (A g)) t = -moment 1 (fun s => B.U s (A g)) (-t) := by
    let F (s : ℝ) := (t-s)^1 * delta R B (A g) s
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := -t) F
    rw [neg_neg, neg_zero, intervalIntegral.integral_symm 0 t] at h
    change (∫ s in (0 : ℝ)..(-t), F (-s)) = -moment 1 (delta R B (A g)) t at h
    apply neg_injective
    rw [neg_neg, ← h]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (neg_nonneg.mpr ht)] at hs
    dsimp only [F]
    rw [backward R B _ (neg_nonpos.mpr hs.1), neg_neg]
    ring
  rw [backward R B g ht, neg, integrated (B.cont g) (B.cont _) (B.source g) (-t)
    (neg_nonneg.mpr ht)]
  ring

theorem velocity (t : ℝ) :
    HasDerivAt (delta R B g) (g 0 - moment 0 (delta R B (A g)) t) t := by
  rw [funext (integral_eq R B g)]
  simpa [Pi.sub_def] using ((hasDerivAt_id' t).mul_const (g 0)).sub (slope (continuous R B (A g)) 0 t)

theorem jump : deriv (delta R B g) 0 = g 0 := by rw [(velocity R B g 0).deriv, start, sub_zero]

theorem wave (t : ℝ) :
    HasDerivAt (deriv (delta R B g)) (-delta R B (A g) t) t := by
  rw [funext (fun s => (velocity R B g s).deriv)]
  exact (first (continuous R B _) t).const_sub _

end
end FromAxioms.GreenResponse
