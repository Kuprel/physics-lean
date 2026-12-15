import FromAxioms.HiggsTerms

/-!
# A Higgs doublet coupled to scalar curvature

Classify the sector with no derivatives on the doublet, at most one
power of scalar curvature R and total engineering dimension at most
four. The degree bounds need only hold on a single real line. The
mixed term R Φ†Φ is independent of the curvature-only density and of
the scalar potential. Dropping it requires an additional restriction
in these field variables.
-/

namespace FromAxioms.CurvedDoublet
open HiggsTerms Polynomial
noncomputable section

abbrev Density := ℝ → ℂ → ℂ → ℝ

def leading (V : Density) :=
  (∀ R, Invariant (V R)) ∧ ∃ p q : ℝ[X], p.natDegree ≤ 4 ∧ q.natDegree ≤ 2 ∧
    ∀ R t : ℝ, V R t 0 = p.eval t + R * q.eval t

def form (a m l b ξ : ℝ) : Density := fun R x y =>
  a + m * radiusSq x y + l * radiusSq x y ^ 2 + R * (b + ξ * radiusSq x y)

theorem norm_invariant : Invariant radiusSq := by
  intro a b h x y
  have h' : Complex.normSq a + Complex.normSq b = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using h
  simp only [radiusSq,← Complex.normSq_eq_norm_sq,Complex.star_def,
    Complex.normSq_sub,Complex.normSq_add,Complex.normSq_conj,
    map_mul,starRingEnd_self_apply]
  rw [show a*x*(b*(starRingEnd ℂ) y) = b*x*(a*(starRingEnd ℂ) y) by ring]
  linear_combination (Complex.normSq x + Complex.normSq y) * h'

theorem classify (V : Density) (h : leading V) :
    ∃ a m l b ξ, V = form a m l b ξ := by
  obtain ⟨hv,p,q,hp,hq,hline⟩ := h
  refine ⟨p.coeff 0,p.coeff 2,p.coeff 4,q.coeff 0,q.coeff 2,?_⟩
  funext R x y
  have hl (t : ℝ) : V R t 0 = (p.coeff 0 + R*q.coeff 0) +
      (p.coeff 1 + R*q.coeff 1)*t + (p.coeff 2 + R*q.coeff 2)*t^2 +
      p.coeff 3*t^3 + p.coeff 4*t^4 := by
    rw [hline,eval_eq_sum_range' (show p.natDegree < 5 by omega),
      eval_eq_sum_range' (show q.natDegree < 3 by omega)]
    simp [Finset.sum_range_succ]
    ring
  rw [potential _ (hv R) _ _ _ _ _ hl,form]
  ring

theorem allowed (a m l b ξ : ℝ) : leading (form a m l b ξ) := by
  refine ⟨fun R u v h x y => by simp only [form,norm_invariant u v h],?_⟩
  refine ⟨C a + C m * X^2 + C l * X^4,C b + C ξ * X^2,?_,?_,?_⟩
  · compute_degree!
  · compute_degree!
  · intro R t
    have hr : radiusSq (t:ℂ) 0 = t^2 := by simp [radiusSq,Complex.norm_real,Real.norm_eq_abs]
    simp only [form,hr,eval_add,eval_C,eval_mul,eval_pow,eval_X]
    ring

theorem phase (V : Density) (h : leading V) (R : ℝ) (z x y : ℂ) (hz : ‖z‖ = 1) :
    V R (z*x) (z*y) = V R x y := by
  obtain ⟨a,m,l,b,ξ,rfl⟩ := classify V h
  simp [form,radiusSq,hz]

def separate (V : Density) :=
  ∃ (G : ℝ → ℝ) (P : ℂ → ℂ → ℝ), ∀ R x y, V R x y = G R + P x y

def contrast (V : Density) := V 1 1 0 - V 0 1 0 - V 1 0 0 + V 0 0 0

theorem coefficient (a m l b ξ : ℝ) : contrast (form a m l b ξ) = ξ := by
  simp [contrast,form,radiusSq]
  ring

theorem separate_iff (V : Density) (h : leading V) : separate V ↔ contrast V = 0 := by
  constructor
  · rintro ⟨G,P,hp⟩
    simp only [contrast,hp]
    ring
  · obtain ⟨a,m,l,b,ξ,rfl⟩ := classify V h
    rw [coefficient]
    rintro rfl
    exact ⟨fun R => R*b,fun x y => a+m*radiusSq x y+l*radiusSq x y^2,fun R x y => by
      unfold form
      ring⟩

theorem mixed_term : ∃ V : Density, leading V ∧ ¬separate V := by
  refine ⟨form 0 0 0 0 1,allowed ..,?_⟩
  rw [separate_iff _ (allowed ..),coefficient]
  exact one_ne_zero

end
end FromAxioms.CurvedDoublet
