import FromAxioms.GreenResponse

/-!
# Pauli–Jordan distribution from retarded and advanced Green functions

The time orientation is +1 for the retarded solution, −1 for the advanced
solution. The input distributions are represented by their spatial
responses. The propagator below acts on arbitrary spacetime Schwartz tests.
Use Δ = G_ret − G_adv, so the field commutator has coefficient −iℏΔ.
-/

namespace FromAxioms.PauliJordan
noncomputable section
open MeasureTheory GreenResponse LineDeriv
open scoped SchwartzMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def slice (t : ℝ) : 𝓢(ℝ × X, ℝ) →L[ℝ] 𝓢(X, ℝ) := by
  have h : Function.HasTemperateGrowth (fun x : X => (t,x)) := by
    have a := (Function.HasTemperateGrowth.const (E := X) (t, (0 : X))).add
      (ContinuousLinearMap.inr ℝ ℝ X).hasTemperateGrowth
    simpa [Pi.add_def] using a
  have e : Isometry (fun x : X => (t,x)) :=
    Isometry.of_dist_eq fun x y => by simp [Prod.dist_eq]
  exact SchwartzMap.compCLMOfAntilipschitz ℝ h e.antilipschitz

theorem slice_apply (t : ℝ) (f : 𝓢(ℝ × X, ℝ)) (x : X) : slice t f x = f (t,x) := rfl

variable {A : 𝓢(X, ℝ) →L[ℝ] 𝓢(X, ℝ)}

def side (σ : ℝ) (G : Green A) (f : 𝓢(ℝ × X, ℝ)) (t : ℝ) :=
  if 0 ≤ σ*t then G.U (σ*t) (slice t f) else 0

structure Fundamental (A : 𝓢(X, ℝ) →L[ℝ] 𝓢(X, ℝ)) (σ : ℝ) extends Green A where
  dist : 𝓢(ℝ × X, ℝ) →L[ℝ] ℝ
  finite : ∀ f, Integrable (side σ toGreen f)
  represents : ∀ f, dist f = ∫ t, side σ toGreen f t

variable (R : Fundamental A 1) (B : Fundamental A (-1))

def distribution : 𝓢(ℝ × X, ℝ) →L[ℝ] ℝ := R.dist - B.dist

theorem slices (f : 𝓢(ℝ × X, ℝ)) :
    distribution R B f = ∫ t, delta R.toGreen B.toGreen (slice t f) t := by
  rw [distribution, sub_apply, R.represents, B.represents,
    ← integral_sub (R.finite f) (B.finite f)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [side, one_mul, neg_one_mul, delta]
  rcases lt_trichotomy t 0 with h | h | h
  · simp [h.not_ge, h.le]
  · subst t; simp [initial]
  simp [h.le, h.not_ge]

/-- Vanishing on every test supported at spacelike separation. -/
theorem causal (f : 𝓢(ℝ × X, ℝ)) (h : ∀ t x, ‖x‖ ≤ |t| → f (t,x) = 0) :
    distribution R B f = 0 := by
  rw [slices]
  have hz (t : ℝ) : delta R.toGreen B.toGreen (slice t f) t = 0 :=
    GreenResponse.support _ _ _ _ (h t)
  simp_rw [hz, integral_zero]

def second (v : X) : 𝓢(X, ℝ) →L[ℝ] 𝓢(X, ℝ) :=
  (lineDerivOpCLM ℝ _ v).comp (lineDerivOpCLM ℝ _ v)

/-- The spatial part of ∂ₜ² − ∇² + m² in d spatial dimensions. -/
def spatial (d : ℕ) (m : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  m^2 • ContinuousLinearMap.id ℝ _ - ∑ i : Fin d, second (EuclideanSpace.single i (1 : ℝ))

abbrev KleinGordon (d : ℕ) (m σ : ℝ) := Fundamental (spatial d m) σ

theorem homogeneous {d : ℕ} {m : ℝ} (R : KleinGordon d m 1) (B : KleinGordon d m (-1))
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (t : ℝ) :
    deriv (deriv (delta R.toGreen B.toGreen g)) t +
      delta R.toGreen B.toGreen (spatial d m g) t = 0 := by
  rw [(wave _ _ _ _).deriv, neg_add_cancel]

end
end FromAxioms.PauliJordan
