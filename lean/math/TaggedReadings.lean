import math.PulseCausality

/-!
# Two independent pulse calibrations for a free field

Use an orthogonal tag decomposition of the experimental domain. Each
site reports a sequence of linear combinations of local gates. Test
each sequence separately on vectors in the two tag sectors. Derive
weak generation on the entire domain, an adjoint for the remote
observable, the tagged realization and the spacelike exchange law.
-/
namespace Theory
noncomputable section
open Filter Topology PremiseLinks PulseCausality SpinStatistics
  FieldLocality Matrix

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

namespace TaggedReadings

structure Tags (H G : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  split : G ≃ₗ[ℂ] H × H
  orthogonal : ∀ x y, inner ℂ x y = inner ℂ (split x).1 (split y).1 +
    inner ℂ (split x).2 (split y).2

namespace Tags
variable (J : Tags H G)

def lo : H →ₗ[ℂ] G := J.split.symm.toLinearMap.comp (LinearMap.inl ℂ H H)
def hi : H →ₗ[ℂ] G := J.split.symm.toLinearMap.comp (LinearMap.inr ℂ H H)

theorem low (v : H) : J.split (J.lo v) = (v,0) := J.split.apply_symm_apply _
theorem high (v : H) : J.split (J.hi v) = (0,v) := J.split.apply_symm_apply _

theorem join (v : G) : J.lo (J.split v).1 + J.hi (J.split v).2 = v := by
  apply J.split.injective
  simp [J.low,J.high,Prod.mk_add_mk]

def flip (a : Module.End ℂ H) : Module.End ℂ G :=
  ((J.hi.comp a).coprod (J.lo.comp a)).comp J.split.toLinearMap

def remote (ζ : ℝ) (b : Module.End ℂ H) : Module.End ℂ G :=
  ((J.lo.comp b).coprod (-(ζ : ℂ) • (J.hi.comp b))).comp J.split.toLinearMap

theorem adjoint (ζ : ℝ) {b d : Module.End ℂ H}
    (h : ∀ x y, inner ℂ x (b y) = inner ℂ (d x) y) (u v : G) :
    inner ℂ u (J.remote ζ b v) = inner ℂ (J.remote ζ d u) v := by
  have parts (a : Module.End ℂ H) (x : G) :
      J.split (J.remote ζ a x) = (a (J.split x).1, -(ζ : ℂ) • a (J.split x).2) := by
    change J.split (J.lo (a (J.split x).1) + -(ζ : ℂ) • J.hi (a (J.split x).2)) = _
    rw [map_add,map_smul,J.low,J.high]
    ext <;> simp
  rw [J.orthogonal,J.orthogonal (J.remote ζ d u),parts,parts]
  simp only [inner_smul_right,inner_smul_left,h,map_neg,Complex.conj_ofReal]
end Tags

variable (K : Controls Site G)

/-- Test a local pulse sequence on the low and high sectors separately.
There is no comparison between the two sites in this calibration. -/
def pulse (J : Tags H G) (p : Site) (a b : H →ₗ[ℂ] G) : Prop :=
  ∃ W : ℕ → Module.End ℂ G,
    (∀ n, W n ∈ Submodule.span ℂ ((fun g : G ≃ₗ[ℂ] G => g.toLinearMap) '' K.gates p)) ∧
    ∀ u v, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖inner ℂ u (W n (J.lo v)) - inner ℂ u (a v)‖ < ε ∧
      ‖inner ℂ u (W n (J.hi v)) - inner ℂ u (b v)‖ < ε

theorem generate {J : Tags H G} {p : Site} {a b : H →ₗ[ℂ] G}
    (cal : pulse K J p a b) (X : Module.End ℂ G)
    (low : ∀ v, X (J.lo v) = a v) (high : ∀ v, X (J.hi v) = b v) :
    Observables K p X := by
  obtain ⟨W,span,read⟩ := cal
  refine ⟨W,span,fun u v => ?_⟩
  have l (x : H) : Tendsto (fun n => inner ℂ u (W n (J.lo x))) atTop
      (𝓝 (inner ℂ u (a x))) :=
    Metric.tendsto_nhds.mpr fun ε he =>
      (read u x ε he).mono fun n hn => by rw [dist_eq_norm]; exact hn.1
  have r (x : H) : Tendsto (fun n => inner ℂ u (W n (J.hi x))) atTop
      (𝓝 (inner ℂ u (b x))) :=
    Metric.tendsto_nhds.mpr fun ε he =>
      (read u x ε he).mono fun n hn => by rw [dist_eq_norm]; exact hn.2
  have lim := (l (J.split v).1).add (r (J.split v).2)
  rw [← J.join v]
  simp only [map_add,inner_add_right,low,high]
  exact lim

/-- A single weak approximation of the combined insertion suffices for
both tag channels, with one common sequence of local pulse combinations. -/
theorem pulse_iff {J : Tags H G} {p : Site} {a b : H →ₗ[ℂ] G}
    (X : Module.End ℂ G) (low : ∀ v, X (J.lo v) = a v)
    (high : ∀ v, X (J.hi v) = b v) :
    pulse K J p a b ↔ Observables K p X := by
  refine ⟨fun h => generate K h X low high,?_⟩
  rintro ⟨W,span,lim⟩
  refine ⟨W,span,fun u v ε he => ?_⟩
  have l := Metric.tendsto_nhds.mp (lim u (J.lo v)) ε he
  have r := Metric.tendsto_nhds.mp (lim u (J.hi v)) ε he
  simpa only [low,high,dist_eq_norm] using l.and r
end TaggedReadings
end
end Theory
