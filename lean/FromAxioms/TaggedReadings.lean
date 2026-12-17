import FromAxioms.PulseCausality

/-!
# Two independent pulse calibrations for a free field

Use an orthogonal tag decomposition of the experimental domain. Each
site reports a sequence of linear combinations of local gates. Test
each sequence separately on vectors in the two tag sectors. Derive
weak generation on the entire domain, an adjoint for the remote
observable, the tagged realization and the spacelike exchange law.
-/
namespace FromAxioms
noncomputable section
open Filter Topology SourceNode PremiseLinks PulseCausality SpinStatistics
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

end TaggedReadings
open TaggedReadings

variable (R : Experiment Frame Site Link) (K : Controls Site G) (Ω : H)
  (D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ)

/-- Two tagged copies of a mode experiment. The ordered contractions
calibrate the separate particle and antiparticle contributions. The
laboratory tests each insertion individually. -/
def SourceNode.A19.taggedPulses : Prop :=
  ∃ J : Tags H G, ∀ x, 0 < interval x →
    ∃ p q i, R.elapsed i p q = 0 ∧ 0 < (R.gap i p q : ℝ) ∧
    ∃ a b d : Module.End ℂ H,
      (∀ u v, inner ℂ u (b v) = inner ℂ (d u) v) ∧
      inner ℂ Ω (a (b Ω)) = (‖κ‖^2 : ℝ) * D x ∧
      inner ℂ Ω (b (a Ω)) = (ε * ‖lam‖^2 : ℝ) * D (-x) ∧
      pulse K J p (J.hi.comp a) (J.lo.comp a) ∧
      pulse K J q (J.lo.comp b) (-(ζ : ℂ) • J.hi.comp b)

namespace TaggedReadings

variable {D κ lam ε ζ} {C : (Fin 4 → ℝ) → ℂ}

theorem realizes (lab : A19.taggedPulses R K Ω D κ lam ε ζ)
    (mode : GivenField C D κ lam ε ζ) (c : ℝ) :
    Realizes R K Ω c ζ C := by
  obtain ⟨J,cal⟩ := lab
  intro x hx
  obtain ⟨p,q,i,t,g,a,b,d,adj,ab,ba,first,second⟩ := cal x hx
  have left (v : H) : J.flip a (J.lo v) = J.hi (a v) := by
    simp [Tags.flip,J.low]
  have back (v : H) : J.flip a (J.hi v) = J.lo (a v) := by
    simp [Tags.flip,J.high]
  have right (v : H) : J.remote ζ b (J.lo v) = J.lo (b v) := by
    simp [Tags.remote,J.low]
  have sign (v : H) : J.remote ζ b (J.hi v) = -(ζ : ℂ) • J.hi (b v) := by
    simp [Tags.remote,J.high]
  refine ⟨p,q,⟨i,by rw [t,mul_zero]; exact g⟩,a,b,J.lo,J.hi,J.flip a,
    J.remote ζ b,J.remote ζ d,?_,generate K first _ left back,
    generate K second _ right sign,J.adjoint ζ adj,left,right,sign,?_⟩
  · intro u v e
    have eq := congrArg J.split e
    rw [J.high,J.high] at eq
    exact congrArg Prod.snd eq
  · rw [mode.form,inner_add_right,inner_smul_right,ab,ba]
    push_cast
    ring

/-- Apply the two insertions at the common speed supplied by A21.
The calibration has no exchange or commutativity premise. -/
theorem exchange (lab : A19.taggedPulses R K Ω D κ lam ε ζ)
    (forward : A20 R.dt) (record : A20.field R K) (speed : A21 R.dt R.dist)
    (mode : GivenField C D κ lam ε ζ)
    (inv : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
      ∀ x, D (Λ *ᵥ x) = D x)
    (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1) :
    Microcausal C ∧ ζ * ε = -1 ∧ ‖κ‖ = ‖lam‖ := by
  obtain ⟨c,_,_,applyTest⟩ :=
    free_statistics R K Ω forward record speed C D κ lam ε ζ mode inv hε hζ
  exact applyTest (realizes R K Ω lab mode c)

end TaggedReadings
end
end FromAxioms
