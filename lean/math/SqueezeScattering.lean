import math.SqueezeHamiltonian

/-!
# Vacuum-to-vacuum functional for compact pulses

The functional is specified by the actual strong evolution. The state
equals the vacuum sufficiently early. Its vacuum amplitude is constant
sufficiently late. The explicit formula is a theorem about this
specification and works with any interval containing the pulse.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open Stone Filter Set
open scoped InnerProductSpace ContDiff

abbrev Pulse := {J : ℝ → ℂ // ContDiff ℝ ∞ J ∧ HasCompactSupport J}

def silent : Pulse := ⟨0, contDiff_const, HasCompactSupport.zero⟩

def Covers (J : Pulse) (a b : ℝ) := (∀ t ≤ a, J.val t = 0) ∧ (∀ t ≥ b, J.val t = 0)

theorem covers (J : Pulse) : ∃ a b, a < b ∧ Covers J a b := by
  obtain ⟨r,hr,sub⟩ := J.property.2.isCompact.isBounded.subset_closedBall_lt 0 0
  have off (t : ℝ) (ht : r < |t|) : J.val t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => ht.not_ge (by simpa [Metric.mem_closedBall, Real.norm_eq_abs] using sub h)
  refine ⟨-r-1,r+1,by linarith,fun t ht => off t ?_,fun t ht => off t ?_⟩
  · linarith [neg_le_abs t]
  · linarith [le_abs_self t]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Incoming (F : Flow H) (A B : Submodule ℂ (H × H)) (Ω : H) (J : Pulse) (ψ : ℝ → H) :=
  Driven F A B J.val ψ ∧ ∀ᶠ t in atBot, ψ t = Ω

def Scatters (F : Flow H) (A B : Submodule ℂ (H × H)) (Ω : H) (J : Pulse) (z : ℂ) :=
  ∃ ψ, Incoming F A B Ω J ψ ∧ ∀ᶠ t in atTop, ⟪Ω,ψ t⟫_ℂ = z

def Realized (F : Flow H) (A B : Submodule ℂ (H × H)) (Ω : H) :=
  ∀ J, ∃! z, Scatters F A B Ω J z

variable {F : Flow H} {A B : Submodule ℂ (H × H)} {e : ℕ → H} {d : ℕ}
  {Ω : H} {J : Pulse} {a b : ℝ} {ψ φ : ℝ → H}

def functional (r : Realized F A B Ω) (J : Pulse) := (r J).exists.choose

theorem Incoming.unique (h : Incoming F A B Ω J ψ) (g : Incoming F A B Ω J φ)
    (p : Adjoints A B) : ψ = φ := by
  obtain ⟨t,ht,gt⟩ := (h.2.and g.2).exists
  exact h.1.unique g.1 p (ht.trans gt.symm)

theorem Scatters.unique {z w : ℂ} (h : Scatters F A B Ω J z) (g : Scatters F A B Ω J w)
    (p : Adjoints A B) : z = w := by
  obtain ⟨ψ,hψ,hz⟩ := h
  obtain ⟨φ,hφ,hw⟩ := g
  rw [hψ.unique hφ p] at hz
  obtain ⟨_,ht,gt⟩ := (hz.and hw).exists
  exact ht.symm.trans gt

theorem functional_spec (r : Realized F A B Ω) (J : Pulse) :
    Scatters F A B Ω J (functional r J) := (r J).exists.choose_spec

theorem Driven.quiet (h : Driven F A B J.val ψ)
    (hΩ : (Ω,0) ∈ (generator F).graph) (off : ∀ t ∈ uIcc a b, J.val t = 0) :
    ⟪Ω,ψ b⟫_ℂ = ⟪Ω,ψ a⟫_ℂ := by
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f' := fun _ => (0:ℂ)) (fun t ht => h.vacuum hΩ t (off t ht))
    (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_zero] at q
  exact sub_eq_zero.mp q.symm

variable [CompleteSpace H]

theorem Ladder.incoming (h : Ladder A B d e) (s : Spacing F e) (c : Covers J a b) :
    Incoming F A B (e 0) J (wave d e J.val a) := by
  have g := h.driven s J.property.1.continuous a
  refine ⟨g, ?_⟩
  filter_upwards [eventually_le_atBot a] with t ht
  have p := g.quiet (J := J) (h.rest s) (a := a) (b := t) (by
    rw [uIcc_of_ge ht]
    exact fun x hx => c.1 x hx.2)
  have m : ‖e 0 - wave d e J.val a t‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), p, g.norm h.toAdjoints t a, wave_initial _ _ a J.property.1.continuous,
      inner_self_eq_norm_sq_to_K, h.unit]
    norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp m))).symm

theorem Ladder.scatters (h : Ladder A B d e) (s : Spacing F e) (c : Covers J a b) :
    Scatters F A B (e 0) J (factor d (interaction J.val) a b) := by
  have g := h.incoming s c
  refine ⟨_,g,?_⟩
  filter_upwards [eventually_ge_atTop b] with t ht
  rw [g.1.quiet (J := J) (h.rest s) (a := b) (b := t) (by
    rw [uIcc_of_le ht]
    exact fun x hx => c.2 x hx.1)]
  exact h.response s J.property.1.continuous (wave_initial d e a J.property.1.continuous) g.1 b

theorem Ladder.realized (h : Ladder A B d e) (s : Spacing F e) :
    Realized F A B (e 0) := by
  intro J
  obtain ⟨a,b,_,c⟩ := covers J
  exact ⟨_,h.scatters s c,fun _ g => g.unique (h.scatters s c) h.toAdjoints⟩

theorem Ladder.formula (h : Ladder A B d e) (s : Spacing F e) (c : Covers J a b)
    (r : Realized F A B (e 0)) : functional r J = factor d (interaction J.val) a b :=
  (functional_spec r J).unique (h.scatters s c) h.toAdjoints

theorem Ladder.normalized (h : Ladder A B d e) (s : Spacing F e)
    (r : Realized F A B (e 0)) : functional r silent = 1 :=
  (h.formula s (a := 0) (b := 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ r).trans
    (factor_initial _ _ _)

end
end Theory.Squeezing
