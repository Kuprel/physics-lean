import FromAxioms.NullChargeIdentity
import FromAxioms.NullCoherentDomain
import FromAxioms.NullRightEntropy

/-!
# Local quantum null energy for the minimally coupled scalar

Work on a four-dimensional Minkowski null plane and an arbitrary
measurable cut. Use affine null distance and Euclidean transverse
area. The energy and stress are both evaluated in the input state.
The entropy uses the right modular energy with vacuum subtraction
and the spectral definition of right relative entropy.

The upper bound does not require a second shape derivative. We also
give the ordinary iterated limit and the diagonal density version.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open CutEntropy

variable {C : Cut}

variable {x : State C.space} {ℏ m : ℝ} {z : ℂ}

theorem identify (r : RegularState x ℏ m) (z : ℂ) :
    entropy x ℏ m z =
      ScalarPlane.subtractedEntropy volume (Disk.disk z) (stress x.val ℏ)
        (fun A => (Disk.region z A).split C m) x ℏ (fixed x.val ℏ m z) := by
  funext A t
  rw [entropy,flux_formula r.smooth]
  rfl

theorem Local.regular (h : Local x ℏ m z) :
    ∀ᶠ A in 𝓝[>] (0:ℝ), ScalarPlane.regular volume (Disk.disk z) (stress x.val ℏ)
      (fun A => (Disk.region z A).split C m) x A :=
  h.patches.mono fun _ p => ⟨p.inside_section 0,p.continuous,p.tail,p.earlier⟩

/-- Upper second difference at every regular transverse point. -/
theorem upper (r : RegularState x ℏ m) (h : Local x ℏ m z)
    {c : ℝ} (hc : 2*π*stress x.val ℏ 0 z/ℏ < c) :
    ∀ᶠ A in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      curvature (entropy x ℏ m z A) t / A < c := by
  rw [identify r]
  exact ScalarPlane.qnec ℏ _ (Disk.patches z) h.continuous h.regular hc

/-- Iterated upper limits in the extended reals. No lower bound on the
entropy curvature and no existence of a shape derivative are needed. -/
theorem upper_limsup (r : RegularState x ℏ m) (h : Local x ℏ m z) :
    limsup (fun A => limsup (fun t =>
      ((curvature (entropy x ℏ m z A) t / A : ℝ) : EReal)) (𝓝[>] (0:ℝ))) (𝓝[>] (0:ℝ)) ≤
      ((2*π*stress x.val ℏ 0 z/ℏ : ℝ) : EReal) := by
  by_contra! e
  obtain ⟨c,b,d⟩ := EReal.exists_between_coe_real e
  apply d.not_ge
  refine limsup_le_of_le (h:=?_)
  filter_upwards [upper r h (EReal.coe_lt_coe_iff.mp b)] with A hA
  exact limsup_le_of_le (h:=hA.mono fun _ k => EReal.coe_le_coe_iff.mpr k.le)

/-- On the total coherent family the stress is the square of the
classical derivative. Only the earlier entropy condition remains. -/
theorem Core.upper_limsup (v : Core) (h : 0 < ℏ)
    (e : ∀ᶠ A in 𝓝[>] (0:ℝ), ((Disk.region z A).split C m).Earlier (v.prepared C)) :
    limsup (fun A => limsup (fun t =>
      ((curvature (entropy (v.prepared C) ℏ m z A) t / A : ℝ) : EReal))
        (𝓝[>] (0:ℝ))) (𝓝[>] (0:ℝ)) ≤
      ((2*π*(v.derivative ℏ z 0)^2/ℏ : ℝ) : EReal) := by
  rw [← v.canonical C ℏ z 0]
  exact NullStress.upper_limsup (v.regular_state C h m) ((v.local_iff C ℏ m z).mpr e)

/-- The conventional local QNEC whenever the iterated derivative exists. -/
theorem qnec (r : RegularState x ℏ m) (h : Local x ℏ m z) {d : ℝ → ℝ} {σ : ℝ}
    (a : ∀ᶠ A in 𝓝[>] (0:ℝ), Tendsto (curvature (entropy x ℏ m z A))
      (𝓝[>] 0) (𝓝 (d A)))
    (b : Tendsto (fun A => d A/A) (𝓝[>] 0) (𝓝 σ)) :
    ℏ * σ ≤ 2*π*stress x.val ℏ 0 z := by
  rw [mul_comm ℏ,← le_div_iff₀ r.positive]
  exact of_upper (fun _ c => upper r h c) a b

/-- Density of the diagonal of a signed Hessian represented by two
finite measures. No off-diagonal continuity is needed. -/
theorem diagonal (r : RegularState x ℏ m)
    (α β : Measure (ℂ × ℂ)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    ∀ᵐ z ∂(volume : Measure ℂ), Local x ℏ m z →
      (∀ᶠ A in 𝓝[>] (0:ℝ), Tendsto (curvature (entropy x ℏ m z A))
        (𝓝[>] 0) (𝓝 (α.real (Disk.disk z A ×ˢ Disk.disk z A) -
          β.real (Disk.disk z A ×ˢ Disk.disk z A)))) →
      ℏ * (diagonalDensity volume α z - diagonalDensity volume β z) ≤
        2*π*stress x.val ℏ 0 z := by
  filter_upwards [ScalarPlane.diagonal_qnec (D:=C.space) (m:=m) Disk.family α β x ℏ
    (stress x.val ℏ)] with y p h d
  rw [identify r] at d
  rw [mul_comm ℏ,← le_div_iff₀ r.positive]
  exact p _ _ _ (Disk.patches y) (Eventually.of_forall (Disk.vitali y))
    h.continuous h.regular d

end
end FromAxioms.NullStress
