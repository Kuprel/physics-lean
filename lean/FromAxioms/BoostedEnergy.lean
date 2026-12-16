import FromAxioms.PhysicalSources
import FromAxioms.WindowTests
import FromAxioms.VacuumCurvature

/-!
# Energy relative to one vacuum from a lower spectral bound

A22 for one generator suffices. Boosting an
excitation must give another energy in the same spectrum, measured from
the same reference. Independent bounds for unrelated observers would
give no uniform control. No spectral positivity or ground energy is
assumed in the boost argument.
-/
namespace FromAxioms.BoostedEnergy
open MeasureTheory SpectralBoost LorentzSpectrum ObserverSpectrum Filter Topology WindowBoost
noncomputable section

/-- The whole orbit of *one* momentum in one generator spectrum. -/
def orbit (S : Set ℝ) (ref : ℝ) (p : Four) : Prop :=
  ∀ s v a b : ℝ, 0 < s → s^2 - (v^2 + a^2 + b^2) = 1 →
    ref + observed s v a b p ∈ S

variable {Generator : Type*} (spectrum : Generator → Set ℝ)
  (a22 : SourceNode.A22 spectrum) (g : Generator) (ref : ℝ)

include a22 in
theorem positive {p : Four} (lift : orbit (spectrum g) ref p)
    (s v a b : ℝ) (hs : 0 < s) (ht : v^2 + a^2 + b^2 < s^2) :
    0 ≤ observed s v a b p := by
  obtain ⟨lo,hl⟩ := a22 g
  have lower (t x y z : ℝ) (hp : 0 < t) (hu : t^2 - (x^2+y^2+z^2) = 1) :
      lo ≤ ref + observed t x y z p := hl (lift t x y z hp hu)
  have rest : 0 ≤ energy p.1 := by
    by_contra! neg
    let t := max 1 ((ref-lo+1) / (-energy p.1))
    have one : 1 ≤ t := le_max_left _ _
    have h := (div_le_iff₀ (neg_pos.mpr neg)).mp
      (show (ref-lo+1) / (-energy p.1) ≤ t from le_max_right _ _)
    let x := Real.sqrt (t^2-1)
    have hx : x^2 = t^2-1 := Real.sq_sqrt (by nlinarith)
    have pos : 0 < t := by linarith
    have hp := lower t x 0 0 pos (by linarith)
    have hm := lower t (-x) 0 0 pos (by linarith)
    unfold observed at hp hm
    linarith
  by_contra! neg
  let D := v^2 + a^2 + b^2
  have gap : 0 < s^2 - D := sub_pos.mpr ht
  let t := max (max 1 (1 / (s^2-D))) ((ref-lo+1) / (-observed s v a b p))
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht₂ : 1 ≤ t*(s^2-D) := (div_le_iff₀ gap).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have ht₃ := (div_le_iff₀ (neg_pos.mpr neg)).mp
    (show (ref-lo+1) / (-observed s v a b p) ≤ t from le_max_right _ _)
  have hd : 0 ≤ D := by unfold D; positivity
  let u := Real.sqrt (1+t^2*D)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have eq : u^2 = 1+t^2*D := Real.sq_sqrt (by positivity)
  have hu' : u ≤ t*s := by
    have H : 1 ≤ t^2*(s^2-D) := by
      rw [sq,mul_assoc]
      exact one_le_mul_of_one_le_of_one_le ht₁ ht₂
    have pos : 0 ≤ t*s := mul_nonneg (by linarith) hs.le
    nlinarith only [eq,H,pos,hu]
  have le := lower u (t*v) (t*a) (t*b) hu (by unfold D at eq; linarith)
  have ub : observed u (t*v) (t*a) (t*b) p ≤ t * observed s v a b p := by
    unfold observed
    linarith only [mul_le_mul_of_nonneg_right hu' rest]
  linarith only [le,ub,ht₃]

include a22 in
theorem support {p : Four} (lift : orbit (spectrum g) ref p) : forward p :=
  cone p (positive spectrum a22 g ref lift)

include a22 in
theorem all_windows (μ : Measure Four)
    (realized : ∀ᵐ p ∂μ, orbit (spectrum g) ref p) : floorTest μ := by
  intro s v a b hs ht K _
  apply integral_nonneg_of_ae
  exact (ae_restrict_of_ae realized).mono fun _ hp => positive spectrum a22 g ref hp s v a b hs ht

open LaboratoryLimit WindowTests QubitFromModel QuantumConsequences QuantumTheory
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  {rules : Rules M ops} {P : Samples ops A}

/-- A persistent count must come from some momentum contributing to
the window. This calibration has no sign or cone restriction. -/
def detects (D : Counter rules P) : Prop :=
  ∀ w : Window, 0 ≤ w → ¬ Tendsto (fun k => D.counts k w) atTop (𝓝 0) →
    ∃ p, w p ≠ 0 ∧ orbit (spectrum g) ref p

include a22 in
theorem dark_windows (D : Counter rules P) (h : detects spectrum g ref D) :
    WindowTests.negative D := by
  intro s v a b hs ht w hw
  by_contra hn
  obtain ⟨p,hp,lift⟩ := h w hw.1 hn
  exact (hw.2 p hp).not_ge (positive spectrum a22 g ref lift s v a b hs ht)

section Ground
open VacuumCurvature
variable {E : Type*} [NormedAddCommGroup E]

include a22 in
/-- Classical potential values need only belong to the spectrum. A closed
range allows the lower bound to be attained in this family of states. -/
theorem ground (V : E → ℝ) (realized : Set.range V ⊆ spectrum g)
    (closed : IsClosed (Set.range V)) :
    ∃ x₀, vacuum (fun x => V (x₀+x)) := by
  have bound := (a22 g).mono realized
  obtain ⟨x₀,h⟩ := closed.csInf_mem (Set.range_nonempty V) bound
  refine ⟨x₀,fun x => ?_⟩
  simp only [add_zero,h]
  exact csInf_le bound (Set.mem_range_self _)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

include a22 in
theorem stable_mass (V : E → ℝ) (realized : Set.range V ⊆ spectrum g)
    (closed : IsClosed (Set.range V)) (smooth : ContDiff ℝ 2 V) :
    ∃ x₀, ∃ h : FiniteGap.Stable (mass (fun x => V (x₀+x))),
      Response (mass (fun x => V (x₀+x))) h := by
  obtain ⟨x₀,hv⟩ := ground spectrum a22 g V realized closed
  exact ⟨x₀,stable _ (smooth.comp (contDiff_const.add contDiff_id)) hv,response _ _⟩

/-- Even a smooth potential taking values in a closed, lower-bounded
spectrum need not have a minimizing configuration. -/
theorem no_minimum :
    SourceNode.A22 (fun _ : Unit => Set.Ici (0:ℝ)) ∧ Set.range Real.exp ⊆ Set.Ici (0:ℝ) ∧
      ¬ ∃ x₀, vacuum (fun x => Real.exp (x₀+x)) := by
  refine ⟨fun _ => bddBelow_Ici,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (Real.exp_pos x).le
  · rintro ⟨x,h⟩
    exact (not_le.mpr (Real.exp_lt_exp.mpr (by linarith : x+(-1) < x+0))) (h (-1))

end Ground
end
end FromAxioms.BoostedEnergy
