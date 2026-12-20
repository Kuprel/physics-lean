import math.EventImageFrames
import math.EventHiddenDensity

/-!
# Finite metric accuracy and unbounded local density coexist

For the halo, every 48-entry experiment admits the three kinds
of alternatives. This includes experiments with a strict robust
certificate for an arbitrarily small metric neighborhood.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics AxisSurvey.Span

variable {A C : Flash Halo.model} {j : ℕ} {z : Evidence}

theorem nearby (w : Consistent Halo.factor A Halo.pulse C j z) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ h in 𝓝 (401/640 : ℝ), ∃ V : Base, Clocks.Isolated V ∧
      Consistent V A Halo.pulse C j z ∧ radial V = h ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) := by
  obtain ⟨L,a⟩ := capture (U:=Halo.factor) (A:=A) (B:=Halo.pulse) (C:=C)
    (j:=j) (z:=z) w.2
  filter_upwards [interval (trials L j) d] with h p
  obtain ⟨V,n,k,q,t⟩ := p
  exact ⟨V,n,⟨of_dominant n.energy,a V (V.allows n.energy) k.1⟩,q,t⟩

theorem no_floor (w : Consistent Halo.factor A Halo.pulse C j z)
    {h : ℝ} (p : 0 < h) (b : h ≤ 401/640) :
    ∃ V : Base, Clocks.FiniteMass V ∧ (∀ F, V.small F) ∧
      Realizes V A Halo.pulse C j z ∧ radial V = h := by
  obtain ⟨L,a⟩ := capture (U:=Halo.factor) (A:=A) (B:=Halo.pulse) (C:=C)
    (j:=j) (z:=z) w.2
  obtain ⟨V,n,s,k,e⟩ := unrestricted (trials L j) p b
  exact ⟨V,n,s,a V s k.1,e⟩

theorem unbounded (w : Consistent Halo.factor A Halo.pulse C j z)
    {δ y : ℝ} (d : 0 < δ) (p : 81/1280 ≤ y) :
    ∃ V : Base, Clocks.Isolated V ∧ Consistent V A Halo.pulse C j z ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
      conclusion V Halo.pulse = ((20,160,1/3),401/640) ∧
      V.pressure 20 = Halo.factor.pressure 20 ∧ V.density 20 = y := by
  obtain ⟨L,a⟩ := capture (U:=Halo.factor) (A:=A) (B:=Halo.pulse) (C:=C)
    (j:=j) (z:=z) w.2
  obtain ⟨V,n,k,b,_,q,m,t⟩ := density (trials L j) d p
  refine ⟨V,n,⟨of_dominant n.energy,a V (V.allows n.energy) k.1⟩,b,?_,m,t⟩
  have e := congrArg Prod.fst halo_answer
  exact Prod.ext e q

theorem separation {W : Set Result} (v : W ∈ 𝓝 ((20,160,1/3),401/640)) :
    ∀ᶠ j in atTop, ∃ (A C : Flash Halo.model) (z : Evidence) (ε : ℝ),
      Consistent Halo.factor A Halo.pulse C j z ∧
      (0 < ε ∧ ∀ t, dist t z < ε → controls W j t) ∧
      (∀ᶠ h in 𝓝 (401/640 : ℝ), ∃ V : Base,
        Clocks.Isolated V ∧ Consistent V A Halo.pulse C j z ∧ radial V = h) ∧
      (∀ h : ℝ, 0 < h → h ≤ 401/640 → ∃ V : Base,
        Clocks.FiniteMass V ∧ Realizes V A Halo.pulse C j z ∧ radial V = h) ∧
      ∀ δ : ℝ, 0 < δ → ∀ y : ℝ, 81/1280 ≤ y → ∃ V : Base,
        Clocks.Isolated V ∧ Consistent V A Halo.pulse C j z ∧
        (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
        conclusion V Halo.pulse = ((20,160,1/3),401/640) ∧
        V.pressure 20 = Halo.factor.pressure 20 ∧ V.density 20 = y := by
  filter_upwards [AxisSurvey.Span.halo v] with j u
  obtain ⟨A,C,z,ε,w,g⟩ := u
  refine ⟨A,C,z,ε,w,g,?_,fun h p b => ?_,fun δ d y q => unbounded w d q⟩
  · filter_upwards [nearby w zero_lt_one] with h q
    obtain ⟨V,n,k,r,_⟩ := q
    exact ⟨V,n,k,r⟩
  obtain ⟨V,n,_,k,r⟩ := no_floor w p b
  exact ⟨V,n,k,r⟩

end
end Theory.EventGeometry.Spherical.Radial.Perturb
