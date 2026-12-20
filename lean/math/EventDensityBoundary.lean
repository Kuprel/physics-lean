import math.EventExactDensity
import math.EventFinitePressure

/-!
# Radial pressure and the sharp density bound from 48 probabilities

In any model with these four exact geometric outputs the pressure
forces an absolute lower bound. Every value above or equal to that
bound occurs already at fixed lapse in the original halo family.
With uncertain outputs one still gets a stable one-sided bound.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics AxisSurvey.Span

def target : Result := ((20,160,1/3),401/640)

def Possible (z : Evidence) (j : ℕ) (y : ℝ) : Prop :=
  ∃ (G : Exterior) (U : Factor G) (A B C : Flash G),
    U.Dominant ∧ Consistent U A B C j z ∧
      conclusion U B = target ∧ U.density B.o = y

variable {A C : Flash Halo.model} {j : ℕ} {z : Evidence}

theorem realize (w : Consistent Halo.factor A Halo.pulse C j z)
    {δ y : ℝ} (d : 0 < δ) (p : 77/1280 ≤ y) :
    ∃ V : Base, Clocks.Isolated V ∧ Consistent V A Halo.pulse C j z ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
      conclusion V Halo.pulse = target ∧ V.pressure 20 = -77/1280 ∧ V.density 20 = y := by
  obtain ⟨L,a⟩ := capture (U:=Halo.factor) (A:=A) (B:=Halo.pulse) (C:=C)
    (j:=j) (z:=z) w.2
  obtain ⟨V,n,k,b,_,q,_,t⟩ := sharp (trials L j) d p
  have e := congrArg Prod.fst halo_answer
  have u : conclusion V Halo.pulse = target := Prod.ext e q
  have m := pressure V Halo.pulse
  rw [u,target,pressure_halo] at m
  exact ⟨V,n,⟨of_dominant n.energy,a V (V.allows n.energy) k.1⟩,b,u,m.symm,t⟩

theorem identified (w : Consistent Halo.factor A Halo.pulse C j z) (y : ℝ) :
    Possible z j y ↔ 77/1280 ≤ y := by
  constructor
  · rintro ⟨G,U,L,B,T,g,_,e,rfl⟩
    have q := (g B.o (B.inner.trans B.span)).2.1
    rw [← pressure,e,target,pressure_halo] at q
    norm_num at q
    exact q
  intro p
  obtain ⟨V,n,v,_,r,_,a⟩ := realize w zero_lt_one p
  exact ⟨_,V,A,Halo.pulse,C,n.energy,v,r,a⟩

def forecast (W : Set Result) (τ : ℝ) (j : ℕ) (z : Evidence) :=
  ∀ {G : Exterior} {U : Factor G} {A B C : Flash G},
    Consistent U A B C j z → conclusion U B ∈ W ∧ |U.pressure B.o + 77/1280| < τ ∧
    (U.Dominant → 77/1280-τ < U.density B.o)

theorem benchmark {W : Set Result} (v : W ∈ 𝓝 target) {τ : ℝ} (t : 0 < τ) :
    ∀ᶠ j in atTop, ∃ (A C : Flash Halo.model) (z : Evidence) (ε : ℝ),
      Consistent Halo.factor A Halo.pulse C j z ∧
      (0 < ε ∧ ∀ u, dist u z < ε → forecast W τ j u) ∧
      ∀ y, Possible z j y ↔ 77/1280 ≤ y := by
  have p : Metric.ball (-77/1280 : ℝ) τ ∈ 𝓝 (Halo.factor.pressure Halo.pulse.o) := by
    rw [← pressure,halo_answer,pressure_halo]
    exact Metric.ball_mem_nhds _ t
  have q : W ∈ 𝓝 (conclusion Halo.factor Halo.pulse) := by rw [halo_answer]; exact v
  have x := more Halo.factor Halo.pulse q p
  rw [halo_answer] at x
  filter_upwards [AxisSurvey.Span.halo x] with j h
  obtain ⟨L,T,z,ε,k,a,b⟩ := h
  refine ⟨L,T,z,ε,k,⟨a,fun u r => ?_⟩,identified k⟩
  intro G U A B C f
  obtain ⟨s,c⟩ := b u r f
  rw [mem_preimage,pressure,Metric.mem_ball,Real.dist_eq,neg_div,sub_neg_eq_add] at c
  refine ⟨s,c,fun d => ?_⟩
  linarith only [(abs_lt.mp c).2,(abs_le.mp (d B.o (B.inner.trans B.span)).2.1).1]

end
end Theory.EventGeometry.Spherical.Radial.Perturb
