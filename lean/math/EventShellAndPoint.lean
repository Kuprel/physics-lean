import math.EventMeasuredShell
import math.EventDensityBoundary

/-!
# The same finite data constrain a shell and leave a point free

Take reports at the two ends of the shell and optionally add
a report in its middle. One alternative geometry reproduces
all of them at once and preserves the exact shell integral.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology Perturb

variable {G : Exterior} {U : Factor G} {B : Flash G} {j : ℕ}

theorem remember_read {z : Evidence} (h : Reads U B j z) :
    ∃ L : List (Flash G), ∀ V : Factor G, V.Dominant → Keeps U V L j → Reads V B j z := by
  obtain ⟨A,C,w⟩ := h
  obtain ⟨L,a⟩ := capture (U:=U) (A:=A) (B:=B) (C:=C) (j:=j) (z:=z) w.2
  refine ⟨L,fun V d v => ⟨A,C,of_dominant d,a V (V.allows d) ?_⟩⟩
  intro i
  exact v _ (List.get_mem _ _) i.2.val (Nat.le_of_lt_succ i.2.isLt)

theorem shell_fixed {V : Base} (d : V.Dominant)
    (a : V.D inner.o = Halo.factor.D inner.o) (b : V.D outer.o = Halo.factor.D outer.o) :
    (total V inner outer,average V inner outer) = shell := by
  rw [← shell_value,← answer d,← answer Halo.dominant]
  simp only [conclusion,a,b]

theorem together {z : Reports} {p : Evidence}
    (h : Ends Halo.factor inner outer j z) (w : Reads Halo.factor Halo.pulse j p)
    {δ y : ℝ} (d : 0 < δ) (v : 77/1280 ≤ y) :
    ∃ V : Base, Clocks.Isolated V ∧ Ends V inner outer j z ∧ Reads V Halo.pulse j p ∧
      (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
      (total V inner outer,average V inner outer) = shell ∧
      conclusion V Halo.pulse = target ∧ V.pressure 20 = -77/1280 ∧ V.density 20 = y := by
  obtain ⟨X,x⟩ := remember_read h.1
  obtain ⟨Y,b⟩ := remember_read h.2
  obtain ⟨Z,c⟩ := remember_read w
  let L := inner::outer::(X++Y++Z)
  obtain ⟨V,n,k,m,s,q,_,e⟩ := sharp (trials L j) d v
  have g := keep k.1
  have a := n.energy
  have o (B : Flash Halo.model) (p : B ∈ L) : V.D B.o = Halo.factor.D B.o := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp p
    exact s (i,⟨0,by omega⟩)
  have u := congrArg Prod.fst halo_answer
  have t : conclusion V Halo.pulse = target := Prod.ext u q
  have l := Span.pressure V Halo.pulse
  rw [t,target,pressure_halo] at l
  exact ⟨V,n,⟨x V a (fun F f => g F (by simp [L,f])),b V a (fun F f => g F (by simp [L,f]))⟩,
    c V a (fun F f => g F (by simp [L,f])),m,
    shell_fixed a (o inner (by simp [L])) (o outer (by simp [L])),t,l.symm,e⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
