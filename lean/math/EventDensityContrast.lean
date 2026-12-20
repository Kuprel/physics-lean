import math.EventShellAndPoint

/-!
# One finite experiment separates the average from the local density

The same endpoint and middle readings can force an arbitrarily
precise shell measurement and radial pressure, while admitting
the entire sharp range of local densities. The reconstruction is
stable to sufficiently small errors in all 144 entries.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
noncomputable section
open Real Set Orbital Optics AxisSurvey.Span

open Filter Topology Perturb

def pressureTarget (τ : ℝ) (j : ℕ) (p : Evidence) :=
  ∀ {G : Exterior} {U : Factor G} {B : Flash G},
    Reads U B j p → |U.pressure B.o + 77/1280| < τ ∧
    (U.Dominant → 77/1280-τ < U.density B.o)

def CanMatch (j : ℕ) (z : Reports) (p : Evidence) (δ y : ℝ) :=
  ∃ V : Base, Clocks.Isolated V ∧ Ends V inner outer j z ∧ Reads V Halo.pulse j p ∧
    (∀ r, |V.D r - Halo.factor.D r| < δ) ∧
    (total V inner outer,average V inner outer) = shell ∧
    conclusion V Halo.pulse = target ∧ V.pressure 20 = -77/1280 ∧ V.density 20 = y

theorem exactly {j : ℕ} {z : Reports} {p : Evidence} (h : Ends Halo.factor inner outer j z)
    (w : Reads Halo.factor Halo.pulse j p) {δ : ℝ} (d : 0 < δ) (y : ℝ) :
    CanMatch j z p δ y ↔ 77/1280 ≤ y := by
  refine ⟨?_,together h w d⟩
  rintro ⟨V,n,_,_,_,_,_,t,rfl⟩
  have u := (n.energy 20 (by norm_num [Halo.model])).2.1
  rw [t] at u
  norm_num at u
  exact u

theorem combined {W : Set (ℝ × ℝ)} (h : W ∈ 𝓝 shell) {τ : ℝ} (t : 0 < τ) :
    ∀ᶠ j in atTop, ∃ (z : Reports) (p : Evidence) (ε : ℝ),
      Ends Halo.factor inner outer j z ∧ Reads Halo.factor Halo.pulse j p ∧ 0 < ε ∧
      (∀ (u : Reports) (q : Evidence), max (dist u.1 z.1) (dist u.2 z.2) < ε →
        dist q p < ε → Forces W j u ∧ pressureTarget τ j q) ∧
      ∀ δ : ℝ, 0 < δ → ∀ y, CanMatch j z p δ y ↔ 77/1280 ≤ y := by
  filter_upwards [observe h,benchmark (univ_mem : univ ∈ 𝓝 target) t] with j v k
  obtain ⟨z,a,e,x,b⟩ := v
  obtain ⟨A,C,p,d,m,⟨r,o⟩,_⟩ := k
  have s : Reads Halo.factor Halo.pulse j p := ⟨A,C,m⟩
  refine ⟨z,p,min a d,e,s,lt_min x r,fun u q f g =>
    ⟨b u (f.trans_le (min_le_left _ _)),?_⟩,fun _ l => exactly e s l⟩
  intro G U B w
  obtain ⟨_,_,i⟩ := w
  exact (o q (g.trans_le (min_le_right _ _)) i).2

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Matter
