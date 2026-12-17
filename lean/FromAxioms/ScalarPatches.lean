import FromAxioms.SchwarzschildPackets
import FromAxioms.PhysicalSources

/-!
# Local measurements of the regular part of the scalar correlation

Each regular patch uses a squared interval, two smooth coefficients of
the universal short-distance singularity and a smooth remainder. Their
normalization uses the metric of the same patch. The local test is made
on finite packet readings, before constructing a Hilbert space.

The distributional test uses a positive imaginary regulator and real
spacetime test functions. Separated measurements use unit-integral
packets on shrinking neighborhoods. Only timelike pairs enter the
point-split scaling experiment.
-/
namespace FromAxioms
noncomputable section
open Filter Set Topology MeasureTheory SourceNode SchwarzschildPackets
open scoped Real ContDiff

namespace ScalarPatches

abbrev Levels := ℕ → Test →+ Test →+ ℂ
abbrev Coordinates := KruskalRadius.Plane × (ℝ × ℝ)
def physical (x : Event) := x.1 ∈ KruskalRadius.region ∧ sphere x.2

def point (p : Coordinates) : Event :=
  (p.1,![Real.sin p.2.1 * Real.cos p.2.2,Real.sin p.2.1 * Real.sin p.2.2,Real.cos p.2.1])

def patch : Set Coordinates :=
  {p | p.1 ∈ KruskalRadius.region ∧ p.2.1 ∈ Ioo 0 π ∧ p.2.2 ∈ Ioo (-π) π}

def density (R : ℝ) (p : Coordinates) :=
  KruskalMetric.factor R p.1 * KruskalRadius.radius R p.1 ^ 2 / 2 * Real.sin p.2.1

theorem point_mem {p : Coordinates} (hp : p ∈ patch) : physical (point p) := by
  refine ⟨hp.1,?_⟩
  simp only [sphere,point,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  linear_combination (Real.sin p.2.1)^2 * (Real.sin_sq_add_cos_sq p.2.2) +
    (Real.sin_sq_add_cos_sq p.2.1)

theorem density_pos {R : ℝ} (hR : 0 < R) {p : Coordinates} (hp : p ∈ patch) :
    0 < density R p := by
  obtain ⟨_,_,hf,hr⟩ := KruskalMetric.coefficients hR hp.1
  have hs := Real.sin_pos_of_pos_of_lt_pi hp.2.1.1 hp.2.1.2
  unfold density
  positivity

def measure (R : ℝ) : Measure Event :=
  ((volume.restrict patch).withDensity (fun p => ENNReal.ofReal (density R p))).map point

def size (n : ℕ) : ℝ := 1 / (n+1:ℝ)

def spot (R : ℝ) (p : Event) (n : ℕ) (f : Test) :=
  (∀ x, 0 ≤ f x) ∧ (∫ x, f x ∂measure R) = 1 ∧
    tsupport f ⊆ Metric.closedBall p (size n) ∧ (p.1 ∈ right → f ∈ exterior)

theorem placement {R : ℝ} {p : Event} {n : ℕ} {f : Test} (h : spot R p n f) :
    site f ⊆ Metric.closedBall p.1 (size n) := by
  rintro q ⟨a,_,k⟩
  exact (show dist q p.1 ≤ dist (q,a) p from le_max_left _ _).trans (h.2.2.1 k)

def center (o : Event) (X : KruskalRadius.Plane) (ε : ℝ) : Event :=
  (o.1 + ε • X,o.2)

/-- The interval calibration is in regular coordinates. Its quadratic
term for radial displacements is the measured metric at the event.
Higher-order terms may depend on both endpoints. -/
structure Lens (R : ℝ) (o : Event) where
  box : Set Event
  around : box ∈ 𝓝 o
  within : box ⊆ domain
  σ : Event × Event → ℝ
  U : Event × Event → ℂ
  V : Event × Event → ℂ
  H : Event × Event → ℂ
  shape : ∀ x ∈ box, ∀ y ∈ box,
    ContDiffAt ℝ ∞ σ (x,y) ∧ ContDiffAt ℝ ∞ U (x,y) ∧
    ContDiffAt ℝ ∞ V (x,y) ∧ ContDiffAt ℝ ∞ H (x,y)
  diagonal : ∀ x ∈ box, physical x → σ (x,x) = 0 ∧ U (x,x) = 1
  radial : ∀ X Y : KruskalRadius.Plane, ∃ d : ℝ → ℝ, ContDiffAt ℝ ∞ d 0 ∧
    ∀ᶠ ε in 𝓝 (0:ℝ), σ (center o X ε,center o Y ε) =
      ε^2 * (KruskalMetric.line R o.1 (Y-X) 0 + ε * d ε)

def time (p : Event) := p.1.1 + p.1.2
def direction (z : Event × Event) : ℝ := if time z.1 < time z.2 then -1 else 1

variable {R : ℝ} {o : Event} (L : Lens R o)

def gap (δ : ℝ) (z : Event × Event) : ℂ :=
  L.σ z + Complex.I * δ * (time z.1 - time z.2) + (δ:ℂ)^2

def regulated (δ : ℝ) (z : Event × Event) :=
  L.U z / (4 * (π:ℂ)^2 * gap L δ z) + Complex.log (gap L δ z) * L.V z

/-- Timelike boundary value in the selected time ordering. -/
def pole (z : Event × Event) :=
  L.U z / (4 * (π:ℂ)^2 * L.σ z) +
    (Real.log (L.σ z) + Complex.I * π * direction z) * L.V z

def amplitude (f g : Test) (K : Event × Event → ℂ) (z : Event × Event) : ℂ :=
  f z.1 * g z.2 * K z

def smear (R : ℝ) (f g : Test) (K : Event × Event → ℂ) : ℂ :=
  ∫ z, amplitude f g K z ∂(measure R).prod (measure R)

/-- A smooth remainder for the distribution, with a local zero-width
measurement away from the singular cone. -/
def regular (C : Test → Test → ℂ) : Prop :=
  (∀ f g : Test, tsupport f ⊆ L.box → tsupport g ⊆ L.box →
    Tendsto (fun n => smear R f g (regulated L (size n))) atTop
      (𝓝 (C f g - smear R f g L.H))) ∧
  ∀ p ∈ L.box, physical p → ∀ q ∈ L.box, physical q → L.σ (p,q) < 0 →
    ∃ f g : ℕ → Test, (∀ n, spot R p n (f n)) ∧ (∀ n, spot R q n (g n)) ∧
      Tendsto (fun n => C (f n) (g n)) atTop (𝓝 (pole L (p,q) + L.H (p,q)))

/-- The two calibrations compare finite readings with the *same*
smooth remainder. They do not use a thermal state or time period. -/
structure Scan (a : Levels) : Prop where
  remainder : ∀ f g : Test, tsupport f ⊆ L.box → tsupport g ⊆ L.box →
    Integrable (amplitude f g L.H) ((measure R).prod (measure R)) ∧
    (∀ n, Integrable (amplitude f g (regulated L (size n))) ((measure R).prod (measure R))) ∧
    Tendsto (fun n => a n f g - smear R f g (regulated L (size n))) atTop
      (𝓝 (smear R f g L.H))
  spots : ∀ p ∈ L.box, physical p → ∀ q ∈ L.box, physical q → L.σ (p,q) < 0 →
    ∀ n, ∃ f g : Test, spot R p n f ∧ spot R q n g ∧ ∀ᶠ k in atTop,
      dist (a k f g - pole L (p,q)) (L.H (p,q)) ≤ size n

end ScalarPatches

def SourceNode.A19.scalarPatches (R : ℝ) (a : ScalarPatches.Levels) : Prop :=
  ∀ o, ScalarPatches.physical o → ∃ L : ScalarPatches.Lens R o, ScalarPatches.Scan L a

namespace ScalarPatches
variable {R : ℝ} {o : Event} {L : Lens R o} {a : Levels} {C : Test → Test → ℂ}

theorem recover (scan : Scan L a) (limit : ∀ f g, Tendsto (fun n => a n f g) atTop (𝓝 (C f g))) :
    regular L C := by
  constructor
  · intro f g hf hg
    have h := (limit f g).sub (scan.remainder f g hf hg).2.2
    simpa only [sub_sub_cancel] using h
  intro p hp phys q hq actual timeLike
  choose f g hf hg bound using scan.spots p hp phys q hq actual timeLike
  refine ⟨f,g,hf,hg,?_⟩
  have upper (n) : dist (C (f n) (g n)) (pole L (p,q) + L.H (p,q)) ≤ size n := by
    have le := le_of_tendsto (((limit (f n) (g n)).sub_const (pole L (p,q))).dist
      (tendsto_const_nhds (x := L.H (p,q)))) (bound n)
    simpa only [dist_eq_norm,sub_sub] using le
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) upper)

end ScalarPatches
end
end FromAxioms
