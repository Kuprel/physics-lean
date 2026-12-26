import math.WardSeries

set_option autoImplicit false

/-!
# A compactly supported one-loop example for the Ward identity

Retain one open electron line and one fixed pair of photon indices.
Cut off the loop momentum on a small ball avoiding both electron poles.
This supplies ordinary Lebesgue integrals with real momenta. The cutoff
is used only for the open line. No translation of a cutoff integral,
closed-loop regularization or removal of the cutoff is asserted.
-/
namespace Theory.WardTakahashi.Cutoff
noncomputable section
open Set MeasureTheory Topology QEDScattering
open Soft (dot gam slash)
open scoped Matrix.Norms.Elementwise
local instance : ContinuousENorm SpinMatrix := SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

variable {p q : Four} {m : ℝ}

private theorem denominator (m : ℝ) (p : Four) :
    Continuous fun k : Loops 1 => dot (p - k 0) (p - k 0) + m ^ 2 := by
  unfold dot
  fun_prop

private theorem away_zero (hp : regular m p) :
    ∀ᶠ k : Loops 1 in 𝓝 0, regular m (p - k 0) :=
  (denominator m p).continuousAt.eventually_ne (by simpa [regular] using hp)

private theorem continuous_electron {K : Set (Loops 1)}
    (h : ∀ k ∈ K, regular m (p - k 0)) :
    ContinuousOn (fun k : Loops 1 => electron m (p - k 0)) K := by
  unfold electron
  apply ((denominator m p).continuousOn.inv₀ h).smul
  unfold slash
  fun_prop

variable (a b : Fin 4)

def link (m : ℝ) (k : Loops 1) : Term :=
  ⟨m,[(gam a,-k 0)],ends 1 (gam b)⟩

open Classical in
def terms (K : Set (Loops 1)) (m : ℝ) (k : Loops 1) :=
  if k ∈ K then [link a b m k] else []

private theorem energy_eq (K : Set (Loops 1)) (m : ℝ) (p : Four) :
    (fun k => value (terms a b K m k) p) =
      K.indicator (fun k => selfIntegrand m p (k 0) a b) := by
  funext k
  by_cases h : k ∈ K <;>
    simp [terms, h, value, link, chain, ends, selfIntegrand, sub_eq_add_neg]

private theorem vertex_eq (K : Set (Loops 1)) (m : ℝ) (p q : Four) (i : Fin 4) :
    (fun k => radiation (terms a b K m k) p q i) =
      K.indicator (fun k => vertexIntegrand m p q (k 0) a b i) := by
  funext k
  by_cases h : k ∈ K <;>
    simp [terms, h, radiation, link, attach, chain, ends, vertexIntegrand, sub_eq_add_neg]

private theorem energy_integrable {K : Set (Loops 1)} (compact : IsCompact K)
    (h : ∀ k ∈ K, regular m (p - k 0)) :
    Integrable (fun k => value (terms a b K m k) p) volume := by
  rw [energy_eq]
  have cont : ContinuousOn (fun k : Loops 1 => selfIntegrand m p (k 0) a b) K := by
    unfold selfIntegrand
    exact (continuousOn_const.mul (continuous_electron h)).mul continuousOn_const
  exact (cont.integrableOn_compact compact).integrable_indicator compact.measurableSet

def batch {K : Set (Loops 1)} (compact : IsCompact K)
    (h : ∀ k ∈ K, regular m (p - k 0) ∧ regular m (p + q - k 0)) :
    Batch (volume : Measure (Loops 1)) q where
  terms := terms a b K m
  r := fun _ => p
  safe := by
    apply ae_of_all
    intro k
    by_cases hk : k ∈ K
    · simpa [terms, hk, away, admissible, link, sub_eq_add_neg] using h k hk
    · simp [terms, hk, away]
  before := energy_integrable a b compact (fun k hk => (h k hk).1)
  after := energy_integrable a b compact (fun k hk => (h k hk).2)
  inserted := by
    intro i
    rw [vertex_eq]
    have l := continuous_electron (m := m) (p := p + q) (K := K) (fun k hk => (h k hk).2)
    have r := continuous_electron (m := m) (p := p) (K := K) (fun k hk => (h k hk).1)
    have cont : ContinuousOn (fun k : Loops 1 => vertexIntegrand m p q (k 0) a b i) K := by
      unfold vertexIntegrand
      exact (continuousOn_const.mul ((l.mul continuousOn_const).mul r)).mul continuousOn_const
    exact (cont.integrableOn_compact compact).integrable_indicator compact.measurableSet

private theorem zero_integrable (n : ℕ) (E : Type) [NormedAddCommGroup E] :
    Integrable (fun _ : Loops n => (0 : E)) volume := integrable_zero _ E _

private def emptyOrder (n : ℕ) (p q : Four) : Graphs n p q where
  line := {
    terms := fun _ => []
    r := fun _ => p
    safe := by simp [away]
    before := zero_integrable n SpinMatrix
    after := zero_integrable n SpinMatrix
    inserted := fun _ => zero_integrable n SpinMatrix }
  momentum _ := rfl
  cycles := []

/-- The first correction has a whole neighborhood of nonempty terms.
The higher orders are zero. -/
theorem example_expansion (hp : regular m p) (hq : regular m (p + q)) :
    ∃ g : Expansion p q, (∀ᶠ k in 𝓝 0, (g 0).line.terms k = [link a b m k]) ∧
      contractedSeries q (fun j => (g j).vertex) =
        (↑(propagator hq fun j => (g j).selfEnergy (p+q))⁻¹ : PowerSeries SpinMatrix) -
        ↑(propagator hp fun j => (g j).selfEnergy p)⁻¹ := by
  obtain ⟨r,hr,ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((away_zero hp).and (away_zero hq))
  let first : Graphs 1 p q :=
    ⟨batch a b (isCompact_closedBall 0 r) (fun _ hk => ok hk),fun _ => rfl,[]⟩
  let g : Expansion p q
    | 0 => first
    | j+1 => emptyOrder (j+1+1) p q
  refine ⟨g,?_,dressed hp hq g⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Loops 1) hr] with k hk
  change terms a b (Metric.closedBall 0 r) m k = _
  simp [terms, hk]

/-- A unit mass, the incoming momentum zero and a spacelike transfer. -/
theorem spacelike_example :
    ∃ g : Expansion 0 ![0,1,0,0], ∀ᶠ k in 𝓝 0,
      (g 0).line.terms k = [link 0 0 1 k] := by
  have hp : regular 1 0 := by simp [regular, dot]
  have hq : regular 1 ((0 : Four) + ![0,1,0,0]) := by
    have h2 : (![0,1,0,0] : Four) 2 = 0 := rfl
    have h3 : (![0,1,0,0] : Four) 3 = 0 := rfl
    norm_num [regular, dot, Fin.sum_univ_four, Forces.eta, Forces.sgn, h2, h3]
  obtain ⟨g,terms,_⟩ := example_expansion 0 0 hp hq
  exact ⟨g,terms⟩

end
end Theory.WardTakahashi.Cutoff
