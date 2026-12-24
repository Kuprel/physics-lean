import math.PalatiniDensity
import math.StationaryGeometry
import math.StaticExperiments

/-!
# From local work comparisons to the stationary surface theorem

The instrument compares first variations before integration by parts.
Apply a single-component displacement to isolate each Euler equation.
The normal boost may at first have a different rate at each event.
-/
namespace Theory
noncomputable section
open MeasureTheory Set NoetherPotential CovariantDensity
  PalatiniDensity BifurcationCharge

variable {A X : Type*} [CommRing A] [Algebra ℝ A] [MeasurableSpace X]

namespace SurfaceReadings

/-- In a freely varied component the measured variation is accounted
for by work at the boundary. -/
def balanced {I : Type*} [Fintype I] (d : Chart 4 A) (read : A → A)
    (P : Partials 4 I A) : Prop :=
  ∀ v : I → A, read (P.vary d v) = read (NoetherPotential.div d (P.potential v))

theorem field_eq {I : Type*} [Fintype I] {d : Chart 4 A} {read : A → A}
    {P : Partials 4 I A} (detect : Function.Injective read) (h : balanced d read P) :
    ∀ i, P.euler d i = 0 := by
  classical
  intro i
  have e := detect (h (Pi.single i 1))
  rw [P.variation] at e
  simpa [Pi.single_apply] using e

structure PatchTest (p : Patch A) (G c Λ rate : ℝ) : Prop where
  inverse : p.g * p.gi = 1
  symmetric : p.g.transpose = p.g
  volume : p.ev p.v = 1
  rods : ∀ i j, p.ev (p.gi i j) = Horizon.eta i j
  centre : ∀ i, p.ev (p.ξ i) = 0
  change : ∀ i j, p.ev (p.D.d j (p.ξ i)) =
    StationaryGeometry.boost rate (Pi.single j 1) i
  work : let T := theory p G c Λ 0
         ∃ read : A → A, Function.Injective read ∧
           balanced p.D read T.tensor ∧ balanced p.D read T.conn ∧
           ∀ ξ, read (T.tensor.vary p.D (T.tensorLie ξ) +
             T.conn.vary p.D (CovariantDensity.lie p.D T.Γ ξ)) =
             read (NoetherPotential.div p.D (fun i => T.L * ξ i))
end SurfaceReadings

namespace SurfaceReadings
variable {p : Patch A} {μ : Measure X} {F : X → Patch A} {G c Λ k ℏ kB : ℝ}
  {rate : X → ℝ}

theorem local_solution (h : PatchTest p G c Λ k) : Solution p G c Λ 0 k := by
  obtain ⟨read,detect,tensor,conn,chart⟩ := h.work
  refine ⟨⟨h.inverse,h.symmetric,h.volume,Matrix.ext h.rods⟩,?_,
    ⟨field_eq detect tensor,field_eq detect conn⟩,fun ξ => detect (chart ξ)⟩
  obtain ⟨_,kill,tan,normal⟩ := StationaryGeometry.fixed k
  have v (i j) : (event p G c Λ 0).velocity i j =
      StationaryGeometry.boost k (Pi.single j 1) i := h.change i j
  refine ⟨h.centre,fun i j => ?_,fun i j hj => ?_,?_⟩
  · rw [v,v]
    exact kill i j
  · rw [v,tan j hj]
    rfl
  · rw [v]
    exact normal

/-- A rate with zero derivative along a path between any two sites is constant. The sites carry no
topology and the path may jump, so the hypothesis already says that the rate is constant. -/
theorem parallel_rate (rate : X → ℝ) (start : ∃ x, 0 < rate x)
    (connect : ∀ x y, ∃ p : ℝ → X, p 0 = x ∧ p 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => rate (p u)) 0 t) :
    ∃ r, r ≠ 0 ∧ ∀ x, rate x = r := by
  obtain ⟨o,ho⟩ := start
  refine ⟨rate o,ho.ne',fun x => ?_⟩
  obtain ⟨p,a,b,h⟩ := connect o x
  have c : ContinuousOn (fun t => rate (p t)) (Icc 0 1) :=
    fun t ht => (h t ht).continuousAt.continuousWithinAt
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) zero_lt_one c
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  simpa [a,b,sub_eq_zero] using e.symm

theorem geometry (start : ∃ x, 0 < rate x)
    (connect : ∀ x y, ∃ p : ℝ → X, p 0 = x ∧ p 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => rate (p u)) 0 t)
    (patch : ∀ᵐ x ∂μ, PatchTest (F x) G c Λ (rate x)) :
    ∃ κ : ℝ, κ ≠ 0 ∧ (∀ x, rate x = κ) ∧ ∀ᵐ x ∂μ, Solution (F x) G c Λ 0 κ := by
  obtain ⟨κ,hκ,eq⟩ := parallel_rate rate start connect
  refine ⟨κ,hκ,eq,patch.mono fun x h => ?_⟩
  rw [← eq x]
  exact local_solution h

theorem area_of_solution [IsFiniteMeasure μ] (hg : 0 < G) (hc : 0 < c)
    (hh : 0 < ℏ) (kB : ℝ)
    (h : ∃ κ : ℝ, κ ≠ 0 ∧ (∀ x, rate x = κ) ∧ ∀ᵐ x ∂μ, Solution (F x) G c Λ 0 κ) :
    ∃ κ : ℝ, κ ≠ 0 ∧ (∀ x, rate x = κ) ∧
      WaldEntropy.entropy μ (fun x => event (F x) G c Λ 0) ℏ kB κ =
        kB * WaldEntropy.area μ / (4 * (G * ℏ / c^3)) := by
  obtain ⟨κ,hκ,eq,sites⟩ := h
  exact ⟨κ,hκ,eq,PalatiniDensity.black_hole_area_entropy hκ hg hc hh sites⟩
end SurfaceReadings
end
end Theory
