import CheckOffsets
import math.WilsonRegions

/-!
# Recovering Wilson wall fluctuations from a spatial region

Spatial reflection estimates on the full lattice control the extra
variance recovered when a region's boundary is augmented by its interior.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace Spatial
variable {g : GaugeGroup} {l : ℕ+}
open WilsonResampling
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def travelBy (z : Offset l) (i : ℕ) :
    Relabel (productLaw l ν) (density (action g l β)) where
  σ := slide (i • z.val)
  T := shifted g (i • z.val)
  apply _ _ := rfl
  prior := rearrange_haar ν _
  weight := weight_shifted β _

theorem travel_step (z : Offset l) (i : ℕ) (U : Configuration g l) :
    (travelBy ν β z (i+1)).T U = (travelBy ν β z 1).T ((travelBy ν β z i).T U) := by
  funext j
  change U (j.1 + (i+1) • z.val,j.2) = U (j.1 + (1:ℕ) • z.val + i • z.val,j.2)
  rw [add_smul,add_assoc,add_comm (i • z.val)]

theorem travel_inside (z : Offset l) (T i : ℕ) :
    (travelBy ν β z i).σ ⁻¹' front l T = front l T := by
  ext j
  change slide (i • z.val) j ∈ front l T ↔ _
  simp [front,slide,height,z.property]

theorem unit_cost {T : ℕ} (h : l.val = 2*T) (z : Offset l)
    (f : C(Configuration g l,ℂ))
    (v : ∀ U V, EqOn U V (front l T) → f U = f V) :
    wallVariance (productLaw l ν) (density (action g l β)) (density_pos _) (front l T)
      (f.comp (travelBy ν β z 1).T - f) ≤
      2*(innerAt ν β f f - innerAt ν β f (f.comp (shifted g z.val))) := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  let w := f.comp (shifted g z.val)
  have a : ∀ U V, EqOn U V (front l T ∪ walls l T) → (w-f) U = (w-f) V := by
    intro U V e
    exact congrArg₂ (· - ·) (v (shifted g z.val U) (shifted g z.val V)
      (fun _ j => e (Or.inl (inside z j)))) (v _ _ (e.mono subset_union_left))
  have b := mirror_variance ν β h _ a
  have d : innerAt ν β w w = innerAt ν β f f := translated_norm ν β z f
  rw [show (travelBy ν β z 1).T = shifted g z.val by change shifted g ((1:ℕ) • z.val) = _; rw [one_smul]]
  unfold innerAt at d ⊢
  rw [WilsonPairing.sub_left,WilsonPairing.sub_right,WilsonPairing.sub_right,d,
    reflect_swap ν l β w f] at b
  change wallVariance _ _ _ _ (w-f) ≤ 2*(_ - WilsonPairing.reflect _ _ f w)
  linarith only [b,sq_nonneg ‖∫ U, (w-f) U ∂wilsonLaw g l β ν‖]

def Separated (z : Offset l) (A S : Set (Link l)) (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint
    (slide (i • z.val) '' A) (slide (j • z.val) '' S)

def recovered (T : ℕ) (A S : Set (Link l)) (f : C(Configuration g l,ℂ)) :=
  wallGain (μ:=productLaw l ν) (density_pos (action g l β)) (front l T) A S f

theorem recovered_bound {T : ℕ} (h : l.val = 2*T) (z : Offset l)
    {A S : Set (Link l)} (a : LocalRatio (density (action g l β)) A S)
    (s : Finset ℕ) (K : ℕ) (k : ∀ i ∈ s, i ≤ K) (b : Separated z A S s)
    (f : C(Configuration g l,ℂ))
    (v : ∀ U V, EqOn U V (front l T) → f U = f V) :
    s.card * recovered ν β T A S f ≤ 2 * wallVariance (productLaw l ν)
      (density (action g l β)) (density_pos _) (front l T) f +
      4*s.card*(K:ℝ)^2 * (innerAt ν β f f - innerAt ν β f (f.comp (shifted g z.val))) := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  have j := wallGain_bound (density_pos _) a (front l T) f (travelBy ν β z) s K k
    b (travel_inside ν β z T) (travel_step ν β z)
  apply j.trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (unit_cost ν β h z f v)
    (by positivity : 0 ≤ 2*(s.card:ℝ)*(K:ℝ)^2)).trans
  exact le_of_eq (by ring)

variable {C : WilsonFamily g} {B : Maxwell.Reference g} (D : WilsonData B C)
  {w : Raw C} (hw : w ∈ Future C) (p : ℕ → ℕ) (b : ℕ × ℕ) (c : WilsonTrajectory B C)

include hw c in
theorem boxes {A S : Set (Link (C.period (p b.1) * C.denominator b.2))}
    (z : Offset (C.period (p b.1) * C.denominator b.2))
    (a : LocalRatio (density (action g _ (C.beta b.2 (p b.1)))) A S)
    (s : Finset ℕ) (K : ℕ) (k : ∀ i ∈ s, i ≤ K) (d : Separated z A S s)
    (n : ℕ) (u : Visible C w 1 (p b.1) b.2) (r : n ≤ horizon C 1 (p b.1)) :
    have := C.probability
    s.card * recovered C.haar (C.beta b.2 (p b.1)) (half C b.2 (p b.1)) A S
      (insertionDelta D b.2 (p b.1) 1 n w) ≤ 2 * measured D p 1 w b n +
      4*s.card*(K:ℝ)^2 * (measured D p 1 w b n - displacedPair D b.2 (p b.1) 1 z w (2*n) 0) := by
  have := C.invariantHaar
  have := C.probability
  have e := recovered_bound C.haar _ (even_period c b.2 (p b.1)) z a s K k d
    (insertionDelta D b.2 (p b.1) 1 n w)
    (fun U V t => congrArg₂ (· - ·) (front_visible u (n+1) (by omega) U V t)
      (front_visible u n (by omega) U V t))
  rw [increment_norm D hw 1 p b c n u r] at e
  rw [two_mul n,move D hw _ _ _ z n 0 n,zero_add]
  exact e

end Spatial

open Mirror WilsonAxes WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

abbrev boxSide (b : ℕ × ℕ) :=
  M.run.family.period (M.data.periods b.1) * M.run.family.denominator b.2

abbrev Area (b : ℕ × ℕ) := Set (Link (M.boxSide b))

def Compatible (b : ℕ × ℕ) (A S : M.Area b) :=
  WilsonResampling.LocalRatio (WilsonResampling.density
    (action G.val _ (M.run.family.beta b.2 (M.data.periods b.1)))) A S

def capture (b : ℕ × ℕ) (n : ℕ) (A S : M.Area b) :=
  have := M.run.family.probability
  Spatial.recovered M.run.family.haar (M.run.family.beta b.2 (M.data.periods b.1))
    (half M.run.family b.2 (M.data.periods b.1)) A S
    (insertionDelta M.data.lattice b.2 (M.data.periods b.1) 1 n M.probe)

theorem capture_nonneg (b : ℕ × ℕ) (n : ℕ) (A S : M.Area b) :
    0 ≤ M.capture b n A S := by
  have := M.run.family.probability
  exact WilsonResampling.wallGain_nonneg _ _ _ _ _

def oneStep (b : ℕ × ℕ) {i : Axis} (e : i ∈ side timeAxis) :=
  M.offset b ((1:ℝ) • axis i) (by simp [axis,(side_iff.mp e).symm])

theorem side_loss {b : ℕ × ℕ} {n : ℕ} (a : ∀ z, |M.response b n z| ≤ M.reading b n)
    {i : Axis} (e : i ∈ side timeAxis) :
    M.reading b n - M.response b n (M.oneStep b e) ≤ M.lossReading b n 1 := by
  have j (u : Axis) (r : u ∈ side timeAxis) (s : ℝ) :
      0 ≤ M.reading b n - M.lateral b n u s := by
    rw [lateral,dif_pos r]
    exact sub_nonneg.mpr (abs_le.mp (a _)).2
  have w : M.lateral b n i 1 = M.response b n (M.oneStep b e) := dif_pos e
  rw [← w]
  apply le_trans (le_add_of_nonneg_right (j i e (-1)))
  exact Finset.single_le_sum (f:=fun k => (M.reading b n - M.lateral b n k 1) +
    (M.reading b n - M.lateral b n k (-1)))
    (fun u r => add_nonneg (j u r _) (j u r _)) e

theorem regional_bound :
    ∀ᶠ b in latticeLimit, ∀ n, n ≤ M.room b →
      ∀ (A S : M.Area b), M.Compatible b A S → ∀ (i : Axis) (e : i ∈ side timeAxis)
      (s : Finset ℕ) (K : ℕ), (∀ j ∈ s, j ≤ K) → Spatial.Separated (M.oneStep b e) A S s →
        s.card * M.capture b n A S ≤ 2 * M.reading b n +
          4*s.card*(K:ℝ)^2 * M.lossReading b n 1 := by
  filter_upwards [M.response_max,visible_eventually M.data.lattice M.data.trajectory
    M.data.increasing 1 M.probe_future] with b d v
  intro n r A S a i e s K k t
  exact (Spatial.boxes M.data.lattice M.probe_future M.data.periods b M.data.trajectory
    _ a s K k t n v r).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (M.side_loss (d n r).2 e) (by positivity)) _)

/-- In a theory with spectrum accumulating at zero, adding the interior
recovers a vanishing fraction of the signal, uniformly over regions
admitting enough separated translates on the square-root scale. -/
theorem diffuse_of_no_gap (a : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {ε : ℝ} (q : 0 < ε) :
    ∃ m : ℕ, ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop, ∀ᶠ b in latticeLimit,
    ∀ (A S : M.Area b), M.Compatible b A S → ∀ (i : Axis) (e : i ∈ side timeAxis)
    (s : Finset ℕ) (K : ℕ), m ≤ s.card → (K:ℝ)^2 ≤ D * stamp n →
      (∀ j ∈ s, j ≤ K) → Spatial.Separated (M.oneStep b e) A S s →
      M.capture b n A S ≤ ε * M.reading b n := by
  obtain ⟨m,c⟩ := exists_nat_gt (4/ε)
  refine ⟨m,fun D p => ?_⟩
  filter_upwards [M.lossless_of_no_gap a (by positivity : 0 < ε/(8*D))] with n h
  filter_upwards [M.regional_bound,M.lossReading_bounds,h,
    M.room_limit.eventually (eventually_ge_atTop n)] with b r j t u
  intro A S y i e s K m₁ k v w
  have d := r n u A S y i e s K v w
  have z : 4/ε < (s.card:ℝ) := c.trans_le (by exact_mod_cast m₁)
  have o := (div_lt_iff₀ q).mp z
  have l : (0:ℝ) < s.card := lt_trans (by positivity) z
  have x : 4*s.card*(K:ℝ)^2*M.lossReading b n 1 ≤
      (s.card:ℝ)*ε*M.reading b n/2 := by
    calc
      _ = 4*s.card*((K:ℝ)^2*M.lossReading b n 1) := mul_assoc _ _ _
      _ ≤ 4*s.card*(D * stamp n * M.lossReading b n 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (j n u 1).1) (by positivity)
      _ ≤ 4*s.card*(D * (ε/(8*D) * M.reading b n)) := by
        rw [mul_assoc D]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.le p.le) (by positivity)
      _ = _ := by field_simp; ring
  apply le_of_mul_le_mul_left _ l
  linarith only [d,x,mul_le_mul_of_nonneg_right o.le (M.nonnegative b n)]

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Spatial.recovered_bound
#print axioms WilsonPublicCheck.MatchedModel.regional_bound
#print axioms WilsonPublicCheck.MatchedModel.diffuse_of_no_gap
