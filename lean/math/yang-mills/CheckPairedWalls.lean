import CheckPairScore
import CheckSpatialDoubling

/-!
# A Wilson wall test for the mass gap

For an integer physical distance d, take the two spatial differences
from a common midpoint toward the left and the right. Test them with
a pair of wall functions related by a side reflection. An average
score strictly above one half of the attainable score rules out
near-quadratic growth of the loss from d to 2d.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace SideMirror
open Spatial
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable {f : C(Configuration g l,ℂ)} {c : ℝ}

def moved (f : C(Configuration g l,ℂ)) (z : Offset l) := f.comp (shifted g z.val)

def twiceOffset (z : Offset l) : Offset l :=
  ⟨z.val+z.val,by simp [z.property]⟩

theorem moved_twice (f : C(Configuration g l,ℂ)) (z : Offset l) :
    moved (moved f z) z = moved f (twiceOffset z) := by
  apply ContinuousMap.ext
  intro U
  apply congrArg f
  funext j
  change U (j.1+z.val+z.val,j.2) = U (j.1+(z.val+z.val),j.2)
  rw [add_assoc]

theorem change_sq (f : C(Configuration g l,ℂ)) (z : Offset l) :
    rp ν β (f - moved f z) (f - moved f z) =
      2*(rp ν β f f - rp ν β f (moved f z)) := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]; exact tilt_prob _ _ (density_pos _)
  have k : rp ν β (moved f z) (moved f z) = rp ν β f f := Spatial.translated_norm ν β z f
  unfold rp at *
  rw [sub_left,sub_right,sub_right,k,reflect_swap ν l β (moved f z) f]
  ring1

theorem reverse_change_sq (f : C(Configuration g l,ℂ)) (z : Offset l) :
    rp ν β (moved f (twiceOffset z) - moved f z) (moved f (twiceOffset z) - moved f z) =
      2*(rp ν β f f - rp ν β f (moved f z)) := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]; exact tilt_prob _ _ (density_pos _)
  let j := moved f z - f
  have eq : moved f (twiceOffset z) - moved f z = moved j z := by
    rw [← moved_twice]; rfl
  have k : rp ν β (moved j z) (moved j z) = rp ν β j j := Spatial.translated_norm ν β z j
  rw [eq,k,← change_sq ν β f z]
  unfold j rp
  simp only [sub_left,sub_right]
  ring1

theorem paired_loss (h : l.val = 2*T) (z : Offset l)
    (w : ∀ U V, EqOn U V (front l T) → f U = f V)
    (p : 0 < c) (e : c ≤ 1) {σ : Equiv.Perm Axis}
    (r : Fits ν β σ T (f - moved f z) (moved f (twiceOffset z) - moved f z)
      (2*(rp ν β f f - rp ν β f (moved f z))) c) :
    rp ν β f f - rp ν β f (moved f (twiceOffset z)) ≤
      (4-4*c^2)*(rp ν β f f - rp ν β f (moved f z)) := by
  have a : InSlab T f := fun _ _ b => w _ _ (b.mono subset_union_left)
  have j (u : Offset l) : InSlab T (moved f u) :=
    fun _ _ b => w _ _ fun _ k => b (Or.inl (inside u k))
  have k := fit_bound ν β h (a.sub (j z)) ((j _).sub (j z))
    (change_sq ν β f z) (reverse_change_sq ν β f z) p e r
  rw [sub_sub_sub_cancel_right,change_sq] at k
  linarith only [k]

end SideMirror

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n d : ℕ} {D c : ℝ}

def gridStep (b : ℕ × ℕ) (a : i ∈ side timeAxis) (d : ℕ) :=
  M.offset b ((d:ℝ) • axis i) (by simp [axis,(side_iff.mp a).symm])

theorem grid_twice (b : ℕ × ℕ) (a : i ∈ side timeAxis) (d : ℕ) :
    M.gridStep b a (2*d) = twiceOffset (M.gridStep b a d) := by
  apply Subtype.ext
  funext j
  let C := M.run.family
  have v (k : ℕ) : symmetric C b.2 ((k:ℝ) • axis i) j =
      if j = i then ((C.denominator b.2).val:ℤ) * k else 0 := by
    by_cases h : j = i
    · subst j
      simp [symmetric,axis,not_lt_of_ge (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      exact_mod_cast round_intCast (α:=ℝ) (((C.denominator b.2).val:ℤ) * k)
    simp [symmetric,axis,h]
  change (symmetric C b.2 (((2*d:ℕ):ℝ) • axis i) j :
      ZMod (C.period (M.data.periods b.1) * C.denominator b.2).val) =
    ↑(symmetric C b.2 ((d:ℝ) • axis i) j) + ↑(symmetric C b.2 ((d:ℝ) • axis i) j)
  rw [← Int.cast_add,v,v]
  congr 1
  split
  · push_cast
    ring1
  rw [zero_add]

def pairedTrial (a : i ∈ side timeAxis) (c : ℝ) (n d : ℕ) (b : ℕ × ℕ) : Prop :=
  let C := M.run.family
  let m := M.data.periods b.1
  let N := b.2
  let f := insertionDelta M.data.lattice N m 1 n M.probe
  let z := M.gridStep b a d
  Fits C.haar (C.beta N m) (Equiv.swap timeAxis i) (half C N m)
    (f - moved f z) (moved f (twiceOffset z) - moved f z)
    (2*(M.reading b n - M.lateral b n i d)) c


theorem paired_finite (a : i ∈ side timeAxis) (p : 0 < c) (e : c ≤ 1) (n d : ℕ) :
    ∀ᶠ b in latticeLimit, M.pairedTrial a c n d b →
      M.reading b n - M.lateral b n i (2*d) ≤
        (4-4*c^2)*(M.reading b n - M.lateral b n i d) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop n)] with b x y
  unfold room at y
  let C := M.run.family
  let m := M.data.periods b.1
  let N := b.2
  let f := insertionDelta M.data.lattice N m 1 n M.probe
  let P := rp C.haar (C.beta N m) (l:=C.period m*C.denominator N)
  have v : ∀ U V, EqOn U V (front _ (half C N m)) → f U = f V :=
    fun U V q => congrArg₂ (· - ·) (front_visible x (n+1) (by omega) U V q)
      (front_visible x n (by omega) U V q)
  have j : M.reading b n = P f f :=
    (Spatial.increment_norm M.data.lattice M.probe_future 1 M.data.periods b
      M.data.trajectory n x y).symm
  have k (u : ℕ) : M.lateral b n i u = P f (moved f (M.gridStep b a u)) := by
    rw [lateral,dif_pos a,response,two_mul,Spatial.move _ M.probe_future _ _ _ _ n 0 n,
      zero_add]
    rfl
  have w : (2:ℝ)*d = ((2*d:ℕ):ℝ) := by push_cast; rfl
  intro r
  unfold pairedTrial at r
  dsimp only at r
  rw [j,k] at r
  rw [w,j,k,k,M.grid_twice]
  exact paired_loss C.haar _ (even_period M.data.trajectory N m) (M.gridStep b a d) v p e r

theorem paired_doubling (a : i ∈ side timeAxis) (p : 0 < c) (e : c ≤ 1)
    (h : ∃ᶠ b in latticeLimit, M.pairedTrial a c n d b) :
    M.sideLoss i n (2*d) ≤ (4-4*c^2)*M.sideLoss i n d := by
  apply le_of_tendsto_of_tendsto_of_frequently
    ((M.reading_limit n).sub (M.lateral_limit a n (2*d)))
    (((M.reading_limit n).sub (M.lateral_limit a n d)).const_mul _)
  exact (h.and_eventually (M.paired_finite a p e n d)).mono fun _ b => b.2 b.1

/-- The two trials can depend on n, d, the period and the cutoff.
Only the excess over one half and the physical scale must be uniform. -/
def PairedWalls (a : i ∈ side timeAxis) (D c : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ d : ℕ, 0 < d → D*stamp n ≤ (d:ℝ)^2 → 2*(d:ℝ) ≤ stamp n+2 →
    ∃ᶠ b in latticeLimit, M.pairedTrial a c n d b

/-- An explicit excluded interval for any integer k with
(1-c²)^k < 1/100. The constants allow for integer rounding. -/
theorem quantitative_paired (a : i ∈ side timeAxis) (v : 0 < D) (p : 0 < c) (e : c ≤ 1)
    (h : M.PairedWalls a D c) {k : ℕ} (u : (1-c^2)^k < 1/100) :
    let δ := 3/(20*4^k*D)
    δ ≤ M.energyRate ∧ 0 < δ/8000000 ∧ Disjoint M.spectrum (Ioo 0 (δ/8000000)) := by
  have r : 3/(20*4^k*D) ≤ M.energyRate := by
    refine M.lower_of_doubling a v (q:=4-4*c^2) (by nlinarith) (k:=k) ?_ ?_
    · rwa [show (4-4*c^2)/4 = 1-c^2 by ring]
    filter_upwards [h] with n w
    exact fun d j f b => M.paired_doubling a p e (w d j f b)
  have b : 0 < 3/(20*4^k*D) := by positivity
  exact ⟨r,by positivity,M.data.energy_gap b ((M.fast_iff b).mpr r)⟩

theorem rate_of_paired (a : i ∈ side timeAxis) (v : 0 < D) (p : 0 < c) (e : c ≤ 1)
    (h : M.PairedWalls a D c) : 0 < M.energyRate := by
  refine M.rate_of_doubling a v (q:=4-4*c^2) (by nlinarith) (by nlinarith) ?_
  filter_upwards [h] with n w
  exact fun d u r b => M.paired_doubling a p e (w d u r b)

theorem gap_of_paired (a : i ∈ side timeAxis) (v : 0 < D) (p : 0 < c) (e : c ≤ 1)
    (h : M.PairedWalls a D c) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have r := M.rate_of_paired a v p e h
  exact ⟨_,by positivity,M.gap_of_energyRate r⟩

end MatchedModel

theorem matched_of_paired
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ D c : ℝ,
      0 < D ∧ 0 < c ∧ c ≤ 1 ∧ M.PairedWalls a D c) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,D,c,v,p,e,w⟩ := h G
  exact ⟨M,M.gap_of_paired a v p e w⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.paired_finite
#print axioms WilsonPublicCheck.MatchedModel.paired_doubling
#print axioms WilsonPublicCheck.MatchedModel.quantitative_paired
#print axioms WilsonPublicCheck.MatchedModel.gap_of_paired
#print axioms WilsonPublicCheck.matched_of_paired
