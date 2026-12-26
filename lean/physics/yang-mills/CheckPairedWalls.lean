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

/-- The two trials can depend on n, d, the period and the cutoff.
Only the excess over one half and the physical scale must be uniform. -/
def PairedWalls (a : i ∈ side timeAxis) (D c : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ d : ℕ, 0 < d → D*stamp n ≤ (d:ℝ)^2 → 2*(d:ℝ) ≤ stamp n+2 →
    ∃ᶠ b in latticeLimit, M.pairedTrial a c n d b

end MatchedModel

end
end WilsonPublicCheck
