import CheckOddCopies
import CheckSpatialFloor

/-!
# A positive fraction of the score on a spatial slab suffices

Test the unit spatial energy difference with one wall detector odd
under reflection through the center of its supporting slab. The
fraction captured can be arbitrarily small but fixed. The permitted
slab width grows with the square root of physical time.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

attribute [local instance] Mirror.periodic_prob

namespace SideMirror
open Spatial
variable {g : GaugeGroup} {l : ℕ+} {T N w R : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def gradient (f : C(Configuration g l,ℂ)) (z : Offset l) := f - moved f z

theorem gradient_change (f : C(Configuration g l,ℂ)) (z : Offset l) :
    let F := gradient f z
    rp ν β (moved F z-F) (moved F z-F) =
      2*(4*(rp ν β f f-rp ν β f (moved f z)) -
        (rp ν β f f-rp ν β f (moved f (twiceOffset z)))) := by
  intro F
  have x : F - (-1:ℝ) • moved F z = f - moved f (twiceOffset z) := by
    have u : moved F z = moved f z - moved f (twiceOffset z) := by
      rw [← moved_twice]; rfl
    rw [u,neg_one_smul,sub_neg_eq_add]
    unfold F gradient
    abel
  have j := change_sq ν β f (twiceOffset z)
  rw [← x] at j
  have k : rp ν β F F = 2*(rp ν β f f-rp ν β f (moved f z)) := change_sq ν β f z
  have e := moved_pair ν β z F F
  unfold rp at *
  rw [sub_left,sub_right,sub_right,scale_left,scale_right,scale_left,scale_right] at j
  rw [sub_left,sub_right,sub_right]
  linarith only [j,k,e]

theorem odd_gradient (h : l.val = 2*T) {f a : C(Configuration g l,ℂ)}
    (v : ∀ U V, EqOn U V (front l T) → f U = f V)
    (σ : Equiv.Perm Axis) (y : Site l) (z : Offset l) (e : z.val = sites σ l (jump l R))
    (p : OddBlock (w*R) a) (u : OnWalls T (a.comp (frame σ g y)))
    (b : 0 < N) (q : 0 < w) (r : N*(w*R) ≤ T)
    (good : 8*(rp ν β f f - rp ν β f (moved f z)) ≤
      (N:ℝ)*score (wilsonLaw g l β ν) (gradient f z) (a.comp (frame σ g y))) :
    rp ν β f f - rp ν β f (moved f z) ≤ (N:ℝ)^3 * (2*(w:ℝ))^2 *
      (4*(rp ν β f f-rp ν β f (moved f z)) -
        (rp ν β f f-rp ν β f (moved f (twiceOffset z)))) := by
  have j (x : Offset l) : InSlab T (moved f x) :=
    fun _ _ c => v _ _ fun _ k => c (Or.inl (inside x k))
  have x : InSlab T f := fun _ _ c => v _ _ (c.mono subset_union_left)
  have d : InSlab T (moved (gradient f z) z) := by
    have eq : moved (gradient f z) z = moved f z - moved f (twiceOffset z) := by
      rw [← moved_twice]; rfl
    rw [eq]
    exact (j z).sub (j _)
  have k : rp ν β (gradient f z) (gradient f z) =
      2*(rp ν β f f-rp ν β f (moved f z)) := change_sq ν β f z
  have l' := odd_spread σ y ν β h z e p u b q r (f:=gradient f z) (x.sub (j z)) d
    (by rw [k]; linarith only [good])
  have o := gradient_change ν β f z
  dsimp only at o
  rw [o,k] at l'
  linarith only [l']

end SideMirror

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {N w n : ℕ} {D : ℝ}

theorem unit_grid (b : ℕ × ℕ) (a : i ∈ side timeAxis) :
    (M.gridStep b a 1).val = sites (Equiv.swap timeAxis i) _
      (jump _ (M.run.family.denominator b.2).val) := by
  let C := M.run.family
  funext j
  have v : symmetric C b.2 (((1:ℕ):ℝ) • axis i) j =
      if j = i then ((C.denominator b.2).val:ℤ) else 0 := by
    by_cases h : j = i
    · subst j
      simp [symmetric,axis]
    simp [symmetric,axis,h]
  change (symmetric C b.2 (((1:ℕ):ℝ) • axis i) j :
      ZMod (C.period (M.data.periods b.1) * C.denominator b.2).val) = _
  rw [v]
  by_cases h : j = i
  · subst j
    simp [SideMirror.sites,jump,C]
    exact Int.cast_natCast _
  have q : (Equiv.swap timeAxis i).symm j ≠ timeAxis := by
    intro k
    apply h
    rw [← (Equiv.swap timeAxis i).apply_symm_apply j,k,Equiv.swap_apply_left]
  simp only [SideMirror.sites,jump,Equiv.coe_fn_mk,Pi.single_eq_of_ne q,if_neg h,Int.cast_zero]


def oddTrial (a : i ∈ side timeAxis) (N : ℕ) (D : ℝ) (x : ℕ × ℕ × ℕ) : Prop :=
  let C := M.run.family
  let n := x.1
  let b := x.2
  let m := M.data.periods b.1
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let z := M.gridStep b a 1
  let F := SideMirror.gradient (M.singleInsertion b n) z
  let σ := Equiv.swap timeAxis i
  ∃ w : ℕ, 0 < w ∧ (2*(w:ℝ))^2 ≤ D*stamp n ∧ N*(w*R) ≤ T ∧
    ∃ y A, OddBlock (w*R) A ∧ OnWalls T (A.comp (frame σ G.val y)) ∧
    8*M.unitLoss i x ≤ (N:ℝ)*score (wilsonLaw G.val _ (C.beta b.2 m) C.haar)
      F (A.comp (frame σ G.val y))

theorem odd_trial_bound (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D) :
    ∀ᶠ x in lateBoxes, M.oddTrial a N D x →
      (1/((N:ℝ)^3*D))*M.unitLoss i x ≤ stamp x.1 * M.unitBend i x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  filter_upwards [vis,M.bend_positive a] with x v j
  rintro ⟨w,u,d,r,y,A,b,c,g⟩
  have k := M.raw_formula x.2 a x.1 1
  have t := M.raw_formula x.2 a x.1 (2*1)
  rw [M.grid_twice] at t
  norm_num only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_one] at k t
  rw [unitLoss,k] at g
  have f := odd_gradient M.run.family.haar _ (even_period M.data.trajectory _ _) v
    (Equiv.swap timeAxis i) y _ (M.unit_grid _ a) b c p u r g
  have z : M.unitLoss i x ≤ (N:ℝ)^3*(2*(w:ℝ))^2*M.unitBend i x := by
    rw [unitBend,unitLoss,k,t]
    exact f
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [z,mul_le_mul_of_nonneg_right d (mul_pos
    (show 0 < (N:ℝ)^3 by positivity) j).le]

theorem odd_three (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D)
    (h : ∃ᶠ x in lateBoxes, M.oddTrial a N D x) :
    M.ThreeReadings i (1/((N:ℝ)^3*D)) :=
  (h.and_eventually (M.odd_trial_bound a p q)).mono fun _ u => u.2 u.1

theorem odd_rate (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D)
    (h : ∃ᶠ x in lateBoxes, M.oddTrial a N D x) :
    5/(27*(N:ℝ)^3*D) ≤ M.energyRate := by
  rw [show 5/(27*(N:ℝ)^3*D) = 5/27*(1/((N:ℝ)^3*D)) by ring]
  linarith only [M.three_bound a (M.odd_three a p q h)]

theorem odd_gap (a : i ∈ side timeAxis) (p : 0 < N) (q : 0 < D)
    (h : ∃ᶠ x in lateBoxes, M.oddTrial a N D x) :
    let δ := 1/(43200000*(N:ℝ)^3*D)
    0 < δ ∧ Disjoint M.spectrum (Ioo 0 δ) := by
  have g := M.three_gap a (by positivity) (M.odd_three a p q h)
  rwa [show 1/((N:ℝ)^3*D)/43200000 = 1/(43200000*(N:ℝ)^3*D) by ring] at g

end MatchedModel

open MatchedModel in
theorem matched_of_odd
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ N : ℕ,
      0 < N ∧ ∃ D : ℝ, 0 < D ∧ ∃ᶠ x in lateBoxes, M.oddTrial a N D x) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,N,p,D,q,u⟩ := h G
  exact ⟨M,_,M.odd_gap a p q u⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.odd_rate
#print axioms WilsonPublicCheck.matched_of_odd
