import CheckRegions

/-!
# Diffusion inside Wilson slabs with no restriction on the other directions

A region can be any subset of a slab, even one chosen separately for
each volume and cutoff. Its interior consists of links all of whose
incident plaquettes remain in the region.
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

def core (S : Set (Link l)) :=
  {e ∈ S | ∀ p : Mirror.Face l, e ∈ boundary p → boundary p ⊆ S}

theorem core_ratio (g : GaugeGroup) (β : ℝ) (S : Set (Link l)) :
    WilsonResampling.LocalRatio (WilsonResampling.density (action g l β)) (core S) S := by
  apply WilsonResampling.density_ratio (action_uses g l β)
  rintro p ⟨x,h,q⟩
  exact q.2 p h

def band (i : Axis) (a : ZMod l.val) (w : ℕ) : Set (Link l) :=
  {e | (e.1 i - a).val < w}

theorem shifted_band {i : Axis} {a : ZMod l.val} {w : ℕ} {z : Site l}
    {e : Link l} (h : e ∈ band i a w)
    {j : ℕ} (b : z i = j) (r : j+w ≤ l.val) :
    j ≤ ((slide z e).1 i - a).val ∧ ((slide z e).1 i - a).val < j+w := by
  change (e.1 i-a).val < w at h
  have d : (slide z e).1 i - a = j + (e.1 i - a) := by
    change e.1 i + z i - a = _
    rw [b]; abel
  rw [d]
  have u : (j:ZMod l.val).val = j := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add_of_lt (by omega),u]
  omega

def places (m L : ℕ) := (Finset.range m).image (fun j => j*L)

theorem places_card (m : ℕ) {L : ℕ} (q : 0 < L) : (places m L).card = m := by
  rw [places,Finset.card_image_of_injective _ (fun i j a => Nat.eq_of_mul_eq_mul_right q a),
    Finset.card_range]

theorem places_le {m L j : ℕ} (h : j ∈ places m L) : j ≤ m*L := by
  obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp h
  exact Nat.mul_le_mul_right _ (Finset.mem_range.mp a).le

theorem band_packing {z : Offset l} {i : Axis} {a : ZMod l.val}
    {m L d : ℕ} (b : z.val i = d) (r : m*L*d ≤ l.val)
    {S : Set (Link l)} (h : S ⊆ band i a (L*d)) :
    Separated z (core S) S (places m L) := by
  have u (j : ℕ) (c : j < m) (e : Link l) (g : e ∈ S) :
      j*L*d ≤ ((slide ((j*L) • z.val) e).1 i - a).val ∧
        ((slide ((j*L) • z.val) e).1 i - a).val < j*L*d + L*d := by
    apply shifted_band (h g)
    · rw [Pi.smul_apply,b,nsmul_eq_mul,← Nat.cast_mul]
    · rw [← add_mul,← Nat.succ_mul]
      exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_right L c)).trans r
  intro x k y q n
  obtain ⟨j,jm,rfl⟩ := Finset.mem_image.mp k
  obtain ⟨t,tm,rfl⟩ := Finset.mem_image.mp q
  apply Set.disjoint_left.mpr
  rintro _ ⟨e,c,rfl⟩ ⟨f,g,v⟩
  have a₁ := u j (Finset.mem_range.mp jm) e c.1
  have a₂ := u t (Finset.mem_range.mp tm) f g
  rw [v] at a₂
  have m₁ (x y : ℕ) (e : x < y) : x*L*d + L*d ≤ y*L*d := by
    rw [← add_mul,← Nat.succ_mul]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right L e)
  rcases lt_trichotomy j t with p|p|p
  · exact a₁.2.not_ge ((m₁ _ _ p).trans a₂.1)
  · exact n (by rw [p])
  exact a₂.2.not_ge ((m₁ _ _ p).trans a₁.1)

end Spatial

open Mirror WilsonAxes WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

def units (b : ℕ × ℕ) := (M.run.family.denominator b.2).val

theorem oneStep_coord (b : ℕ × ℕ) {i : Axis} (e : i ∈ side timeAxis) :
    (M.oneStep b e).val i = M.units b := by
  norm_num [oneStep,offset,node,symmetric,axis,units]

def interiorGain (b : ℕ × ℕ) (n : ℕ) (S : M.Area b) :=
  M.capture b n (Spatial.core S) S

def Narrow (b : ℕ × ℕ) (n : ℕ) (D : ℝ) (S : M.Area b) : Prop :=
  ∃ i ∈ side timeAxis, ∃ (a : ZMod (M.boxSide b).val) (L : ℕ),
    0 < L ∧ (L:ℝ)^2 ≤ D * stamp n ∧ S ⊆ Spatial.band i a (L*M.units b)

theorem enough_period (n m : ℕ) (D : ℝ) :
    ∀ᶠ b in latticeLimit, ∀ L : ℕ, (L:ℝ)^2 ≤ D * stamp n →
      m*L*M.units b ≤ (M.boxSide b).val := by
  obtain ⟨k,r⟩ := exists_nat_gt (D*stamp n)
  have h : Tendsto (fun j => (M.run.family.period (M.data.periods j)).val) atTop atTop :=
    M.run.family.periodStrict.tendsto_atTop.comp M.data.increasing.tendsto_atTop
  apply eventually_curry_iff.mpr
  filter_upwards [h.eventually (eventually_ge_atTop (m*k))] with j b
  refine Eventually.of_forall fun N L f => ?_
  have c : (L:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) L
  have t : L ≤ k := by exact_mod_cast c.trans (f.trans r.le)
  rw [boxSide,PNat.mul_coe]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left m t).trans b)

/-- Uniformly over all three directions, slab locations and subsets,
and over all sufficiently large cutoffs in each sufficiently large volume. -/
theorem bands_of_no_gap (h : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {ε D : ℝ} (a : 0 < ε) (p : 0 < D) :
    ∀ᶠ n in atTop, ∀ᶠ b in latticeLimit, ∀ S : M.Area b, M.Narrow b n D S →
      M.interiorGain b n S ≤ ε * M.reading b n := by
  obtain ⟨m,c⟩ := M.diffuse_of_no_gap h a
  have f : 0 < ((m:ℝ)+1)^2*D := by positivity
  filter_upwards [c _ f] with n y
  filter_upwards [y,M.enough_period n m D] with b z r
  rintro S ⟨i,e,u,L,k,t,v⟩
  have d := Spatial.band_packing (M.oneStep_coord b e) (r L t) v
  have w : M.Compatible b (Spatial.core S) S := Spatial.core_ratio _ _ S
  apply z _ _ w i e (Spatial.places m L) (m*L) (Spatial.places_card m k).ge _
    (fun _ => Spatial.places_le) d
  rw [Nat.cast_mul,mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2)
    t (sq_nonneg _) (by positivity)

/-- A positive share of the recovered variance must be due to the
interior, after accounting for what is predictable from the boundary. -/
def InteriorTest :=
  ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∃ᶠ n in atTop, ∃ᶠ b in latticeLimit,
    ∃ S : M.Area b, M.Narrow b n D S ∧ ε * M.reading b n < M.interiorGain b n S

theorem gap_of_interior (w : M.InteriorTest) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  by_contra k
  obtain ⟨ε,D,a,p,v⟩ := w
  obtain ⟨n,g,r⟩ := (v.and_eventually (M.bands_of_no_gap k a p)).exists
  obtain ⟨b,⟨S,j,l⟩,q⟩ := (g.and_eventually r).exists
  exact l.not_ge (q S j)

end MatchedModel

theorem matched_of_interior (h : ∀ G, ∃ M : MatchedModel G, M.InteriorTest) : MatchedGap :=
  matched_gap_iff.mpr fun G => by
    obtain ⟨M,w⟩ := h G
    exact ⟨M,M.gap_of_interior w⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Spatial.band_packing
#print axioms WilsonPublicCheck.MatchedModel.bands_of_no_gap
#print axioms WilsonPublicCheck.MatchedModel.gap_of_interior
#print axioms WilsonPublicCheck.matched_of_interior
