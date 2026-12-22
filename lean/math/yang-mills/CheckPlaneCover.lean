import CheckFarPrediction
import math.WilsonPlaneFit

/-!
# Covers of the Wilson conditional mean

Regard the two boundary planes as independent arguments of a continuous
kernel. Compactness supplies finite-rank fits to arbitrary accuracy on
each fixed lattice. A quantitative cover estimate is needed to keep
their square budgets small as the lattice grows.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace Mirror
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def readPlane (g : GaugeGroup) (l : ℕ+) : C(Configuration g l,Configuration g l) :=
  ⟨mask (walls l 0),mask_continuous _⟩

theorem readPlane_local (a : C(Configuration g l,ℂ)) : InSlab 0 (a.comp (readPlane g l)) := by
  intro U V e
  apply congrArg a
  funext i
  by_cases h : i ∈ walls l 0
  · simp only [readPlane,ContinuousMap.coe_mk,mask,if_pos h,e (Or.inr h)]
  simp only [readPlane,ContinuousMap.coe_mk,mask,if_neg h]

/-- Place a copy of each input plane at the required end of the slab.
Values of the other links will not affect the conditional mean. -/
def pastePlanes (g : GaugeGroup) (l : ℕ+) (L : ℕ) :
    C(Configuration g l × Configuration g l,Configuration g l) :=
  ⟨fun z e => if height e.1 = 0 then z.1 e else advance g l (2*L) z.2 e, by
    apply continuous_pi
    intro i
    by_cases h : height i.1 = 0
    · simp only [if_pos h]; exact (continuous_apply i).comp continuous_fst
    simp only [if_neg h]
    exact (continuous_apply i).comp ((advance g l (2*L)).continuous.comp continuous_snd)⟩

theorem pastePlanes_eq (h : l.val = 4*L) (U : Configuration g l) :
    EqOn (pastePlanes g l L (readPlane g l U,readPlane g l (advance g l (2*L) U)))
      U (walls l (2*L)) := by
  rintro ⟨x,i⟩ ⟨a,b⟩
  have hp := quarter_pos h
  change height x = 0 ∨ height x = 2*L at b
  rcases b with b|b
  · have v : (x,i) ∈ walls l 0 := ⟨a,Or.inl b⟩
    simp only [pastePlanes,ContinuousMap.coe_mk,b,if_true,readPlane,mask,if_pos v]
  have z : height x ≠ 0 := by omega
  have m : (x + jump l (2*L),i) ∈ walls l 0 := by
    refine ⟨a,Or.inl ?_⟩
    change height (x + opposite l L) = 0
    rw [opposite_height h,b,if_neg (lt_irrefl _),Nat.sub_self]
  simp only [pastePlanes,ContinuousMap.coe_mk,if_neg z]
  change mask (walls l 0) (advance g l (2*L) U) (x+jump l (2*L),i) = _
  rw [mask,if_pos m]
  change advance g l (2*L) (advance g l (2*L) U) (x,i) = _
  rw [advance_add,show 2*L+2*L = 4*L by omega,advance_full h]

def planeKernel (L : ℕ) (f : C(Configuration g l,ℂ)) :
    C(Configuration g l × Configuration g l,ℂ) :=
  (fitted (productLaw l ν) (density_pos (action g l β)) (front l (2*L)) f).comp
    (pastePlanes g l L)

theorem planeKernel_eq (h : l.val = 4*L) {f : C(Configuration g l,ℂ)} (w : InSlab (2*L) f)
    (U : Configuration g l) :
    planeKernel ν β L f (readPlane g l U,readPlane g l (advance g l (2*L) U)) =
      fitted (productLaw l ν) (density_pos (action g l β)) (front l (2*L)) f U := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  exact fitted_walls (productLaw l ν) (density_pos (action g l β))
    (front_local (by omega : l.val = 2*(2*L)) g β) w _ _ (pastePlanes_eq h U)

/-- In each box every positive tolerance is achievable by finitely
many products. This does not bound the rank uniformly in the box. -/
theorem finite_plane_fit (h : l.val = 4*L) {f : C(Configuration g l,ℂ)}
    (w : InSlab (2*L) f) {r : ℝ} (p : 0 < r) :
    ∃ (m : ℕ) (a b : Fin m → C(Configuration g l,ℂ)),
      (∀ i, InSlab 0 (a i)) ∧ (∀ i, InSlab 0 (b i)) ∧
      (∀ U, ∑ i, ‖a i U‖^2 ≤ 1) ∧
      (∀ U, ∑ i, ‖b i U‖^2 ≤ m * ‖planeKernel ν β L f‖^2) ∧
      fitError (productLaw l ν) (density_pos (action g l β)) (front l (2*L)) f
        (twoPlanes (2*L) a b) ≤ r^2 := by
  obtain ⟨m,a,b,u,v,e⟩ := finite_fit (productLaw l ν) (density_pos (action g l β))
    (readPlane g l) (advance g l (2*L)) _ (planeKernel_eq ν β h w) p
  exact ⟨m,fun i => (a i).comp (readPlane g l),fun i => (b i).comp (readPlane g l),
    fun i => readPlane_local _,fun i => readPlane_local _,
    fun U => u (readPlane g l U),fun U => v (readPlane g l U),e⟩

theorem plane_score_error (h : l.val = 4*L) {f : C(Configuration g l,ℂ)}
    (w : InSlab (2*L) f) {m : ℕ} {a b : Fin m → C(Configuration g l,ℂ)}
    (u : ∀ i, InSlab 0 (a i)) (v : ∀ i, InSlab 0 (b i)) :
    fitError (productLaw l ν) (density_pos (action g l β)) (front l (2*L)) f
      (twoPlanes (2*L) a b) =
      rp ν β f f - score (wilsonLaw g l β ν) f (twoPlanes (2*L) a b) := by
  have pos := quarter_pos h
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  rw [rp,mirror_variance ν β (show l.val = 2*(2*L) by omega) f w,law_eq]
  exact fitError_eq _ _ f (twoPlanes_outside (by omega) u v)

def planeScores (L : ℕ) (f : C(Configuration g l,ℂ)) : Set ℝ :=
  {z | ∃ (m : ℕ) (a b : Fin m → C(Configuration g l,ℂ)), (∀ i, InSlab 0 (a i)) ∧
    (∀ i, InSlab 0 (b i)) ∧ score (wilsonLaw g l β ν) f (twoPlanes (2*L) a b) = z}

/-- The exact reflected square is the supremum of scores of finite
products, even for an uncentred complex insertion in the full half. -/
theorem plane_scores_lub (h : l.val = 4*L) {f : C(Configuration g l,ℂ)}
    (w : InSlab (2*L) f) : IsLUB (planeScores ν β L f) (rp ν β f f) := by
  constructor
  · rintro _ ⟨m,a,b,u,v,rfl⟩
    apply sub_nonneg.mp
    rw [← plane_score_error ν β h w u v]
    exact fitError_nonneg _ _ _ _ _
  intro x hx
  by_contra! e
  let r := Real.sqrt ((rp ν β f f - x)/2)
  have p : 0 < (rp ν β f f - x)/2 := half_pos (sub_pos.mpr e)
  have k : r^2 = (rp ν β f f - x)/2 := Real.sq_sqrt p.le
  obtain ⟨m,a,b,u,v,_,_,t⟩ := finite_plane_fit ν β h w (Real.sqrt_pos.2 p)
  have j := hx (show score (wilsonLaw g l β ν) f (twoPlanes (2*L) a b) ∈ planeScores ν β L f
    from ⟨m,a,b,u,v,rfl⟩)
  rw [plane_score_error ν β h w u v] at t
  linarith only [k,t,j,e]

/-- A quantitative section cover needs only the pointwise square sum
of the centres. No cardinality factor is charged separately. -/
def SectionCover {X : Type} [TopologicalSpace X] [CompactSpace X]
    (F : C(X × X,ℂ)) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (m : ℕ) (b : Fin m → C(X,ℂ)) (B : ℝ),
    (∀ x, ∃ i, dist (F.curry x) (b i) < Real.sqrt ε) ∧
    (∀ y, ∑ i, ‖b i y‖^2 ≤ B) ∧ B/(n+1:ℝ)^2 ≤ ε

theorem fit_of_cover (h : l.val = 4*L) {f : C(Configuration g l,ℂ)}
    (w : InSlab (2*L) f) {n : ℕ} {ε : ℝ} (p : 0 < ε)
    (c : SectionCover (planeKernel ν β L f) n ε) : PlaneFit ν β L n f ε := by
  obtain ⟨m,b,B,c,t,e⟩ := c
  obtain ⟨a,u,v⟩ := fit_from_sections (productLaw l ν) (density_pos (action g l β))
    (readPlane g l) (advance g l (2*L)) _ (planeKernel_eq ν β h w) b c
  rw [Real.sq_sqrt p.le] at v
  exact ⟨m,fun i => (a i).comp (readPlane g l),fun i => (b i).comp (readPlane g l),
    1,B,fun i => readPlane_local _,fun i => readPlane_local _,
    fun U => u (readPlane g l U),fun U => t (readPlane g l U),by rwa [one_mul],v⟩

/-- If the cover condition fails, every net made of actual sections must
pay for either a large number of sections or a large kernel. -/
theorem cover_lower_bound {X : Type} [TopologicalSpace X] [CompactSpace X]
    {F : C(X × X,ℂ)} {n : ℕ} {ε : ℝ} (h : ¬SectionCover F n ε)
    {m : ℕ} {b : Fin m → C(X,ℂ)} (u : ∀ i, b i ∈ range F.curry)
    (c : ∀ x, ∃ i, dist (F.curry x) (b i) < Real.sqrt ε) :
    ε * (n+1:ℝ)^2 < m * ‖F‖^2 := by
  by_contra! t
  exact h ⟨m,b,_,c,fun y => by simpa using SectionApproximation.section_budget F u y,
    (div_le_iff₀ (by positivity)).mpr t⟩

end Mirror

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def farKernel (b : ℕ × ℕ) (i : ℕ) :=
  let C := M.run.family
  let N := b.2
  let m := M.data.periods b.1
  have := C.probability
  planeKernel C.haar (C.beta N m) (extent C N m)
    (increment M.data.lattice N m 1 (orbit M.probe 1 (i+1)))

def availableSteps (b : ℕ × ℕ) := quarter M.run.family (M.data.periods b.1) - 2

theorem cover_implies_fit (i : ℕ) :
    ∀ᶠ b in latticeLimit, ∀ ε : ℝ, 0 < ε →
      SectionCover (M.farKernel b i) (M.availableSteps b) ε → M.FitsFar b i ε := by
  obtain ⟨K,_,s⟩ := inc_bounded M.data.lattice M.data.trajectory M.data.increasing
    M.data.readings 1 (orbit_good M.probe_future 1 (i+1))
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  filter_upwards [s] with b w ε p a
  exact fit_of_cover M.run.family.haar _ (extent_eq M.data.trajectory _ _)
    (w.1.mono (by omega)) p a

def SubquadraticCovers : Prop :=
  ∀ᶠ i : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ b in latticeLimit,
    SectionCover (M.farKernel b i) (M.availableSteps b) ε

theorem fits_of_covers (c : M.SubquadraticCovers) : M.SubquadraticFits := by
  filter_upwards [c] with i u ε p
  filter_upwards [M.cover_implies_fit i,u ε p] with b h a
  exact h ε p a

theorem cover_obstruction (g : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {δ : ℝ} (p : 0 < δ) (h : ∃ᶠ x in lateBoxes, δ ≤ M.nearPart x) :
    ∃ᶠ i in atTop, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ b in latticeLimit,
      ¬SectionCover (M.farKernel b i) (M.availableSteps b) ε := by
  apply (M.fit_obstruction g p h).mono
  rintro i ⟨ε,u,v⟩
  exact ⟨ε,u,(v.and_eventually (M.cover_implies_fit i)).mono fun _ a c => a.1 (a.2 ε u c)⟩

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.finite_plane_fit
#print axioms WilsonPublicCheck.Mirror.plane_scores_lub
#print axioms WilsonPublicCheck.Mirror.fit_of_cover
#print axioms WilsonPublicCheck.Mirror.cover_lower_bound
#print axioms WilsonPublicCheck.MatchedModel.fits_of_covers
#print axioms WilsonPublicCheck.MatchedModel.cover_obstruction
