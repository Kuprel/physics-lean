import FromAxioms.RadialPotential

/-!
# The global obstruction to a vector potential

Degree-two de Rham classes on an open region are closed forms modulo
differences that are exterior derivatives of smooth one-forms. Values
outside the region do not affect the quotient.
-/
namespace FromAxioms.MaxwellPotential
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set E} {F : Two E}

abbrev Cocycle (U : Set E) := {F : Two E // Closed U F}

def nullField (U : Set E) : Cocycle U :=
  ⟨0,contDiffOn_const,by simp,by simp⟩

def cohomologous (hu : IsOpen U) : Setoid (Cocycle U) where
  r F G := ∃ A, Potential U (F.val - G.val) A
  iseqv := by
    refine ⟨fun F => ⟨0,contDiffOn_const,?_⟩,?_,?_⟩
    · simp [curl]
    · rintro F G ⟨A,hA,h⟩
      refine ⟨-A,hA.neg,fun x hx u v => ?_⟩
      have he := h x hx u v
      simp [curl,fderiv_neg] at he ⊢
      linarith
    · rintro F G H ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
      refine ⟨A+B,hA.add hB,fun x hx u v => ?_⟩
      have he := ha x hx u v
      have hf := hb x hx u v
      have hd := fderiv_add ((hA.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp))
        ((hB.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp))
      simp [curl,hd] at he hf ⊢
      linarith

abbrev H2 (hu : IsOpen U) := Quotient (cohomologous hu)

def deRham (hu : IsOpen U) (hf : Closed U F) : H2 hu := Quotient.mk _ ⟨F,hf⟩

def zeroClass (hu : IsOpen U) : H2 hu := Quotient.mk _ (nullField U)

omit [FiniteDimensional ℝ E] in
theorem global_iff (hu : IsOpen U) (hf : Closed U F) :
    deRham hu hf = zeroClass hu ↔ ∃ A, Potential U F A := by
  rw [deRham,zeroClass,Quotient.eq]
  change (∃ A, Potential U (F-0) A) ↔ _
  rw [show F - 0 = F by ext; simp]

theorem star_trivial (hu : IsOpen U) {a : E} (hs : StarConvex ℝ a U) (hf : Closed U F) :
    deRham hu hf = zeroClass hu := (global_iff hu hf).mpr ⟨_,radial_potential hu hs hf⟩


end
end FromAxioms.MaxwellPotential

/-!
# Stokes for closed parametrized surfaces

The poles may be singular as coordinates. Tangent vectors along a
collapsed edge vanish there, so the pulled-back one-form has matching
values on that pair of edges as well as on the periodic seam.
-/
namespace FromAxioms.MaxwellPotential
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Real
abbrev Plane := ℝ × ℝ
def rectangle := Icc (0:ℝ) π ×ˢ Icc (0:ℝ) (2*π)

theorem matched {a b : ℝ} (hle : a ≤ b) {g h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hd : ∀ z ∈ Icc a b, HasDerivAt g (h z) z)
    (he : g b = g a) : (∫ z in Icc a b, h z) = 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hd z (by rwa [uIcc_of_le hle] at hz))
      (hc.intervalIntegrable_of_Icc hle),he,sub_self]

theorem closed_rectangle {P Q g h : Plane → ℝ}
    (cg : ContinuousOn g rectangle) (ch : ContinuousOn h rectangle)
    (hg : ∀ x y, (x,y) ∈ rectangle → HasDerivAt (fun z => Q (z,y)) (g (x,y)) x)
    (hh : ∀ x y, (x,y) ∈ rectangle → HasDerivAt (fun z => P (x,z)) (h (x,y)) y)
    (hq : ∀ y, Q (π,y) = Q (0,y)) (hp : ∀ x, P (x,2*π) = P (x,0)) :
    (∫ z in rectangle, g z - h z ∂(volume.prod volume)) = 0 := by
  have hk : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  have ig : IntegrableOn g rectangle (volume.prod volume) := cg.integrableOn_compact hk
  have ih : IntegrableOn h rectangle (volume.prod volume) := ch.integrableOn_compact hk
  rw [integral_sub ig ih,rectangle,setIntegral_prod _ ig,setIntegral_prod _ ih]
  have iswap : Integrable (Function.uncurry (fun x y => g (x,y)))
      ((volume.restrict (Icc 0 π)).prod (volume.restrict (Icc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    exact ig
  rw [integral_integral_swap iswap]
  suffices ((∫ y in Icc 0 (2*π), ∫ x in Icc 0 π, g (x,y)) = 0) ∧
      ((∫ x in Icc 0 π, ∫ y in Icc 0 (2*π), h (x,y)) = 0) by rw [this.1,this.2,sub_self]
  constructor
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact matched pi_pos.le (cg.comp (by fun_prop : ContinuousOn (fun x => (x,y)) _)
      (fun _ hx => ⟨hx,hy⟩)) (fun x hx => hg x y ⟨hx,hy⟩) (hq y)
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact matched (by positivity : 0 ≤ 2*π)
      (ch.comp (by fun_prop : ContinuousOn (fun y => (x,y)) _) (fun _ hy => ⟨hx,hy⟩))
      (fun y hy => hh x y ⟨hx,hy⟩) (hp x)


/-- A polar parametrization, with first and mixed partial derivatives. -/
structure Surface (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  pos : Plane → E
  lat : Plane → E
  lon : Plane → E
  mixed : Plane → E
  cp : Continuous pos
  cs : Continuous lat
  ct : Continuous lon
  cm : Continuous mixed
  ds : ∀ x y, HasDerivAt (fun z => pos (z,y)) (lat (x,y)) x
  dt : ∀ x y, HasDerivAt (fun z => pos (x,z)) (lon (x,y)) y
  dst : ∀ x y, HasDerivAt (fun z => lon (z,y)) (mixed (x,y)) x
  dts : ∀ x y, HasDerivAt (fun z => lat (x,z)) (mixed (x,y)) y
  poles : ∀ y, lon (π,y) = 0 ∧ lon (0,y) = 0
  seam : ∀ x, pos (x,2*π) = pos (x,0) ∧ lat (x,2*π) = lat (x,0)

def flux (F : Two E) (S : Surface E) :=
  ∫ p in rectangle, F (S.pos p) (S.lat p) (S.lon p) ∂(volume.prod volume)

variable {U : Set E} {F : Two E} {A : One E}

set_option maxHeartbeats 600000 in
omit [FiniteDimensional ℝ E] in
theorem exact_flux (hu : IsOpen U) (ha : Potential U F A)
    (S : Surface E) (hs : MapsTo S.pos rectangle U) : flux F S = 0 := by
  let P := fun p => A (S.pos p) (S.lat p)
  let Q := fun p => A (S.pos p) (S.lon p)
  let D := fun p => fderiv ℝ A (S.pos p)
  let g := fun p => D p (S.lat p) (S.lon p) + A (S.pos p) (S.mixed p)
  let h := fun p => D p (S.lon p) (S.lat p) + A (S.pos p) (S.mixed p)
  have hc := ha.1.continuousOn.comp S.cp.continuousOn hs
  have hm := hc.clm_apply S.cm.continuousOn
  have hd : ContinuousOn D rectangle := by
    intro p hp
    exact (((ha.1.contDiffAt (hu.mem_nhds (hs hp))).fderiv_right
      (show (0:ℕ∞ω) + 1 ≤ ∞ by simp)).continuousAt.comp S.cp.continuousAt).continuousWithinAt
  have cg : ContinuousOn g rectangle :=
    ((hd.clm_apply S.cs.continuousOn).clm_apply S.ct.continuousOn).add hm
  have ch : ContinuousOn h rectangle :=
    ((hd.clm_apply S.ct.continuousOn).clm_apply S.cs.continuousOn).add hm
  have hA (p) (hp : p ∈ rectangle) : HasFDerivAt A (D p) (S.pos p) :=
    ((ha.1.contDiffAt (hu.mem_nhds (hs hp))).differentiableAt (by simp)).hasFDerivAt
  refine Eq.trans (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    (g := fun p => g p - h p) ?_) (closed_rectangle (P := P) (Q := Q) cg ch ?_ ?_ ?_ ?_)
  · intro p hp
    dsimp only
    rw [← ha.2 _ (hs hp)]
    simp [g,h,D,curl]
  · exact fun x y hp => ((hA (x,y) hp).comp_hasDerivAt (f := fun z => S.pos (z,y)) x (S.ds x y)).clm_apply (S.dst x y)
  · exact fun x y hp => ((hA (x,y) hp).comp_hasDerivAt (f := fun z => S.pos (x,z)) y (S.dt x y)).clm_apply (S.dts x y)
  · intro y
    simp [Q,(S.poles y).1,(S.poles y).2]
  · intro x
    simp [P,(S.seam x).1,(S.seam x).2]

omit [FiniteDimensional ℝ E] in
theorem flux_obstruction (hu : IsOpen U) (hf : Closed U F)
    (S : Surface E) (hs : MapsTo S.pos rectangle U) (hn : flux F S ≠ 0) :
    deRham hu hf ≠ zeroClass hu ∧ ¬ ∃ A, Potential U F A := by
  rw [ne_eq,global_iff]
  suffices ¬ ∃ A, Potential U F A by exact ⟨this,this⟩
  rintro ⟨A,ha⟩
  exact hn (exact_flux hu ha S hs)


end
end FromAxioms.MaxwellPotential
