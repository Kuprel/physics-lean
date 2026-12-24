import math.OpticalBundle
import math.CurvedSpacetimeMaxwell

/-!
# Maxwell geometric optics for a smooth phase
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

namespace Chart
open GeodesicVariation RayScreens LightSheets

variable (C : Chart) {S : Fn} {A : ℕ → Two} {N : ℕ} {D : Set Retarded.Event}

/-- A normal family and a calibrated parallel screen. The transverse
Jacobi equation is a conclusion, not part of the screen data. -/
structure ScreenData (S : Fn) (Y : Vec 4) (P E : RayScreens.Frame) (L : ℝ) : Prop where
  follows : OpticalScreen.Follows Y C.g (grad (smoothD 4) S)
  cut : ∀ j, atParam (RayScreens.axis 0)
    (NullScreens.pair Y (-C.g) (separation Y j) (GeodesicVariation.diff 0 Y)) = 0
  dual : ∀ i, P i = E i ᵥ* (-C.g).map (pull Y)
  calibrated : ∀ t ∈ Icc 0 L, NullScreens.calibrated Y (-C.g) P E t
  transport : ∀ t ∈ Icc 0 L, Transport Y C.conn P t
  initial : 0 < (J Y P 0).det

variable {Y : Vec 4} {P E : RayScreens.Frame} {L : ℝ}

theorem area_continuous (Y : Vec 4) (P : RayScreens.Frame) :
    Continuous (fun t => (J Y P t).det) :=
  Continuous.matrix_det (continuous_matrix fun i j => continuous_iff_continuousAt.mpr
    fun t => (RayScreens.derivative (P i ⬝ᵥ separation Y j) t).continuousAt)

theorem first_cut (hL : 0 < L) (h : C.ScreenData S Y P E L) :
    ∃ c, 0 < c ∧ FirstCut (fun t => (J Y P t).det) L c := by
  obtain ⟨c,hc⟩ := exists_firstCut hL.le h.initial (area_continuous Y P).continuousOn
  exact ⟨c,hc.pos hL h.initial,hc⟩

/-- Uniform error on a compact part of the regular ray. -/
def SegmentBound (D : Set Retarded.Event) (a : ℝ) (S : Fn) (A : ℕ → Two) (N : ℕ)
    (Y : Vec 4) (P : RayScreens.Frame) (s t : ℝ) :=
  ∃ d M : ℝ, 0 < d ∧ 0 ≤ M ∧ (∀ r ∈ Icc s t, d ≤ (J Y P r).det) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ V, C.VacuumOn D V →
      Trace D a (tensor (packet S A (N+4) ε θ)) V →
      ∀ r ∈ Icc s t, ∀ i j,
        |tensor (packet S A N ε θ) (ray Y r) i j - V (ray Y r) i j| ≤ M*ε^(N+1)

theorem before_caustic {a s t c : ℝ} (h : C.Remainder D a S A N)
    (hc : FirstCut (fun r => (J Y P r).det) L c)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < c)
    (inside : ∀ r ∈ Icc s t, C.Reached D a (ray Y r)) :
    C.SegmentBound D a S A N Y P s t := by
  obtain ⟨u,hu,min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst)
    (area_continuous Y P).continuousOn
  obtain ⟨M,hM,err⟩ := h
  exact ⟨_,M,hc.regular u ⟨hs.trans hu.1,hu.2.trans_lt ht⟩,hM,fun _ hr => min hr,
    fun ε he hu θ V hv h0 r hr => err ε he hu θ V hv h0 _ (inside r hr)⟩

/-- The same real Maxwell expansion gives the optical laws, a geodesic-deviation screen, and the first-omitted-order
error against vacuum fields that start from the longer packet. Its last coefficient must obey the slice constraints. -/
theorem maxwell_geometric_optics (hk : IsCompact D) (a : ℝ) (h : C.Matching S A (N+4))
    (h0 : RegularLeading S (A 0)) :
    C.OpticalLaws S (A 0) ∧ C.Remainder D a S A N ∧
    ∀ Y P E L, 0 < L → C.ScreenData S Y P E L →
      (∀ t ∈ Icc 0 L, Raychaudhuri.Deviation (J Y P) (V Y C.conn P) (K Y C.conn E (-C.g)) t) ∧
      ∃ c, 0 < c ∧ FirstCut (fun t => (J Y P t).det) L c ∧
        ∀ s t, 0 ≤ s → s ≤ t → t < c → (∀ r ∈ Icc s t, C.Reached D a (ray Y r)) →
          C.SegmentBound D a S A N Y P s t := by
  have l := C.leading (N:=N+3) h h0
  have e := C.first_omitted hk a (C.restrict h)
  refine ⟨l,e,fun Y P E L hL w => ?_⟩
  obtain ⟨c,hc,cut⟩ := C.first_cut hL w
  exact ⟨fun t ht => C.deviation Y P E l w.follows w.cut t (w.calibrated t ht)
    w.dual (w.transport t ht),c,hc,cut,fun _ _ => C.before_caustic e cut⟩

/-- A Cauchy version for admissible data that equal the longer packet on the slice, so its last coefficient obeys the
slice constraints. Only these data and the local expression of the geometry and current enter the hypotheses. -/
theorem cauchy_approximation {X : Type} [MetricSpace X] (G : Geometry X) (H : G.Cauchy)
    (i : X) (hf : (G.patch i).F = C.frame) (hl : (G.patch i).l = C.l)
    {s : G.Current} (hj : s.j i = 0) (hρ : s.ρ i = 0)
    (hk : IsCompact D) (a : ℝ) (h : C.Hierarchy D S A (N+4)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ d, G.Admissible s a d →
      Trace D a (tensor (packet S A (N+4) ε θ)) (G.tensor i (Geometry.extendData d)) →
      ∃ U, G.FieldStrength s a d U ∧ (∀ V, G.FieldStrength s a d V → V = U) ∧
        ∀ b, C.Reached D a b → ∀ j k,
          |tensor (packet S A N ε θ) b j k - U i b j k| ≤ M*ε^(N+1) := by
  obtain ⟨M,hm,err⟩ := C.first_omitted hk a h
  refine ⟨M,hm,fun ε he hu θ d hd h0 => ?_⟩
  obtain ⟨U,hU,uniq,_⟩ := G.curved_spacetime_maxwell H hd
  have source := hU.maxwell i
  rw [hf,hl,hj,hρ] at source
  refine ⟨U,hU,uniq,err ε he hu θ _ (C.vacuum_on source) ?_⟩
  rintro ⟨t,x⟩ hp ht
  change t = a at ht
  subst t
  exact (h0 _ hp rfl).trans (hU.initial i x).symm



end Chart

end
end Theory.WKB
