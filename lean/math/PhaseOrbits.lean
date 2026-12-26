/-
Adapted from The Omega Institute's trureturing project (Apache-2.0).
Modified by extracting the relevant lemmas, changing imports and
namespaces, and porting to Lean 4.38. See ../licenses/NOTICE and ../licenses/Apache-2.0.txt.
Sources: TorusOrbitClosure, WeightedPhaseRelationLattice, PositiveTimeConvexity, PositiveOrbitTransfer.
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UrysohnsLemma

namespace Theory.PhaseOrbits.TorusOrbitClosure

open Set MeasureTheory UnitAddTorus
open scoped BigOperators
noncomputable section

/-- Every finite torus power orbit has exactly the points satisfying its integer character
relations. Haar averaging on the actual compact orbit closure and density of trigonometric
polynomials give the reverse inclusion, including torsion and empty products. -/
theorem result {I : Type*} [Fintype I] (g z : I → Circle) :
    z ∈ closure (range (fun n : ℕ => g ^ n)) ↔
      ∀ k : I → ℤ, (∏ i, (g i) ^ (k i)) = 1 → (∏ i, (z i) ^ (k i)) = 1 := by
  classical
  have hAdd (g z : UnitAddTorus I) :
      z ∈ closure (range (fun n : ℕ => n • g)) ↔
        ∀ k : I → ℤ, mFourier k g = 1 → mFourier k z = 1 := by
    classical
    let χ (k : I → ℤ) : AddChar (UnitAddTorus I) ℂ := {
      toFun := mFourier k
      map_zero_eq_one' := by simp [mFourier]
      map_add_eq_mul' := by
        intro x y
        simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply,
          zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib] }
    have hc (k : I → ℤ) : Continuous (χ k) := (mFourier k).continuous
    constructor
    · intro hz k hk
      apply closure_minimal (s := range (fun n : ℕ => n • g))
        (t := {w | mFourier k w = 1}) ?_ (isClosed_eq (hc k) continuous_const) hz
      rintro _ ⟨n, rfl⟩
      change χ k (n • g) = 1
      rw [AddChar.map_nsmul_eq_pow, show χ k g = 1 from hk, one_pow]
    · intro hz
      let G := (AddSubgroup.zmultiples g).topologicalClosure
      have hG : (G : Set (UnitAddTorus I)) = closure (range (fun n : ℕ => n • g)) := by
        rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples,
          closure_range_zsmul_eq_nsmul]
      have hGc : IsClosed (G : Set (UnitAddTorus I)) :=
        (AddSubgroup.zmultiples g).isClosed_topologicalClosure
      have hg : g ∈ G := subset_closure (AddSubgroup.mem_zmultiples g)
      let : CompactSpace G := isCompact_iff_compactSpace.mp hGc.isCompact
      let μ : Measure G := Measure.addHaarMeasure ⊤
      let : IsProbabilityMeasure μ := ⟨by
        exact Measure.addHaarMeasure_self⟩
      let av : C(G, ℂ) →L[ℂ] ℂ :=
        (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)
      have hav (f : C(G, ℂ)) : av f = ∫ x : G, f x ∂μ := by
        change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
        rw [← L1.integral_eq', L1.integral_eq_integral]
        exact integral_congr_ae (ContinuousMap.coeFn_toLp μ f)
      let incl : C(G, UnitAddTorus I) := ⟨Subtype.val, continuous_subtypeVal⟩
      let shift : C(G, UnitAddTorus I) :=
        ⟨fun x => z + (x : UnitAddTorus I), continuous_const.add continuous_subtypeVal⟩
      let A : C(UnitAddTorus I, ℂ) →L[ℂ] ℂ := av.comp (ContinuousMap.compCLM ℂ ℂ incl)
      let B : C(UnitAddTorus I, ℂ) →L[ℂ] ℂ := av.comp (ContinuousMap.compCLM ℂ ℂ shift)
      have hAB : A = B := by
        apply ContinuousLinearMap.ext_on (s := range (mFourier (d := I)))
        · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
            span_mFourier_closure_eq_top]
          rfl
        · rintro _ ⟨k, rfl⟩
          change av ((mFourier k).comp incl) = av ((mFourier k).comp shift)
          rw [hav, hav]
          change (∫ x : G, χ k x ∂μ) = ∫ x : G, χ k (z + x) ∂μ
          simp_rw [AddChar.map_add_eq_mul]
          rw [integral_const_mul]
          by_cases hk : χ k g = 1
          · rw [show χ k z = 1 from hz k hk, one_mul]
          · have hi := integral_add_left_eq_self (μ := μ)
              (fun x : G => χ k (x : UnitAddTorus I)) (⟨g, hg⟩ : G)
            change (∫ x : G, χ k (g + (x : UnitAddTorus I)) ∂μ) = _ at hi
            simp_rw [AddChar.map_add_eq_mul] at hi
            rw [integral_const_mul] at hi
            have hzero : (∫ x : G, χ k (x : UnitAddTorus I) ∂μ) = 0 := by
              by_contra hne
              exact hk ((mul_eq_right₀ hne).mp hi)
            rw [hzero, mul_zero]
      rw [← hG]
      by_contra hzG
      have hcoset : IsClosed (range shift) := isCompact_range shift.continuous |>.isClosed
      have hdis : Disjoint (G : Set (UnitAddTorus I)) (range shift) := by
        apply disjoint_left.mpr
        rintro w hw ⟨x, rfl⟩
        apply hzG
        have hsub := G.sub_mem hw x.property
        simpa [shift] using hsub
      obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed hGc hcoset hdis
      let F : C(UnitAddTorus I, ℂ) :=
        ⟨fun w => (f w : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
      have heq := congrArg (fun L : C(UnitAddTorus I, ℂ) →L[ℂ] ℂ => L F) hAB
      change av (F.comp incl) = av (F.comp shift) at heq
      rw [hav, hav] at heq
      have h0 : (fun x : G => F (incl x)) = fun _ => (0 : ℂ) := by
        funext x
        change (f x : ℂ) = 0
        rw [hf0 x.property]
        rfl
      have h1 : (fun x : G => F (shift x)) = fun _ => (1 : ℂ) := by
        funext x
        change (f (shift x) : ℂ) = 1
        rw [hf1 (mem_range_self x)]
        rfl
      change (∫ x : G, F (incl x) ∂μ) = ∫ x : G, F (shift x) ∂μ at heq
      rw [h0, h1] at heq
      exact zero_ne_one (by
        simpa only [integral_zero, integral_const, probReal_univ, one_smul] using heq)
  -- Coordinatewise circle homeomorphisms preserve powers, characters, and closures.
  let e : UnitAddTorus I ≃ₜ (I → Circle) :=
    Homeomorph.piCongrRight (fun _ => AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  have epow (a : UnitAddTorus I) (n : ℕ) : e (n • a) = e a ^ n := by
    ext i
    simp [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_nsmul]
  have echar (k : I → ℤ) (a : UnitAddTorus I) :
      mFourier k a = ((∏ i, (e a i) ^ (k i) : Circle) : ℂ) := by
    simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply,
      AddCircle.toCircle_zsmul]
    change (∏ i, Circle.coeHom ((AddCircle.toCircle (a i)) ^ k i)) =
      Circle.coeHom (∏ i, (e a i) ^ k i)
    rw [map_prod]
    congr 1
    ext i
    rw [show e a i = AddCircle.toCircle (a i) by
      simp [e, AddCircle.homeomorphCircle_apply]]
  have eclosure (a : UnitAddTorus I) :
      e '' closure (range (fun n : ℕ => n • a)) =
        closure (range (fun n : ℕ => (e a) ^ n)) := by
    rw [e.image_closure, ← range_comp]
    simp only [Function.comp_def, epow]
  have hmem : z ∈ closure (range (fun n : ℕ => g ^ n)) ↔
      e.symm z ∈ closure (range (fun n : ℕ => n • e.symm g)) := by
    rw [← e.apply_symm_apply g, ← eclosure, e.symm_apply_apply]
    constructor
    · rintro ⟨a, ha, haz⟩
      have hza : e.symm z = a := by rw [← haz, e.symm_apply_apply]
      rwa [hza]
    · intro h
      exact ⟨e.symm z, h, e.apply_symm_apply z⟩
  rw [hmem, hAdd]
  have hchar (k : I → ℤ) (w : I → Circle) :
      mFourier k (e.symm w) = 1 ↔ (∏ i, (w i) ^ (k i)) = 1 := by
    rw [echar, e.apply_symm_apply]
    exact Circle.coe_eq_one
  simp only [hchar]


end

end Theory.PhaseOrbits.TorusOrbitClosure
/-! The all-real phase orbit and every open or closed upper time tail have the same
closure, the annihilator of the integer relations. -/

set_option autoImplicit false

open Set
open Matrix
open scoped BigOperators Matrix

namespace Theory.PhaseOrbits.WeightedPhaseRelationLattice

private theorem exists_nonresonant_step {J : Type*} [Fintype J] (γ : J → ℝ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ (k : J → ℤ) (m : ℤ),
      (∑ j, (k j : ℝ) * γ j) * s = (m : ℝ) * (2 * Real.pi) →
        (∑ j, (k j : ℝ) * γ j) = 0 := by
  let dot (k : J → ℤ) : ℝ := ∑ j, (k j : ℝ) * γ j
  let bad : (J → ℤ) × ℤ → ℝ := fun p => (p.2 : ℝ) * (2 * Real.pi) / dot p.1
  have hcount : (range bad).Countable := countable_range bad
  have hnot : ¬ Ioo (0 : ℝ) 1 ⊆ range bad := by
    intro hsub
    exact (not_le_of_gt zero_lt_one) (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono hsub))
  obtain ⟨s, hs, hgood⟩ := not_subset.mp hnot
  refine ⟨s, hs, fun k m h => ?_⟩
  by_contra hne
  apply hgood
  refine ⟨(k, m), ?_⟩
  change (m : ℝ) * (2 * Real.pi) / dot k = s
  exact (div_eq_iff hne).2 (by simpa [dot, mul_comm s] using h.symm)

private theorem circle_character_exp {J : Type*} [Fintype J] (k : J → ℤ) (θ : J → ℝ) :
    (∏ j, Circle.exp (θ j) ^ k j) = Circle.exp (∑ j, (k j : ℝ) * θ j) := by
  simp_rw [← Circle.exp_intCast_mul]
  exact (map_sum Circle.expHom _ _).symm

/-- The all-real orbit closure is the common kernel of the zero-dot-product integer
characters. Both upper time tails at any real threshold have the same closure. -/
theorem closure_real_phase_orbit {J : Type*} [Fintype J] (γ : J → ℝ) :
    let T := closure (range (fun (t : ℝ) (j : J) => Circle.exp (γ j * t)))
    T = {p | ∀ k : J → ℤ, (∑ j, (k j : ℝ) * γ j) = 0 → (∏ j, p j ^ k j) = 1} ∧
      ∀ a : ℝ, closure ((fun (t : ℝ) (j : J) => Circle.exp (γ j * t)) '' Ici a) = T ∧
        closure ((fun (t : ℝ) (j : J) => Circle.exp (γ j * t)) '' Ioi a) = T := by
  intro T
  let orbit (t : ℝ) (j : J) := Circle.exp (γ j * t)
  let kernel : Set (J → Circle) :=
    {p | ∀ k : J → ℤ, (∑ j, (k j : ℝ) * γ j) = 0 → (∏ j, p j ^ k j) = 1}
  change T = kernel ∧ ∀ a : ℝ, closure (orbit '' Ici a) = T ∧ closure (orbit '' Ioi a) = T
  have hchar (k : J → ℤ) (t : ℝ) :
      (∏ j, orbit t j ^ k j) = Circle.exp ((∑ j, (k j : ℝ) * γ j) * t) := by
    simp only [orbit, circle_character_exp, ← mul_assoc, ← Finset.sum_mul]
  have hreal : T ⊆ kernel := by
    intro z hz k hk
    have hc : Continuous (fun w : J → Circle => ∏ j, w j ^ k j) := by
      exact continuous_finsetProd _ fun j _ => (continuous_apply j).zpow (k j)
    apply closure_minimal (t := {w | (∏ j, w j ^ k j) = 1}) ?_
      (isClosed_eq hc continuous_const) hz
    rintro _ ⟨t, rfl⟩
    change (∏ j, orbit t j ^ k j) = 1
    rw [hchar, hk, zero_mul, Circle.exp_zero]
  obtain ⟨s, hs01, hs⟩ := exists_nonresonant_step γ
  have hkernel (a : ℝ) : kernel ⊆ closure (orbit '' Ioi a) := by
    intro z hz
    let b := a + 1
    have hd : z / orbit b ∈ closure (range (fun n : ℕ => orbit s ^ n)) := by
      apply (Theory.PhaseOrbits.TorusOrbitClosure.result (orbit s) (z / orbit b)).2
      intro k hk
      rw [hchar] at hk
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hk
      have hk₀ := hs k m hm
      simp only [Pi.div_apply, div_zpow, Finset.prod_div_distrib, hz k hk₀, hchar, hk₀,
        zero_mul, Circle.exp_zero, div_one]
    let shift (p : J → Circle) := p * orbit b
    have hshift : Continuous shift := continuous_id.mul continuous_const
    have hmem : z ∈ closure (shift '' range (fun n : ℕ => orbit s ^ n)) := by
      have h := mem_closure_image hshift.continuousAt hd
      simpa only [shift, div_mul_cancel] using h
    refine closure_mono ?_ hmem
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hn : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs01.1.le
    refine ⟨(n : ℝ) * s + b, mem_Ioi.mpr ?_, ?_⟩
    · dsimp [b]
      linarith
    · funext j
      change Circle.exp (γ j * ((n : ℝ) * s + b)) =
        Circle.exp (γ j * s) ^ n * Circle.exp (γ j * b)
      rw [mul_add, Circle.exp_add, mul_left_comm (γ j) (n : ℝ), Circle.exp_natCast_mul]
  have hclosed (a : ℝ) : closure (orbit '' Ici a) ⊆ T :=
    closure_mono (image_subset_range _ _)
  have htail (a : ℝ) : closure (orbit '' Ioi a) ⊆ closure (orbit '' Ici a) :=
    closure_mono (image_mono Ioi_subset_Ici_self)
  refine ⟨hreal.antisymm ((hkernel 0).trans ((htail 0).trans (hclosed 0))), fun a => ?_⟩
  have ha := hreal.trans (hkernel a)
  exact ⟨(hclosed a).antisymm (ha.trans (htail a)),
    ((htail a).trans (hclosed a)).antisymm ha⟩

end Theory.PhaseOrbits.WeightedPhaseRelationLattice

/-! Exact finite laws from an intrinsic-interior point and a stretched moment vector. -/

open Set
open scoped BigOperators

namespace Theory.PhaseOrbits.PositiveTimeConvexity

theorem intrinsicInterior_closure_convex_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) :
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C := by
  have hA : affineSpan ℝ (closure C) = affineSpan ℝ C :=
    le_antisymm
      (affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ C)
        (affineSpan ℝ C).isClosed_of_finiteDimensional))
      (affineSpan_mono ℝ subset_closure)
  have hcl : ((↑) : affineSpan ℝ C → E) ⁻¹' closure C =
      closure (((↑) : affineSpan ℝ C → E) ⁻¹' C) := by
    have hc : intrinsicClosure ℝ C = closure C := intrinsicClosure_eq_closure ℝ C
    rw [← hc, intrinsicClosure, preimage_image_eq _ Subtype.val_injective]
  by_cases hn : C.Nonempty
  · have hi : (interior (((↑) : affineSpan ℝ C → E) ⁻¹' C)).Nonempty :=
      image_nonempty.mp (hn.intrinsicInterior hC)
    rw [intrinsicInterior, intrinsicInterior, hA, hcl]
    obtain ⟨x, hx⟩ := hi
    let : Nonempty (affineSpan ℝ C) := ⟨x⟩
    let e := (AffineIsometryEquiv.constVSub ℝ x).symm
    let he := e.toHomeomorph
    let f := (affineSpan ℝ C).subtype.comp e.toAffineEquiv.toAffineMap
    have hf : ⇑f = Subtype.val ∘ he := rfl
    have hfconv := hC.affine_preimage f
    rw [hf, preimage_comp] at hfconv
    have hnon : (interior (he ⁻¹' (((↑) : affineSpan ℝ C → E) ⁻¹' C))).Nonempty :=
      ⟨he.symm x, by rw [← he.preimage_interior]; simpa using hx⟩
    have heq := hfconv.interior_closure_eq_interior_of_nonempty_interior hnon
    rw [← he.preimage_closure, ← he.preimage_interior, ← he.preimage_interior] at heq
    rw [he.surjective.preimage_injective heq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, closure_empty]

theorem mem_convex_of_stretch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) {u : E} {l : ℝ} (hl : 1 < l)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (closure C)) (hu : l • u ∈ closure C) : u ∈ C := by
  rw [intrinsicInterior_closure_convex_eq hC] at h0
  have hz : (0 : E) ∈ C := intrinsicInterior_subset h0
  let A := (affineSpan ℝ C).direction
  have hA : A.toAffineSubspace = affineSpan ℝ C :=
    AffineSubspace.direction_eq_self_iff_zero_mem.mpr (subset_affineSpan ℝ C hz)
  let D := A.subtype ⁻¹' C
  have hD : Convex ℝ D := hC.linear_preimage A.subtype
  have h0' : (0 : A) ∈ interior D := by
    rw [intrinsicInterior, ← hA] at h0
    obtain ⟨x, hx, hxe⟩ := h0
    have he : (⟨x.val, x.property⟩ : A) = 0 := Subtype.ext hxe
    rwa [← he]
  rw [← intrinsicClosure_eq_closure ℝ C, intrinsicClosure, ← hA] at hu
  obtain ⟨y, hy, hye⟩ := hu
  let y' : A := ⟨y.val, y.property⟩
  have hlpos : 0 < l := by linarith
  have hv : l⁻¹ • y' ∈ D :=
    interior_subset (hD.openSegment_interior_closure_subset_interior h0' (show y' ∈ closure D from hy)
      ⟨1-l⁻¹, l⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hl), inv_pos.mpr hlpos,
        sub_add_cancel _ _, by simp⟩)
  change l⁻¹ • (y.val : E) ∈ C at hv
  change y.val = l • u at hye
  rwa [hye, inv_smul_smul₀ hlpos.ne'] at hv

/-- A point in the convex hull of positive-time readouts has an exact law on
distinct positive times, with support bounded by the number of coordinates plus one. -/
theorem exists_positive_time_law_of_mem_convexHull {J : Type*} [Fintype J]
    {timeMoments : ℝ → J → ℝ} {u : J → ℝ}
    (hu : u ∈ convexHull ℝ (timeMoments '' Ioi 0)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card J + 1 ∧
      ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
        (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ (∑ j, v j • timeMoments (t j)) = u := by
  classical
  obtain ⟨I, hI, y, v, hy, hyind, hv, hvs, hvy⟩ := eq_pos_convex_span_of_mem_convexHull hu
  let : Fintype I := hI
  have hcard : 1 ≤ Fintype.card I := by
    by_contra! h
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hvs
  have hbound : Fintype.card I ≤ Fintype.card J + 1 := by
    have hdim := hyind.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_le (vectorSpan ℝ (range y))) 1)
    simpa [Module.finrank_pi] using hdim
  have hypos (i : I) : ∃ t : ℝ, 0 < t ∧ timeMoments t = y i :=
    hy (mem_range_self i)
  choose t ht hty using hypos
  have htinj : Function.Injective t := fun i j hij =>
    hyind.injective ((hty i).symm.trans ((congrArg (timeMoments) hij).trans (hty j)))
  let eI := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, hcard, hbound, t ∘ eI, v ∘ eI, htinj.comp eI.injective,
    fun i => ht (eI i), fun i => hv (eI i), ?_, ?_⟩
  · exact (eI.sum_comp v).trans hvs
  · change (∑ i, v (eI i) • timeMoments (t (eI i))) = u
    simp_rw [hty]
    exact (eI.sum_comp (fun i => v i • y i)).trans hvy

/-- A convex combination in the closure at a point stretched from zero determines
an exact finite law, provided zero is in the intrinsic interior. -/
theorem exists_positive_time_law_of_stretch {A J : Type*} [Fintype A] [Fintype J]
    {X : Type*} [TopologicalSpace X] {orbit : ℝ → X} {moment : X → J → ℝ}
    (hcontinuous : Continuous moment)
    (hzero : (0 : J → ℝ) ∈ intrinsicInterior ℝ (closure (convexHull ℝ ((moment ∘ orbit) '' Ioi 0))))
    (z : A → X) (w : A → ℝ) (u : J → ℝ) (l : ℝ)
    (hz : ∀ a, z a ∈ closure (orbit '' Ioi 0))
    (hw : ∀ a, 0 ≤ w a) (hws : (∑ a, w a) = 1)
    (hl : 1 < l) (hmean : (∑ a, w a • moment (z a)) = l • u) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card J + 1 ∧
      ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
        (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ (∑ j, v j • (moment ∘ orbit) (t j)) = u := by
  classical
  let timeMoments := moment ∘ orbit
  let S := timeMoments '' Ioi 0
  let C := convexHull ℝ S
  have hC : Convex ℝ C := convex_convexHull ℝ S
  have hzC (a : A) : moment (z a) ∈ closure C := by
    have himg := mem_closure_image hcontinuous.continuousAt (hz a)
    rw [image_image] at himg
    exact closure_mono (subset_convexHull ℝ S) himg
  have hstretch : l • u ∈ closure C := by
    rw [← hmean]
    exact hC.closure.sum_mem (fun a _ => hw a) hws (fun a _ => hzC a)
  have hu : u ∈ C := mem_convex_of_stretch hC hl hzero hstretch
  exact exists_positive_time_law_of_mem_convexHull hu

end Theory.PhaseOrbits.PositiveTimeConvexity

open Set MeasureTheory
namespace Theory.PhaseOrbits
theorem zero_mem_intrinsicInterior_of_integral_eq_zero
    {G E : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {f : G → E} (hf : Continuous f) (hfi : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0) :
    (0 : E) ∈ intrinsicInterior ℝ (closedConvexHull ℝ (range f)) := by
  let C := closedConvexHull ℝ (range f)
  have hC : Convex ℝ C := convex_closedConvexHull
  have hclosed : IsClosed C := isClosed_closedConvexHull
  have hfC (x : G) : f x ∈ C := subset_closedConvexHull (mem_range_self x)
  have h0 : 0 ∈ C := hzero ▸ hC.integral_mem hclosed (Filter.Eventually.of_forall hfC) hfi
  let A := (affineSpan ℝ C).direction
  have hA : A.toAffineSubspace = affineSpan ℝ C :=
    AffineSubspace.direction_eq_self_iff_zero_mem.mpr (subset_affineSpan ℝ C h0)
  let D : Set A := A.subtypeL ⁻¹' C
  have hD : Convex ℝ D := hC.linear_preimage A.subtype
  have hDint : (interior D).Nonempty := by
    apply (hD.interior_nonempty_iff_affineSpan_eq_top).2
    let origin : affineSpan ℝ C := ⟨0, subset_affineSpan ℝ C h0⟩
    let : Nonempty C := ⟨⟨0, h0⟩⟩
    let e := AffineIsometryEquiv.vaddConst ℝ origin
    let L := (affineSpan ℝ C).subtype.comp e.toAffineEquiv.toAffineMap
    have hL : ⇑L = A.subtypeL := by
      funext a
      change (a : E) + 0 = (a : E)
      simp
    change affineSpan ℝ (A.subtypeL ⁻¹' C) = ⊤
    rw [← hL]
    change affineSpan ℝ (e.toAffineEquiv ⁻¹' (((↑) : affineSpan ℝ C → E) ⁻¹' C)) = ⊤
    rw [← AffineSubspace.comap_span,
      affineSpan_coe_preimage_eq_top, AffineSubspace.comap_top]
  have h0int : (0 : A) ∈ interior D := by
    by_contra hn
    obtain ⟨g, hg, hgD⟩ := geometric_hahn_banach_of_nonempty_interior_point hD hn hDint
    let F (x : G) : A := ⟨f x, show f x ∈ A.toAffineSubspace from
      hA ▸ subset_affineSpan ℝ C (hfC x)⟩
    have hFc : Continuous F := hf.subtype_mk _
    have hFi : Integrable F μ := (A.subtypeₗᵢ.lipschitzWith.integrable_comp_iff_of_antilipschitz
      A.subtypeₗᵢ.antilipschitzWith (map_zero _)).mp hfi
    have hFzero : (∫ x, F x ∂μ) = 0 := by
      apply Subtype.val_injective
      change A.subtypeL (∫ x, F x ∂μ) = A.subtypeL 0
      rw [← A.subtypeL.integral_comp_comm hFi, map_zero]
      exact hzero
    have hgF (x : G) : g (F x) ≤ 0 := by
      simpa only [map_zero] using hgD (F x) (hfC x)
    have hI : (∫ x, -g (F x) ∂μ) = 0 := by
      rw [integral_neg, g.integral_comp_comm hFi, hFzero, map_zero, neg_zero]
    have hvanish (x : G) : g (F x) = 0 := by
      by_contra hnx
      have hpos := integral_pos_of_integrable_nonneg_ne_zero
        ((g.continuous.comp hFc).neg) (g.integrable_comp hFi).neg
        (fun y => neg_nonneg.mpr (hgF y)) (x := x) (neg_ne_zero.mpr hnx)
      exact hpos.ne' hI
    let K : AffineSubspace ℝ E := (g.ker.toAffineSubspace).map A.subtype.toAffineMap
    have hK : IsClosed (K : Set E) := K.isClosed_of_finiteDimensional
    have hCK : C ⊆ K := by
      rw [show C = closure (convexHull ℝ (range f)) from closedConvexHull_eq_closure_convexHull]
      apply closure_minimal _ hK
      apply convexHull_min _ K.convex
      rintro _ ⟨x, rfl⟩
      exact ⟨F x, hvanish x, rfl⟩
    have hAK : A.toAffineSubspace ≤ K := hA ▸ affineSpan_le.mpr hCK
    apply hg
    ext a
    obtain ⟨b, hb, hab⟩ := hAK (show (a : E) ∈ A.toAffineSubspace from a.property)
    have hba : b = a := Subtype.val_injective hab
    simpa [hba] using hb
  unfold intrinsicInterior
  rw [← hA]
  exact ⟨(0 : A), h0int, rfl⟩


end Theory.PhaseOrbits
