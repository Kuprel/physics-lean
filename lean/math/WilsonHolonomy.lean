import math.WilsonContrast
import math.WilsonClustering

/-!
# Haar contrasts of plaquette observables

Changing any one of the four bonds by a Haar multiplier gives Haar
holonomy. This gives an explicit variance per plaquette, independent
of the size of the lattice.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]


open WilsonLocal

variable {P : Type} [DecidableEq I] (S : Sides I P) (q : P)

def Regular : Prop :=
  S.a q ≠ S.b q ∧ S.a q ≠ S.c q ∧ S.a q ≠ S.d q ∧
    S.b q ≠ S.c q ∧ S.b q ≠ S.d q ∧ S.c q ≠ S.d q

theorem grid_regular {V : Type} [AddCommGroup V] (u : WilsonLocal.Axis → V)
    (a : ∀ i, u i ≠ 0) (v : V × Plane) : Regular (grid u) v := by
  obtain ⟨x,⟨⟨i,j⟩,h⟩⟩ := v
  change i < j at h
  simp [Regular,grid,h.ne,h.ne',a]

theorem grid_incomparable {V : Type} [AddCommGroup V] [DecidableEq V]
    (u : WilsonLocal.Axis → V) (a : Function.Injective u) :
    Pairwise fun x y => ¬((grid u).links x : Set (V × WilsonLocal.Axis)) ⊆ (grid u).links y := by
  rintro ⟨x,⟨⟨i,j⟩,h⟩⟩ ⟨y,⟨⟨k,l⟩,e⟩⟩ n b
  change i < j at h
  change k < l at e
  have f := b (show (x,i) ∈ _ by simp [Sides.links,grid])
  have g := b (show (x,j) ∈ _ by simp [Sides.links,grid])
  simp only [Finset.mem_coe,Sides.links,grid,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq] at f g
  have m : y + u k ≠ y + u l := by simpa using a.ne e.ne
  grind

def plaquette (F : C(G,ℝ)) : C(I → G,ℝ) :=
  ⟨fun x => F (S.face q x),by unfold Sides.face; fun_prop⟩

omit [Fintype I] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem plaquette_local (F : C(G,ℝ)) : Uses (S.links q) (plaquette S q F) := by
  intro x y e
  change F (S.face q x) = F (S.face q y)
  unfold Sides.face
  rw [e (show S.a q ∈ (↑(S.links q) : Set I) by simp [Sides.links])]
  rw [e (show S.b q ∈ (↑(S.links q) : Set I) by simp [Sides.links])]
  rw [e (show S.c q ∈ (↑(S.links q) : Set I) by simp [Sides.links])]
  rw [e (show S.d q ∈ (↑(S.links q) : Set I) by simp [Sides.links])]

variable (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  [ν.IsMulRightInvariant] [ν.IsInvInvariant] (μ : Measure (I → G)) [IsProbabilityMeasure μ]

omit [ν.IsInvInvariant] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [DecidableEq I]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [Fintype I] [Group G]
    [IsTopologicalGroup G] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem link_integral {i : I} (a : MeasurePreserving (Function.eval i) μ ν)
    {f : G → ℝ} (c : Continuous f) :
    (∫ z, f (z i) ∂μ) = ∫ t, f t ∂ν := by
  rw [← a.map_eq,integral_map a.measurable.aemeasurable c.aestronglyMeasurable]

omit [ν.IsInvInvariant] [DecidableEq I] [CompactSpace G] [T2Space G] [Fintype I]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SecondCountableTopology G] in
theorem translated_link {i : I} (a : MeasurePreserving (Function.eval i) μ ν)
    (F : C(G,ℝ)) (x y : G) : (∫ z, F (x * (z i * y)) ∂μ) = ∫ t, F t ∂ν := by
  rw [link_integral ν μ a (f:=fun t => F (x * (t * y))) (by fun_prop)]
  rw [integral_mul_right_eq_self (fun t => F (x*t)),integral_mul_left_eq_self]

omit [DecidableEq I] [CompactSpace G] [T2Space G] [Fintype I]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SecondCountableTopology G] in
theorem inverted_link {i : I} (a : MeasurePreserving (Function.eval i) μ ν)
    (F : C(G,ℝ)) (x y : G) : (∫ z, F (x * ((z i)⁻¹ * y)) ∂μ) = ∫ t, F t ∂ν := by
  rw [link_integral ν μ a (f:=fun t => F (x * (t⁻¹ * y))) (by fun_prop)]
  rw [integral_inv_eq_self (fun t => F (x * (t*y))),
    integral_mul_right_eq_self (fun t => F (x*t)),integral_mul_left_eq_self]

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [Fintype I] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem face_haar_form (r : Regular S q) {i : I} (e : i ∈ S.links q) (x : I → G) :
    ∃ a b : G, (∀ z, S.face q (mask {i} z * x) = a * (z i * b)) ∨
      (∀ z, S.face q (mask {i} z * x) = a * ((z i)⁻¹ * b)) := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := r
  simp only [Sides.links,Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl
  · refine ⟨1,S.face q x,Or.inl (fun z => ?_)⟩
    simp [Sides.face,mask,ab.symm,ac.symm,ad.symm,mul_assoc]
  · refine ⟨x (S.a q),x (S.b q) * ((x (S.c q))⁻¹ * (x (S.d q))⁻¹),Or.inl (fun z => ?_)⟩
    simp [Sides.face,mask,ab,bc.symm,bd.symm,mul_assoc]
  · refine ⟨x (S.a q) * (x (S.b q) * (x (S.c q))⁻¹),(x (S.d q))⁻¹,Or.inr (fun z => ?_)⟩
    simp [Sides.face,mask,ac,bc,cd.symm,mul_assoc]
  · refine ⟨S.face q x,1,Or.inr (fun z => ?_)⟩
    simp [Sides.face,mask,ad,bd,cd,mul_assoc]


variable (a : ∀ i : I, MeasurePreserving (Function.eval i) μ ν) (r : Regular S q)

include a r

omit [IsProbabilityMeasure ν] in
theorem plaquette_prior (F : C(G,ℝ)) {i : I} (e : i ∈ S.links q) :
    prior μ {i} (plaquette S q F) = (∫ t, F t ∂ν) • (1 : C(I → G,ℝ)) := by
  ext x
  rw [prior_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  obtain ⟨u,v,b|b⟩ := face_haar_form S q r e x
  · simp only [plaquette,ContinuousMap.coe_mk,b,translated_link ν μ (a i)]
  · simp only [plaquette,ContinuousMap.coe_mk,b,inverted_link ν μ (a i)]

omit [IsProbabilityMeasure ν] in
theorem plaquette_contrast (F : C(G,ℝ)) :
    Contrast μ (S.links q) (plaquette S q F - (∫ t, F t ∂ν) • (1 : C(I → G,ℝ))) := by
  refine ⟨?_,⟨S.a q,by simp [Sides.links]⟩,?_⟩
  · intro x y e
    simp only [ContinuousMap.sub_apply,plaquette_local S q F _ _ e,
      ContinuousMap.smul_apply,ContinuousMap.one_apply]
  intro i hi
  have b : Uses ({i} : Set I)ᶜ (1 : C(I → G,ℝ)) := fun _ _ _ => rfl
  rw [map_sub,map_smul,prior_const μ _ b,plaquette_prior S q ν μ a r F hi,sub_self]

variable [μ.IsMulLeftInvariant]

omit [IsProbabilityMeasure ν] in
theorem plaquette_average (F : C(G,ℝ)) :
    mean μ 1 (plaquette S q F) = ∫ t, F t ∂ν := by
  rw [mean_haar,← prior_integral μ {S.a q},plaquette_prior S q ν μ a r F
    (by simp [Sides.links])]
  simp

omit a r in
def linkVariance (F : C(G,ℝ)) : ℝ := (∫ t, F t * F t ∂ν) - (∫ t, F t ∂ν)^2

omit [IsProbabilityMeasure ν] in
theorem plaquette_variance (F : C(G,ℝ)) :
    haarVariance μ (plaquette S q F) = linkVariance ν F := by
  let u := plaquette S q F
  change mean μ 1 (plaquette S q (F*F)) - mean μ 1 u * mean μ 1 u = _
  unfold u
  rw [plaquette_average S q ν μ a r,plaquette_average S q ν μ a r,linkVariance,pow_two]
  rfl


omit a r [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] in
theorem linkVariance_pos [ν.IsOpenPosMeasure] {F : C(G,ℝ)} {x y : G} (e : F x ≠ F y) :
    0 < linkVariance ν F := by
  let m := ∫ t, F t ∂ν
  let H t := (F t - m)^2
  have c : Continuous H := by unfold H; fun_prop
  have i := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ:=ν)
  have b : linkVariance ν F = ∫ t, H t ∂ν := by
    have f := F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ:=ν)
    have g : Integrable (fun t => F t * F t) ν := (F*F).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ:=ν)
    have h : H = fun t => F t * F t - (2*m) * F t + m^2 := by
      ext t
      unfold H
      ring
    have z : Integrable (fun t => F t * F t - (2*m) * F t) ν := g.sub (f.const_mul _)
    rw [h,integral_add z (integrable_const (m^2)),
      integral_sub g (f.const_mul (2*m)),integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold m linkVariance
    ring
  rw [b]
  have u : 0 ≤ H := fun t => sq_nonneg _
  apply lt_of_le_of_ne (integral_nonneg u)
  intro h
  have z := (c.ae_eq_iff_eq ν continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg u i).mp h.symm)
  have e' (v : G) : F v = m :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun z v))
  exact e ((e' x).trans (e' y).symm)

end
end Theory.WilsonResampling
