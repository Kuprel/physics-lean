import math.WilsonTilts

/-!
# One fixed plane of plaquettes on a periodic lattice

Each pivot link occurs in exactly two possible positions for this
choice of plane. The bound applies to every subset of base sites.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G J : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {D : C(I → G,ℝ)} {K a q : ℝ} {A : Set I}

open WilsonLocal
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
  (u : WilsonLocal.Axis → V) (b : Plane)


def planeFactor (F : C(G,ℝ)) (x : V) := plaquette (grid u) (x,b) F

theorem plane_dependence (F : C(G,ℝ)) (x : V) :
    ∃ t : Finset V, t.card ≤ 2 ∧ ∀ y ∉ t, Uses ({(x,b.val.1)} : Set _)ᶜ (planeFactor u b F y) := by
  refine ⟨{x,x-u b.val.2},?_,?_⟩
  · exact (Finset.card_insert_le ..).trans (by simp)
  intro y z
  apply (plaquette_local (grid u) (y,b) F).mono
  have h := ne_of_lt b.property
  intro e a d
  change e ∈ ({(x,b.val.1)} : Set _) at d
  have r : e = (x,b.val.1) := d
  subst e
  simp [Sides.links,grid,h] at a
  apply z
  rcases a with r|r
  · exact Finset.mem_insert.mpr (.inl r.symm)
  exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (eq_sub_iff_add_eq.mpr r.symm)))

variable (ν : Measure G) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
  (μ : Measure (V × WilsonLocal.Axis → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

omit [μ.IsMulLeftInvariant] in
theorem plane_average (t : ∀ i, u i ≠ 0)
    (r : ∀ i, MeasurePreserving (Function.eval i) μ ν)
    (F : C(G,ℝ)) (x : V) :
    prior μ {(x,b.val.1)} (1-planeFactor u b F x) =
      (∫ g, 1-F g ∂ν) • (1 : C(V × WilsonLocal.Axis → G,ℝ)) := by
  have h : 1-planeFactor u b F x = plaquette (grid u) (x,b) (1-F) := rfl
  rw [h]
  exact plaquette_prior (grid u) (x,b) ν μ r (grid_regular _ t _) (1-F) (by simp [Sides.links,grid])

theorem plane_bound (t : ∀ i, u i ≠ 0) (r : ∀ i, MeasurePreserving (Function.eval i) μ ν)
    {W : C(V × WilsonLocal.Axis → G,ℝ)} (p : ∀ x, 0 < W x)
    (k : ∀ i, LocalCost W {i} K) {F : C(G,ℝ)}
    (l : ∀ x, exp (-a) ≤ F x) (h : ∀ x, F x ≤ 1) (z : 0 ≤ a)
    (v : 0 ≤ 1-exp (-(K+2*a))*(∫ g, 1-F g ∂ν)) (s : Finset V) :
    (∫ x, (∏ y ∈ s, planeFactor u b F y x) * W x ∂μ) ≤
      (1-exp (-(K+2*a))*(∫ g, 1-F g ∂ν))^s.card * ∫ x, W x ∂μ := by
  have e : 0 ≤ ∫ g, 1-F g ∂ν := integral_nonneg fun g => sub_nonneg.mpr (h g)
  have d := tilt_bound μ (fun x => {(x,b.val.1)}) (fun x => k _) p
    (F := planeFactor u b F) (fun _ _ => l _) (fun _ _ => h _) z (plane_dependence u b F)
    e (plane_average u b ν μ t r F) (by simpa using v) s
  simpa only [tilted,ContinuousMap.mul_apply,ContinuousMap.prod_apply,Nat.cast_ofNat] using d


end
end Theory.WilsonResampling
