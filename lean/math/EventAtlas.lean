import math.EventManifold

/-!
# Equivalence of the local test and a regular atlas

A tuple valid at one point stays valid in a neighborhood on any
compatible smooth region. Consequently we can require that all charts
be selected directly from probability readings. In a regular model the
change to these charts is always possible.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set Module
open scoped ContDiff Manifold

variable {E : Type*} {D : Table E} {p : E} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem Region.persists [CompleteSpace V] {U : Region D V} (m : p ∈ U.source)
    {f : Fin n → E} (valid : LocalTest D p (read D f)) :
    ∀ᶠ x in near D p, LocalTest D x (read D f) := by
  let _ := topology D
  obtain ⟨B,e⟩ := local_iff.mp valid
  let C := U.patch m
  have t := ((C.change B).continuousAt_fderiv (by simp)).tendsto.comp C.continuous
  have ev : ∀ᶠ x in near D p,
      fderiv ℝ (B.read ∘ U.back) (U.f x) ∈
        range ((↑) : (V ≃L[ℝ] Readings n) → V →L[ℝ] Readings n) :=
    t.eventually (ContinuousLinearEquiv.nhds (C.changeLinear B))
  rw [e] at ev
  filter_upwards [U.isOpen.mem_nhds m,ev] with x hx h
  obtain ⟨L,l⟩ := h
  have s : SmoothAt D x (read D f) := read_smooth D f x
  apply (U.patch hx).rechart (f := read D f) s L
  rw [l]
  exact (((U.patch hx).smooth_iff (f := read D f)).mp s |>.differentiableAt (by simp)).hasFDerivAt

theorem Covered.atlasTest [FiniteDimensional ℝ V] (cover : Covered D V)
    (b : Balanced D) (s : ∀ p, Joint D p) (g : ∀ p, Metric D p) :
    AtlasTest D (finrank ℝ V) := by
  intro p
  obtain ⟨U,m⟩ := cover p
  obtain ⟨f,_,t⟩ := (U.patch m).nearby b (s p) (g p) (S := univ) univ_mem
  exact ⟨f,Region.persists m t⟩

theorem atlas_iff (b : Balanced D) (s : ∀ p, Joint D p) (g : ∀ p, Metric D p) :
    AtlasTest D n ↔ Covered D (Readings n) := by
  refine ⟨AtlasTest.covered,fun h => ?_⟩
  have t := h.atlasTest b s g
  rw [show finrank ℝ (Readings n) = n from (finrank_pi ℝ).trans (Fintype.card_fin n)] at t
  exact t

theorem AtlasTest.manifold (a : AtlasTest D n) :
    let _ := topology D
    let _ := a.covered.charted
    T2Space E ∧ IsManifold 𝓘(ℝ,Readings n) ∞ E ∧ ∀ p : E, dimension D p = n := by
  refine ⟨a.covered.hausdorff,a.covered.manifold,fun p => ?_⟩
  exact (a.covered.dimension_eq p).trans ((finrank_pi ℝ).trans (Fintype.card_fin n))

theorem global_cover {f : E → V} (inj : Function.Injective f)
    (valid : ∀ p, LocalTest D p f) : Covered D V := by
  let _ := topology D
  intro p
  exact ⟨⟨univ,⟨p,mem_univ p⟩,isOpen_univ,f,inj.injOn,fun q _ => valid q⟩,mem_univ _⟩

theorem Wave.Marks.Passes.atlas {M : Wave.Marks E n} (h : M.Passes D) :
    AtlasTest D (n+2) := by
  have k := global_cover h.full.injective (fun p => (h.chart p).localTest)
  have e : finrank ℝ (Wave.Point n) = n+2 :=
    (k.dimension_eq M.origin).symm.trans (h.rank M.origin)
  rw [← e]
  exact k.atlasTest h.balanced_table h.joint (fun x => (h.lorentzian x).metric)

end
end Theory.EventGeometry
