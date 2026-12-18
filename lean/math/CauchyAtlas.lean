import math.CauchyDomain

/-!
# Symmetric hyperbolic Cauchy evolution on a sliced spacetime

The charts supply the symbol, its cone bound and the local form of the
operator. The energy estimate, existence, uniqueness and finite
propagation are conclusions.
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology
open Hyperbolic Retarded MaxwellPotential
open scoped ContDiff

variable {M Y ι : Type} [MetricSpace M] [Fintype ι] {S : Slicing M}
  {P Q : Law M Y} {f g : Vector ι} {p : M} {a : ℝ} {u v : M → Y}

namespace Chart
variable (C : Chart S Y ι) {s : ℝ} {d : M → Y}

theorem base_open {U : Set Event} (ho : IsOpen U) (s) : IsOpen (base U s) :=
  ho.preimage (continuous_const.prodMk continuous_id)

theorem base_regular (sub : S.shadow s p ⊆ C.e.source)
    (e : C.Represents P f) (hd : C.RegularData a d)
    (hg : (s = a ∧ u = d) ∨ (∀ q ∈ S.shadow s p, S.t q = s → Near P u q)) :
    ∃ D, IsOpen D ∧ base (C.e '' S.shadow s p) s ⊆ D ∧
      ∀ i, ContDiffOn ℝ ∞ (C.trace u s i) D := by
  rcases hg with ⟨rfl,rfl⟩|h
  · refine ⟨base C.e.target s,base_open C.e.open_target _,fun x hx => ?_,hd⟩
    exact (image_mono sub |>.trans C.e.image_source_eq_target.subset) hx
  refine ⟨base (C.regularSet u) s,base_open isOpen_interior _,?_,?_⟩
  · intro x hx
    obtain ⟨q,hq,eq⟩ := hx
    have t : S.t q = s := (C.time q (sub hq)).symm.trans (congrArg Prod.fst eq)
    change (s,x) ∈ C.regularSet u
    rw [← eq]
    exact mem_interior_iff_mem_nhds.mpr (C.regular_near (sub hq) e (h q hq t))
  intro i
  exact (C.regular u i).comp (f:=fun x => (s,x))
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ h => h

theorem start (sub : S.shadow s p ⊆ C.e.source) (e : C.Represents P f)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) C.e.target)
    (hd : C.RegularData a d)
    (hg : (s = a ∧ u = d) ∨ (∀ q ∈ S.shadow s p, S.t q = s → Near P u q)) :
    ∃ O : Set M, IsOpen O ∧ S.shadow s p ⊆ O ∧
      ∃ v, (∀ q ∈ O, P q v) ∧ ∀ q ∈ O, S.t q = s → v q = u q := by
  obtain ⟨D,hD,b,hb⟩ := C.base_regular sub e hd hg
  let G := C.e.target ∩ ({x : Event | x.1 ≠ s} ∪ Prod.snd ⁻¹' D)
  have ho : IsOpen G :=
    C.e.open_target.inter ((isOpen_ne_fun continuous_fst continuous_const).union
      (hD.preimage continuous_snd))
  have incl : C.e '' S.shadow s p ⊆ G := by
    intro x hx
    refine ⟨(image_mono sub |>.trans C.e.image_source_eq_target.subset) hx,?_⟩
    by_cases r : x.1 = s
    · exact Or.inr (b (show (s,x.2) ∈ _ from by rwa [← r]))
    exact Or.inl r
  obtain ⟨L,hl,le,l⟩ := exists_compact_between (C.compact_image sub) ho incl
  have k : L ⊆ C.e.target := fun _ hx => (l hx).1
  have bd : base L s ⊆ D := fun x hx =>
    (l (show (s,x) ∈ L from hx)).2.resolve_left (fun h => h rfl)
  obtain ⟨v,hv,h0,h⟩ := solveOn hl C.e.open_target k C.smooth hf hD bd hb
  let O := C.e.source ∩ C.e ⁻¹' interior L
  have i (q) (hq : q ∈ O) : C.e q ∈ L := interior_subset hq.2
  refine ⟨O,C.e.continuousOn.isOpen_inter_preimage C.e.open_source isOpen_interior,
    fun q hq => ⟨sub hq,le (mem_image_of_mem C.e hq)⟩,C.write v,?_,?_⟩
  · intro q hq
    have g := C.read_write v (C.e.map_source hq.1)
    exact (e q hq.1 _).mpr
      ⟨fun j => (hv j).contDiffAt.congr_of_eventuallyEq (g j),
       evolves_congr (fun _ _ _ => rfl) (fun _ => rfl) g (h _ (i q hq))⟩
  intro q hq ht
  refine C.ext hq.1 fun j => ?_
  rw [(C.read_write v (C.e.map_source hq.1) j).eq_of_nhds]
  have eq : (s,(C.e q).2) = C.e q := by rw [← ht,← C.time q hq.1]
  have hq' := h0 (C.e q).2 (show (s,(C.e q).2) ∈ L from eq.symm ▸ i q hq) j
  simpa only [trace,eq] using hq'

end Chart


structure Atlas (S : Slicing M) (Y ι : Type) [Fintype ι] where
  chart : M → Chart S Y ι
  covers : ∀ p, p ∈ (chart p).e.source
  cones : ∀ p, (chart p).ConesAt p

namespace Atlas
variable (H : Atlas S Y ι) {d : M → Y}

structure System (P : Law M Y) where
  source : M → Vector ι
  smooth : ∀ p i, ContDiffOn ℝ ∞ (source p i) (H.chart p).e.target
  rep : ∀ p, (H.chart p).Represents P (source p)

variable {H}

theorem System.locality (E : H.System P) : GermLocal P :=
  fun p => (H.chart p).local_law (H.covers p) (E.rep p)

theorem System.unique (E : H.System P) : LocalComparison S P P (fun _ => True) :=
  local_comparison H.chart H.cones E.source E.source E.rep E.rep (fun _ _ _ _ _ => rfl)

theorem System.solve (E : H.System P) (hd : ∀ p, (H.chart p).RegularData a d) :
    ∃! u, Initial S P a d u := by
  refine cauchy E.locality E.unique fun p =>
    ⟨(H.chart p).e.source,(H.chart p).e.open_source.mem_nhds (H.covers p),?_⟩
  intro s sub g hg
  exact (H.chart p).start sub (E.rep p) (E.smooth p) (hd p) hg

theorem System.finite_speed (E : H.System P) (F : H.System Q)
    (hu : ∀ q, P q u) (hv : ∀ q, Q q v)
    (src : ∀ q ∈ S.shadow a p, ∀ z, q ∈ (H.chart z).e.source →
      ∀ i, E.source z i ((H.chart z).e q) = F.source z i ((H.chart z).e q))
    (h0 : ∀ q ∈ S.shadow a p, S.t q = a → u q = v q) : u p = v p :=
  (local_comparison H.chart H.cones E.source F.source E.rep F.rep
    (same:=fun q => q ∈ S.shadow a p) (fun z q h k => src q k z h)).global
    (fun _ _ => Eventually.of_forall hu) (fun _ _ => Eventually.of_forall hv)
    (fun _ h => h) h0

end Atlas

end
end Theory.CauchyEvolution
