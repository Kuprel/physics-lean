import math.CauchyChart

/-!
# Local energy comparison gives a global domain of dependence
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology
open Hyperbolic Retarded MaxwellPotential
open scoped ContDiff

variable {M Y ι : Type} [MetricSpace M] [Fintype ι] {S : Slicing M}
  {P Q : Law M Y} {f g : Vector ι} {p : M} {a : ℝ} {u v : M → Y}

namespace Chart
variable (C : Chart S Y ι)

theorem compact_image (h : S.shadow a p ⊆ C.e.source) :
    IsCompact (C.e '' S.shadow a p) :=
  (S.compact a p).image_of_continuousOn (C.e.continuousOn.mono h)

def regularSet (u : M → Y) :=
  interior {x | ∀ i, ContDiffAt ℝ ∞ (C.read u i) x}

theorem regular (u) (i) : ContDiffOn ℝ ∞ (C.read u i) (C.regularSet u) :=
  fun _ hx => (interior_subset hx i).contDiffWithinAt

theorem image_regular (h : S.shadow a p ⊆ C.e.source) (e : C.Represents P f)
    (hu : ∀ q ∈ S.shadow a p, Near P u q) :
    C.e '' S.shadow a p ⊆ C.regularSet u := by
  rintro _ ⟨q,hq,rfl⟩
  exact mem_interior_iff_mem_nhds.mpr (C.regular_near (h hq) e (hu q hq))

theorem image_law (h : S.shadow a p ⊆ C.e.source) (e : C.Represents P f)
    (hu : ∀ q ∈ S.shadow a p, Near P u q) :
    ∀ x ∈ C.e '' S.shadow a p, EvolvesAt C.A f (C.read u) x := by
  rintro _ ⟨q,hq,rfl⟩
  exact ((e q (h hq) u).mp (hu q hq).self_of_nhds).2

theorem compare (e : C.Represents P f) (d : C.Represents Q g)
    (h : S.shadow a p ⊆ C.e.source) (hab : a ≠ S.t p)
    (N : NormalCone C.speed a (C.e p) (C.e '' S.shadow a p))
    (hu : ∀ q ∈ S.shadow a p, Near P u q)
    (hv : ∀ q ∈ S.shadow a p, Near Q v q)
    (src : ∀ q ∈ S.shadow a p, ∀ i, f i (C.e q) = g i (C.e q))
    (h0 : ∀ q ∈ S.shadow a p, S.t q = a → u q = v q) : u p = v p := by
  let U := C.e.target ∩ (C.regularSet u ∩ C.regularSet v)
  have ho : IsOpen U := C.e.open_target.inter (isOpen_interior.inter isOpen_interior)
  have hs : C.e '' S.shadow a p ⊆ U := by
    intro y hy
    exact ⟨(image_mono h |>.trans C.e.image_source_eq_target.subset) hy,
      C.image_regular h e hu hy,C.image_regular h d hv hy⟩
  have hp := h (S.self _ _)
  have ht : a ≠ (C.e p).1 := by rw [C.time p hp]; exact hab
  refine C.ext hp fun i => (N.cut C.scale ht).compareOn (C.compact_image h) ho hs
    (mem_image_of_mem _ (S.self _ _)) (fun b j k => (C.smooth b j k).mono inter_subset_left)
    (fun _ hx => C.symbol _ (hs hx).1)
    (fun j => (C.regular u j).mono fun _ hx => hx.2.1)
    (fun j => (C.regular v j).mono fun _ hx => hx.2.2)
    (C.image_law h e hu) (C.image_law h d hv) ?_ ?_ i
  · rintro _ ⟨q,hq,rfl⟩
    exact src q hq
  rintro _ ⟨q,hq,rfl⟩ he j
  rw [C.time q (h hq)] at he
  rw [C.read_at u (h hq),C.read_at v (h hq),h0 q hq he]

end Chart

variable {same : M → Prop}

theorem local_comparison (C : M → Chart S Y ι)
    (geom : ∀ p, (C p).ConesAt p)
    (f g : M → Vector ι)
    (e : ∀ p, (C p).Represents P (f p)) (d : ∀ p, (C p).Represents Q (g p))
    (src : ∀ z q, q ∈ (C z).e.source → same q →
      ∀ i, f z i ((C z).e q) = g z i ((C z).e q)) :
    LocalComparison S P Q same := by
  intro z
  obtain ⟨δ,hδ,cmp⟩ := geom z
  refine ⟨δ,hδ,?_⟩
  filter_upwards [cmp] with p hp a ha u v hu hv hs h0
  by_cases h : a = S.t p
  · exact h0 p (S.self a p) h.symm
  obtain ⟨k,⟨N⟩⟩ := hp a ha h
  exact (C z).compare (e z) (d z) k h N hu hv (fun q hq => src z q (k hq) (hs q hq)) h0

end
end Theory.CauchyEvolution
