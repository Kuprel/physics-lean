import math.EventMetric

/-!
# A local chart test on finite profiles

The tuple may change from point to point. Its readings must separate
labels nearby, take neighborhoods onto neighborhoods and express every
other reading by a smooth function near that point. These tests use
only the given table and its induced notion of nearness.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {E : Type*} {D : Table E} {p : E}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {n : ℕ}

structure LocalTest (D : Table E) (p : E) (f : E → V) : Prop where
  smooth : SmoothAt D p f
  separates : ∃ U ∈ near D p, InjOn f U
  fills : map f (near D p) = 𝓝 (f p)
  graphs : ∀ a : E, ∃ g : V → ℝ, ContDiffAt ℝ ∞ g (f p) ∧
    (fun x => D x a) =ᶠ[near D p] g ∘ f

theorem Patch.localTest (C : Patch D p V) : LocalTest D p C.read := by
  refine ⟨C.smooth,⟨{x | C.write (C.read x) = x},C.left,?_⟩,C.read_nhds,?_⟩
  · intro x hx y hy e
    exact (show C.write (C.read x) = x from hx).symm.trans ((congrArg C.write e).trans hy)
  · intro a
    exact ⟨fun z => D (C.write z) a,C.plot a,(C.left.fun_comp (fun x => D x a)).symm⟩

theorem local_iff :
    LocalTest D p f ↔ ∃ C : Patch D p V, C.read = f := by
  constructor
  · intro a
    obtain ⟨U,hU,inj⟩ := a.separates
    let _ : Nonempty E := ⟨p⟩
    let g := Function.invFunOn f U
    have left : g ∘ f =ᶠ[near D p] id := by
      filter_upwards [hU] with x hx using inj.leftInvOn_invFunOn hx
    have right : f ∘ g =ᶠ[𝓝 (f p)] id := by
      rw [← a.fills,EventuallyEq,eventually_map]
      exact left.fun_comp f
    have tg : Tendsto g (𝓝 (f p)) (near D p) := by
      rw [← a.fills,Tendsto,map_map,map_congr left,map_id]
    refine ⟨⟨f,g,a.smooth,a.fills.le,?_,left,right⟩,rfl⟩
    intro w
    obtain ⟨v,s,e⟩ := a.graphs w
    exact s.congr_of_eventuallyEq ((e.comp_tendsto tg).trans (right.fun_comp v))
  · rintro ⟨C,rfl⟩
    exact C.localTest

abbrev Readings (n : ℕ) := Fin n → ℝ

def read (D : Table E) (a : Fin n → E) (p : E) : Readings n := fun i => D p (a i)

theorem read_smooth (D : Table E) (a : Fin n → E) (p : E) : SmoothAt D p (read D a) := by
  intro X _ _ c x _ h
  exact contDiffAt_pi.mpr (fun i => h (a i))

/-- This criterion quantifies over tuples of events only. -/
def Local (D : Table E) (p : E) (n : ℕ) := ∃ a : Fin n → E, LocalTest D p (read D a)

theorem Local.patch (h : Local D p n) : Nonempty (Patch D p (Readings n)) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨C,_⟩ := local_iff.mp a
  exact ⟨C⟩

theorem Local.rank (h : Local D p n) : dimension D p = n := by
  obtain ⟨C⟩ := h.patch
  rw [C.rank,Module.finrank_pi,Fintype.card_fin]

theorem Local.unique {m : ℕ} (h : Local D p n) (k : Local D p m) : n = m :=
  h.rank.symm.trans k.rank

theorem Local.hausdorff (all : ∀ p, ∃ n, Local D p n) : @T2Space E (topology D) := by
  apply (hausdorff_iff D).mpr
  intro x y e
  obtain ⟨_,a⟩ := all x
  obtain ⟨C⟩ := a.patch
  exact C.separates e

def reading (D : Table E) (p a : E) : Signal D p := ⟨fun x => D x a,smooth_reading D p a⟩

/-- The first derivatives of the individual readings detect all directions. -/
def Detects (D : Table E) (p : E) :=
  ∀ v : Tangent D p, (∀ a, v.val (reading D p a) = 0) → v = 0

theorem Local.detects (h : Local D p n) : Detects D p := by
  obtain ⟨a,t⟩ := h
  obtain ⟨C,e⟩ := local_iff.mp t
  intro v data
  obtain ⟨x,rfl⟩ := C.tangentEquiv.surjective v
  rw [map_eq_zero_iff _ C.tangentEquiv.injective]
  funext i
  let f : Readings n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have a' : (reading D p (a i)).val ∘ C.write =ᶠ[𝓝 (C.read p)] f := by
    have u := C.right.fun_comp f
    rw [e] at u ⊢
    exact u
  have d := data (a i)
  change fderiv ℝ ((reading D p (a i)).val ∘ C.write) (C.read p) x = 0 at d
  rw [a'.fderiv_eq,f.fderiv] at d
  exact d

end
end Theory.EventGeometry
