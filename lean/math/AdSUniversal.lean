import math.AdSAction
import math.AdSCoverGroup
import math.AdSFlows

/-!
# The lifted flows and the kernel on a universal covering group
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PreconnectedSpace G]

/-- Centrality lifts because left and right translations agree over the base
and agree at the identity of the connected cover. -/
theorem center_iff (p : G →* SL) (hp : IsCoveringMap p) (hs : Function.Surjective p) (g : G) :
    g ∈ Subgroup.center G ↔ p g = 1 ∨ p g = -1 := by
  rw [← center,Subgroup.mem_center_iff,Subgroup.mem_center_iff]
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := hs x
    rw [← map_mul,h,map_mul]
  · intro h x
    have q : (fun y => y*g) = (fun y => g*y) := by
      apply hp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 1
      · simp
      · funext y
        simp only [Function.comp_apply,map_mul,h]
    exact congrFun q x

omit [TopologicalSpace G] [IsTopologicalGroup G] [PreconnectedSpace G] in
theorem equivariant (p : G →* SL) (g h x : G) :
    p (action G (g,h) x) = action SL (p g,p h) (p x) := by
  simp only [act,map_mul,map_inv]

theorem lifted_kernel (p : G →* SL) (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (g h : G) :
    (g,h) ∈ (action G).ker ↔ g = h ∧ (p g = 1 ∨ p g = -1) := by
  rw [kernel,center_iff p hp hs]

theorem universal_kernel (z : Universal × Universal) :
    z ∈ (action Universal).ker ↔ ∃ g : Subgroup.center Universal, z = (g.val,g.val) := by
  obtain ⟨g,h⟩ := z
  rw [kernel]
  constructor
  · rintro ⟨rfl,hg⟩
    exact ⟨⟨_,hg⟩,rfl⟩
  · rintro ⟨u,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨rfl,u.2⟩

theorem covering_hyperboloid :
    IsCoveringMap (identify.symm ∘ Universal.projection) ∧
    Function.Surjective (identify.symm ∘ Universal.projection) ∧
    SimplyConnectedSpace Universal :=
  ⟨Universal.covering.homeomorph_comp identify.symm,
    identify.symm.surjective.comp Universal.surjective,inferInstance⟩

namespace Universal

theorem lifted (M : Alg) :
    ∃! f : C(ℝ,Universal), f 0 = 1 ∧ (∀ t, projection (f t) = flow M t) ∧
      ∀ t u, f (t+u) = f t * f u := by
  obtain ⟨f,hf,e⟩ := lifts (flow M) (continuous_flow M) 0 (flow_zero M)
  have add (t u : ℝ) : f (t+u) = f t * f u := by
    have h : (fun v => f (t+v)) = (fun v => f t * f v) :=
      unique _ _ (by fun_prop) (by fun_prop) 0 (by simp [hf])
        (by intro x; simp [π_mul,e,flow_add])
    exact congrFun h u
  refine ⟨f,⟨hf,e,add⟩,?_⟩
  rintro g ⟨hg,p,_⟩
  exact DFunLike.ext' (unique g f g.continuous f.continuous 0 (hg.trans hf.symm)
    (fun x => (p x).trans (e x).symm))

def flowUp (M : Alg) := (lifted M).exists.choose

theorem flowUp_add (M : Alg) (t u : ℝ) :
    flowUp M (t+u) = flowUp M t * flowUp M u := (lifted M).exists.choose_spec.2.2 t u

theorem projects (M N : Alg) (x : Universal) (t : ℝ) :
    projection (action Universal (flowUp M t,flowUp N t) x) = orbit M N (projection x) t := by
  rw [equivariant,flowUp,flowUp,(lifted M).exists.choose_spec.2.1,
    (lifted N).exists.choose_spec.2.1]
  rfl

end Universal


end
end Theory.AdSGlobal
