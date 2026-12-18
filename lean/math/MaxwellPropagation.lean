import math.MaxwellDevelopment

/-!
# Global constraint propagation and causal comparison
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
open CauchyEvolution
variable {X : Type} [MetricSpace X]

namespace Geometry
variable (G : Geometry X) {s r : G.Current} {a : ℝ} {d c : X → Flux}
  {u v : ℝ × X → Flux}

def Solution (s : G.Current) (a : ℝ) (d : X → Flux) (u : ℝ × X → Flux) :=
  (∀ i, Laws (G.patch i).F (G.patch i).l (s.j i) (s.ρ i) (G.tensor i u)) ∧
  ∀ x, u (a,x) = d x

theorem global_iff : (∀ p, G.law s p u) ↔
    ∀ i, Evolution (G.patch i).F (s.j i) (G.D i u) (G.B i u) := by
  constructor
  · intro h i
    have l (p) : G.localEq s i u p := by
      have e := h ((G.patch i).e.symm p) i ((G.patch i).in_source p)
      rwa [(G.patch i).e.right_inv ((G.patch i).in_target p)] at e
    exact ⟨fun k => contDiff_iff_contDiffAt.mpr fun p => (l p).1 k,
      fun k => contDiff_iff_contDiffAt.mpr fun p => (l p).2.1 k,fun p => (l p).2.2⟩
  intro h p i _
  exact ⟨fun k => ((h i).electric k).contDiffAt,fun k => ((h i).magnetic k).contDiffAt,
    (h i).laws _⟩

theorem trace_eq (h : ∀ x, u (a,x) = d x) (i) :
    atTime (G.D i u) a = G.dataD i d ∧ atTime (G.B i u) a = G.dataB i d := by
  have e (x) : G.read i u (a,x) = G.read i (extendData d) (0,x) :=
    congrArg (G.coord i x) (h ((G.patch i).space.symm x))
  exact ⟨funext fun k => funext fun x => congrFun (congrArg Prod.fst (e x)) k,
    funext fun k => funext fun x => congrFun (congrArg Prod.snd (e x)) k⟩

theorem propagate (h : G.Evolves s a d u) :
    G.Solution s a d u ↔ G.Admissible s a d := by
  have ev := G.global_iff.mp h.1
  have test (i) : Laws (G.patch i).F (G.patch i).l (s.j i) (s.ρ i) (G.tensor i u) ↔
      Compatible a (G.dataD i d) (G.dataB i d) (s.j i) (s.ρ i) := by
    rw [tensor,tensor_iff (fun p => ((G.patch i).pos p).ne'),
      (ev i).propagate (s.smooth_j i) (s.smooth_ρ i) a,
      (G.trace_eq h.2 i).1,(G.trace_eq h.2 i).2]
  have reg : G.SmoothInitial d := by
    intro i
    rw [← (G.trace_eq h.2 i).1,← (G.trace_eq h.2 i).2]
    exact ⟨fun k => ((ev i).electric k).comp (contDiff_const.prodMk contDiff_id),
      fun k => ((ev i).magnetic k).comp (contDiff_const.prodMk contDiff_id)⟩
  exact ⟨fun l => ⟨reg,fun i => (test i).mp (l.1 i)⟩,
    fun l => ⟨fun i => (test i).mpr (l.2 i),h.2⟩⟩

theorem evolution (h : G.Solution s a d u) : G.Evolves s a d u :=
  ⟨G.global_iff.mpr fun i =>
    ((tensor_iff (fun p => ((G.patch i).pos p).ne')).mp (h.1 i)).toEvolution,h.2⟩

theorem unique_solution (H : G.Cauchy) (s : G.Current) (a d) :
    G.Admissible s a d ↔ ∃! u, G.Solution s a d u := by
  constructor
  · intro hd
    obtain ⟨w,hw,uniq⟩ := G.solves H s a hd.1
    exact ⟨w,(G.propagate hw).mpr hd,fun v hv => uniq v (G.evolution hv)⟩
  rintro ⟨w,hw,_⟩
  exact (G.propagate (G.evolution hw)).mp hw

/-- Only the spatial current enters the evolution. -/
def CurrentEqual (s r : G.Current) (q : ℝ × X) :=
  ∀ i, q ∈ (G.patch i).e.source →
    eval3 (s.j i) ((G.patch i).e q) = eval3 (r.j i) ((G.patch i).e q)

theorem finite_speed (H : G.Cauchy) (p : ℝ × X)
    (hu : G.Evolves s a d u) (hv : G.Evolves r a c v)
    (src : ∀ q ∈ H.S.shadow a p, G.CurrentEqual s r q)
    (base : ∀ x, (a,x) ∈ H.S.shadow a p → d x = c x) : u p = v p := by
  apply (G.system H s).finite_speed (G.system H r) (a:=a) hu.1 hv.1
  · intro q hq z hz i
    let i₀ := z.2
    let y := (G.patch i₀).e q
    have e : eval3 (apply3 (G.patch i₀).F.Z (s.j i₀)) y =
        eval3 (apply3 (G.patch i₀).F.Z (r.j i₀)) y := by
      rw [eval_apply3,eval_apply3,src q hq i₀ hz]
    cases i with
    | inl k => exact congrArg Neg.neg (congrFun e k)
    | inr k => rfl
  rintro ⟨t,x⟩ hq ht
  rw [H.time] at ht
  change t = a at ht
  subst t
  rw [hu.2 x,hv.2 x,base _ hq]

theorem field_speed (H : G.Cauchy) (p : ℝ × X)
    (hu : G.Solution s a d u) (hv : G.Solution r a c v)
    (src : ∀ q ∈ H.S.shadow a p, G.CurrentEqual s r q)
    (base : ∀ x, (a,x) ∈ H.S.shadow a p → d x = c x)
    (i) (hp : p ∈ (G.patch i).e.source) :
    G.tensor i u ((G.patch i).e p) = G.tensor i v ((G.patch i).e p) := by
  rw [G.tensor_eq_iff,(G.patch i).e.left_inv hp]
  exact G.finite_speed H p (G.evolution hu) (G.evolution hv) src base


end Geometry

end
end Theory.CurvedMaxwell
