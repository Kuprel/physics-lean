import math.EventFlashClock
import math.EventSphericalClock

/-!
# A clock started and stopped by light arrivals

A probe is prepared anew for every successive pair of arrivals
in one direction. Its orientation relative to the orbit is fixed
but need not be known. The rising gaps converge to a finite limit.
Analyticity ensures that all but finitely many of the probability
tables pass the local clock test, even if the limit is exceptional.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Matrix Filter Topology Orbital JacobiEvolution JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator

namespace Site
variable (S : Site) {Q : Mat}

theorem late {u : ℕ → ℝ} {c : ℝ} (o : Q*Qᵀ = 1)
    (b : ∀ n, u n < c) (l : Tendsto u atTop (𝓝 c)) :
    ∀ᶠ n in atTop, Full.Good (Full.sample (S.experiment Q) (u n)) := by
  let F := S.experiment Q
  let f := fun s => Solver.determinant (B F s)
  have h : AnalyticOnNhd ℝ f univ :=
    fun t _ => Solver.analytic_test ((S.rotating Q o).analytic t (mem_univ _))
  have e (t : ℝ) : Full.Good (Full.sample F t) ↔ f t ≠ 0 := by
    simp only [Solver.test,Full.sample_eq,B_encode,f]
  have k : Tendsto u atTop (𝓝[≠] c) :=
    tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall (fun n => (b n).ne)⟩
  refine k.eventually (p:=fun t => Full.Good (Full.sample (S.experiment Q) t)) ?_
  by_contra bad
  have w : ∃ᶠ t in 𝓝[≠] c, f t = 0 :=
    (not_eventually.mp bad).mono fun t g => not_ne_iff.mp (mt (e t).mpr g)
  have z := h.eq_of_frequently_eq (analyticOnNhd_const (v := (0:ℝ))) w
  obtain ⟨t,m⟩ := (S.usable Q o).exists
  exact (e _).mp m (congrFun z t)

end Site

namespace Optics
def gates (S : Site) (Q : Mat) (u : ℕ → ℝ) (n : ℕ) :=
  Full.sample (S.experiment Q) (u n)

namespace Spacing
variable {u : ℕ → ℝ} {c : ℝ} (h : Spacing u c) (S : Site) {Q : Mat} (o : Q*Qᵀ = 1)
include h o

theorem decode :
    ∀ᶠ n in atTop, let p := gates S Q u n
                   Full.Good p ∧ Solver.elapsed p = u n ∧ slope p = S.a ∧
                     upright p = S.vertical ∧ intercept p = S.q := by
  filter_upwards [S.late o (fun n => (h.1 n).2) h.2.2] with n g
  have d : Seen (gates S Q u n) S (u n) := ⟨Q,o,rfl⟩
  exact ⟨g,d.elapsed_eq g,d.line g⟩

theorem distinct : (range (gates S Q u)).Infinite := by
  obtain ⟨N,v⟩ := eventually_atTop.1 (h.decode S o)
  have a (i : ℕ) : Solver.elapsed (gates S Q u (N+i)) = u (N+i) :=
    (v (N+i) (Nat.le_add_right _ _)).2.1
  have b : Function.Injective (fun n => gates S Q u (N+n)) := by
    intro i j e
    refine Nat.add_left_cancel (show N+i = N+j from ?_)
    apply h.2.1.injective
    change gates S Q u (N+i) = gates S Q u (N+j) at e
    rw [← a,← a,e]
  exact (infinite_range_of_injective b).mono (by rintro _ ⟨i,rfl⟩; exact mem_range_self _)

end Spacing
end Optics
end
end Theory.EventGeometry.Spherical
