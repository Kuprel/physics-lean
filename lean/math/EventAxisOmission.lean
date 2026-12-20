import math.EventAxisMarker
import math.EventPhaseRobust

/-!
# A receiver missing from the calibration set

At the marked squared radius the data determine three coefficients.
A single pair at the new receiver identifies that orbit. Every
dominant completion of the omitted survey then gives the same
threshold tests, even when its inner geometry is different.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

variable {I : Type*} {P : I → Pairs} {G : Exterior} {U : Factor G} {F : Flash G}
  {Q : Mat} {δ : ℝ}

def reference (P : I → Pairs) :=
  edge P = 64 ∧ lapse P 400 = 160 ∧ first P 400 = 1/10 ∧ scaleAt P 20 = 401/102400

namespace Survey
variable (f : Survey P U)
include f

theorem target (n : U.Dominant) (b : reference P) (x : F.x = 400) : Clocks.Target U F := by
  have j : F.o = 20 := by
    have w := radial_pos (F.inner.trans F.span)
    rw [Flash.x] at x
    nlinarith only [w,x]
  obtain ⟨_,l,m,k⟩ := b
  rw [← x,f.profile F.above.le] at l
  rw [← x,f.one F.above.le] at m
  rw [← j,f.scale F.outer.le] at k
  have c := G.rising _ G.hp.le
  rw [div_eq_iff c.ne'] at l m
  have y : G.A G.p = 10*G.A F.x := by linarith only [m]
  refine ⟨n,j,?_,y,?_⟩
  · rw [y,mul_left_comm] at k
    linarith only [k]
  · rw [Flash.orbit,Site.vertical,G.site_q]
    change G.A F.x/G.Q F.x = _
    rw [div_eq_iff (G.intercept_pos F.above).ne',Exterior.Q]
    linarith only [l,m,congrArg (fun a => a*G.A F.x) x]

theorem locate_mark (b : reference P) (h : U.small F) (o : Normal.Aligned Q)
    (d : δ ∈ Icc (0:ℝ) (2*π)) (i : ℕ) :
    Normal.strength (U.counterPair F h Q δ i) = 1/1200 ↔ F.x = 400 := by
  have j : G.p ≤ 400 := by rw [← f.photon,b.1]; norm_num
  have k : G.label 400 = 1200 := by rw [← f.tag_eq j,tagAt,b.2.1,b.2.2.1]; norm_num
  have e := G.labels.injOn.eq_iff (mem_Ici.mpr F.above.le) (mem_Ici.mpr j)
  rw [← e,k,G.label_eq F.above.le,(U.counter_read F h o d i).2.1,Flash.orbit,Site.vertical,G.site_q]
  change G.A F.x/G.Q F.x = 1/1200 ↔ _
  rw [div_eq_iff (G.intercept_pos F.above).ne',div_eq_iff (G.rising _ (G.hp.trans F.above).le).ne']
  constructor <;> intro g <;> linarith only [g]

theorem withheld (b : reference P) (n : U.Dominant) (d : δ ∈ Icc (0:ℝ) (2*π))
    (o : Normal.Aligned Q) (i : ℕ)
    (m : Normal.strength (U.counterPair F (U.allows n F) Q δ i) = 1/1200) (a : 6 ≤ F.s) :
    F.o = 20 ∧ F.shadow = 1/3 ∧ Window U F 3 := by
  have e := (f.locate_mark b _ o d i).mp m
  have k := f.target n b e
  have y := records U F (U.allows n F) (d:=0) ⟨le_rfl,by positivity⟩
  refine ⟨k.receiver,?_,(y.quick (fast_activated k a y)).2.2⟩
  rw [← (f.light F).1,e,viewAt,b.2.1,b.2.2.1]
  norm_num

end Survey

theorem omitted :
    ∃ (P : Clocks.Index Halo.model.p 400 → Pairs) (_ : Survey P Halo.factor),
      (∀ i, location P i ≠ 400) ∧ reference P ∧
      (∀ (H : Exterior) (V : Factor H), Survey P V → V.Dominant →
        ∀ J : Flash H, J.x = 400 → Clocks.Target V J) := by
  obtain ⟨T,f,_,w⟩ := available Halo.factor Halo.pulse Halo.dominant 400
  have k : Halo.model.p ≤ 400 := by norm_num [Halo.model]
  have r : reference T := by
    rw [reference,f.photon,f.profile k,f.one k,f.scale (r:=20) (by norm_num [Halo.model])]
    norm_num [Halo.model,Halo.factor,Halo.a,Halo.f,Halo.d,Halo.e]
  exact ⟨T,f,w,r,fun _ _ g n _ x => g.target n r x⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
