import math.EventAxisAvailable
import math.EventVerticalLabel

/-!
# Locating a new receiver with just its first pair

The held-out receiver need not reveal an orbit label, a time or an
image. Its two comparisons locate it in the surveyed geometry. In
particular, the prediction of its other arrival direction does not
use a long sequence of measurements at the held-out station.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

variable {I : Type*} (P : I → Pairs)

def tagAt (x : ℝ) := lapse P x / first P x - x
def identify (p : Normal.PairRead) :=
  sInf {x | edge P < x ∧ tagAt P x = 1/Normal.strength p}

def viewAt (x : ℝ) := (lapse P x-x*first P x)/(x*(1-first P x))
def slowAt (x : ℝ) := √(lapse P x-x*first P x)*(2*π/(1-√(first P x)))
def fastAt (x : ℝ) := √(lapse P x-x*first P x)*(2*π/(1+√(first P x)))

namespace Survey
variable {P} {G : Exterior} {U : Factor G} (f : Survey P U) (F : Flash G)
variable {Q : Mat} {δ : ℝ}
include f

theorem tag_eq {x : ℝ} (a : G.p ≤ x) : tagAt P x = G.label x := by
  rw [tagAt,f.profile a,f.one a,div_div_div_cancel_right₀ (G.rising _ G.hp.le).ne',Exterior.label]

theorem recognize (h : U.small F) (o : Normal.Aligned Q) (d : δ ∈ Icc 0 (2*π)) (j : ℕ) :
    identify P (U.counterPair F h Q δ j) = F.x := by
  have k : 1/Normal.strength (U.counterPair F h Q δ j) = G.label F.x := by
    rw [(U.counter_read F h o d j).2.1,Flash.orbit,Site.vertical,G.site_q,one_div,inv_div,
      G.label_eq F.above.le]
    rfl
  rw [identify,f.photon,k]
  have e : {x | G.p < x ∧ tagAt P x = G.label F.x} = {F.x} := by
    ext x
    rw [mem_ofPred_eq,mem_singleton_iff]
    constructor
    · rintro ⟨b,z⟩
      rw [f.tag_eq b.le] at z
      exact G.labels.injOn b.le F.above.le z
    · rintro rfl
      exact ⟨F.above,f.tag_eq F.above.le⟩
  rw [e,csInf_singleton]

theorem light :
    viewAt P F.x = F.shadow ∧ slowAt P F.x = F.longer ∧ fastAt P F.x = F.shorter := by
  have a := F.above.le
  have b := G.rising _ G.hp.le
  have c := sqrt_pos.mpr b
  have x : lapse P F.x - F.x*first P F.x = G.Q F.x/G.A G.p := by
    rw [f.profile a,f.one a,Exterior.Q,sub_div,mul_div_assoc]
  rw [viewAt,slowAt,fastAt,x]
  simp only [f.one a,Flash.shadow,Flash.longer,Flash.shorter,
    Flash.clock,Flash.ω,sqrt_div (G.intercept_pos F.above).le,
    sqrt_div (G.rising _ (G.hp.le.trans a)).le]
  rw [show 1-G.A F.x/G.A G.p = (G.A G.p-G.A F.x)/G.A G.p by rw [sub_div,div_self b.ne'],
    show 1-√(G.A F.x)/√(G.A G.p) = (√(G.A G.p)-√(G.A F.x))/√(G.A G.p) by
      rw [sub_div,div_self c.ne'],
    show 1+√(G.A F.x)/√(G.A G.p) = (√(G.A G.p)+√(G.A F.x))/√(G.A G.p) by
      rw [add_div,div_self c.ne']]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem forecast (h : U.small F) (o : Normal.Aligned Q) (d : δ ∈ Icc 0 (2*π)) (j : ℕ) :
    let x := identify P (U.counterPair F h Q δ j)
    x = F.x ∧ Cap (U.receives F.x F.orbit.rider) (viewAt P x) ∧
      ∀ ζ ∈ Icc (0:ℝ) (2*π), Spacing (U.withMotion F ζ) (slowAt P x) ∧
        Spacing (U.against F ζ) (fastAt P x) := by
  dsimp only
  obtain ⟨m,n,k⟩ := f.light F
  rw [f.recognize F h o d j,m,n,k,← U.threshold F.above]
  exact ⟨rfl,F.silhouette,fun _ a => U.delays F a⟩

end Survey
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
