import math.DropletMomentCubic
import math.DropletTolerance

/-!
# The four transition powers and their two gain-independent ratios

The gains may be chosen independently for the two different orders.
Only a comparison within a single order cancels a gain.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


def four : Finset (ℕ × ℕ) := {(6,2),(2,2),(6,3),(3,3)}

theorem four_legal {N : ℕ} (hn : 6 ≤ N) : allowed N four ∧ four.card = 4 := by
  refine ⟨?_,by decide⟩
  intro z h
  simp only [four,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> dsimp <;> omega

def feasibleRatios (x y : ℝ) : Prop := x * (4*x-3*y)^2 ≤ y^2

variable {μ : Measure ℝ} {g : ℕ → ℝ} {N : ℕ}

theorem Law.ratios (l : Law μ) (hg : ∀ i, 0 < g i) (hn : 6 ≤ N) :
    feasibleRatios (estimated μ g N 6 2 / estimated μ g N 2 2)
      (estimated μ g N 6 3 / estimated μ g N 3 3) := by
  let m := N-6
  have u (i) : 0 < moment μ (m+i) := l.pos _
  have v := l.cubic_square m 1
  dsimp only [one_mul] at v
  let a := moment μ m
  let b := moment μ (m+2)
  let c := moment μ (m+3)
  let d := moment μ (m+4)
  let e := moment μ (m+6)
  have ha : 0 < a := l.pos _
  have he : 0 < e := l.pos _
  have hx : estimated μ g N 6 2 / estimated μ g N 2 2 = b*d/(a*e) := by
    unfold estimated
    rw [show N-2 = m+4 by omega,show m+4+2 = m+6 by omega]
    change g 2 * (b/a) / (g 2 * (e/d)) = _
    have := hg 2
    have hd : 0 < d := u _
    field_simp
  have hy : estimated μ g N 6 3 / estimated μ g N 3 3 = c^2/(a*e) := by
    unfold estimated
    rw [show N-3 = m+3 by omega,show m+3+3 = m+6 by omega]
    change g 3 * (c/a) / (g 3 * (e/c)) = _
    have := hg 3
    have hc : 0 < c := u _
    field_simp
  rw [hx,hy,feasibleRatios]
  change b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) at v
  field_simp
  linarith only [v]

def outer (N : ℕ) := (column N 4 * column N 2)/(column N 6 * column N 0)

def innerRatio (N : ℕ) := column N 3 ^ 2/(column N 6 * column N 0)

theorem outer_eq (hn : 6 ≤ N) : target N 6 2 / target N 2 2 = outer N := by
  have h := positive hn (by decide)
  have a := positive (N:=N) (k:=2) (by omega) (by decide)
  have b := positive (N:=N) (k:=0) (by omega) (by decide)
  change column N 4 / column N 6 / (column N 0 / column N 2) = _
  unfold outer
  field_simp

theorem inner_eq (hn : 6 ≤ N) : target N 6 3 / target N 3 3 = innerRatio N := by
  have h := positive hn (by decide)
  have a := positive (N:=N) (k:=3) (by omega) (by decide)
  have b := positive (N:=N) (k:=0) (by omega) (by decide)
  change column N 3 / column N 6 / (column N 0 / column N 3) = _
  unfold innerRatio
  field_simp

theorem outer_pos (hn : 6 ≤ N) : 0 < outer N := by
  rw [← outer_eq hn]
  exact div_pos (target_pos (by decide) (by decide) hn (by decide))
    (target_pos (by decide) (by decide) (by omega) (by decide))

theorem inner_pos (hn : 6 ≤ N) : 0 < innerRatio N := by
  rw [← inner_eq hn]
  exact div_pos (target_pos (by decide) (by decide) hn (by decide))
    (target_pos (by decide) (by decide) (by omega) (by decide))

end
end Theory.Droplet.MomentFit
