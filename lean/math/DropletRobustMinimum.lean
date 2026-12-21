import math.DropletPairNoise

/-!
# The minimal number of readings is unchanged by seven in ten thousand error
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

variable {N n : ℕ} {δ : ℝ} {s : Finset (ℕ × ℕ)}

def excludes (N n : ℕ) (δ : ℝ) :=
  ∃ s, allowed N s ∧ s.card ≤ n ∧ ¬compatible N s δ

theorem rank26 : target 26 6 2 = 259531272/597749 ∧ target 26 5 2 = 342056/789 := by
  norm_num [target,column,Finset.sum_range_succ,Nat.factorial]

theorem pair_edge : compatible 26 {(6,2),(5,2)} pairMargin := by
  obtain ⟨μ,l,h⟩ := unit
  let g := (1+pairMargin)*(342056/789)
  have u : 0 < g := by norm_num [g,pairMargin]
  refine ⟨μ,fun _ => g,l,fun _ => u,?_⟩
  rintro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;>
    norm_num [within,estimated,h,g,rank26.1,rank26.2,pairMargin]

theorem pair_uniform :
    (∀ N, 26 ≤ N → ¬compatible N {(6,2),(5,2)} δ) ↔ δ < pairMargin := by
  constructor
  · intro h
    by_contra! no
    refine h 26 le_rfl (pair_edge.mono ?_ no)
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> dsimp <;> omega
  exact fun k _ e => pair_noise e k

theorem robust_minimum (hn : 2 ≤ N) (p : 0 ≤ δ) (e : δ ≤ 7/10000) :
    excludes N n δ ↔ (7 ≤ N ∧ 4 ≤ n) ∨ (26 ≤ N ∧ 2 ≤ n) := by
  constructor
  · rintro ⟨s,a,b,h⟩
    exact (minimum hn n).mp
      ⟨s,a,b,fun f => h ((compatible_zero.mpr f).mono a p)⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · have w := four_legal (N:=N) (by omega)
    exact ⟨four,w.1,w.2.le.trans b,four_fails a e⟩
  refine ⟨{(6,2),(5,2)},?_,Finset.card_le_two.trans b,
    pair_noise a (e.trans_lt (by norm_num [pairMargin]))⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> dsimp <;> omega

end
end Theory.Droplet.MomentFit
