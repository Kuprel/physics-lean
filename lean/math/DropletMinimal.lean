import math.DropletThreePowers
import math.DropletFourNoise

/-!
# The fewest observations that can disprove a common positive law

There is no obstruction for ranks two through six. Four readings
are necessary and sufficient at ranks seven through twenty-five.
From rank twenty-six onward a pair is necessary and sufficient.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {N k i j q r p : ℕ} {s : Finset (ℕ × ℕ)}

theorem one_order (hn : 2 ≤ N) (hi : N < 26)
    (a : allowed N {(k,q),(i,r),(j,p)}) (h : q ≠ r) (e : q ≠ p) :
    fits N {(k,q),(i,r),(j,p)} := by
  refine add_single (pairs hn (s:={(i,r),(j,p)}) ?_ hi Finset.card_le_two) ?_ a
  · exact fun z hz => a z (Finset.mem_insert_of_mem hz)
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact Ne.symm h
  rw [Finset.mem_singleton.mp hz]
  exact Ne.symm e

theorem triples (hn : 2 ≤ N) (a : allowed N s) (hi : N < 26)
    (c : s.card ≤ 3) : fits N s := by
  rcases c.eq_or_lt with e|e
  · obtain ⟨⟨k,q⟩,⟨i,r⟩,⟨j,p⟩,x,y,z,rfl⟩ := Finset.card_eq_three.mp e
    by_cases w : q = r
    · subst r
      by_cases f : q = p
      · subst p
        simp only [ne_eq,Prod.mk.injEq,and_true] at x y z
        exact common_three hi a x y z
      rw [show ({(k,q),(i,q),(j,p)} : Finset _) = {(j,p),(k,q),(i,q)} by ext; simp; tauto] at a ⊢
      exact one_order hn hi a (Ne.symm f) (Ne.symm f)
    by_cases f : q = p
    · subst p
      rw [Finset.insert_comm] at a ⊢
      exact one_order hn hi a (Ne.symm w) (Ne.symm w)
    exact one_order hn hi a w f
  exact pairs hn a hi (by omega)

def rulesOut (N n : ℕ) := ∃ s, allowed N s ∧ s.card ≤ n ∧ ¬fits N s

theorem minimum (hn : 2 ≤ N) (n : ℕ) :
    rulesOut N n ↔ (7 ≤ N ∧ 4 ≤ n) ∨ (26 ≤ N ∧ 2 ≤ n) := by
  constructor
  · rintro ⟨s,a,b,h⟩
    have p : 7 ≤ N := by by_contra! f; exact h (small hn (by omega) a)
    by_cases k : N < 26
    · exact Or.inl ⟨p,by by_contra! l; exact h (triples hn a k (by omega))⟩
    exact Or.inr ⟨by omega,by by_contra! l; exact h (singleton a (by omega))⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · have h := four_legal (N:=N) (by omega)
    exact ⟨four,h.1,h.2.le.trans b,four_exact a⟩
  refine ⟨{(6,2),(5,2)},?_,Finset.card_le_two.trans b,pair_fails a⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> dsimp <;> omega

end
end Theory.Droplet.MomentFit
