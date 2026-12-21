import math.QuadraticSamples
import math.QuadraticReadout

/-!
# Four elementary rotations suffice for the colour and packet tests

Each derivative consumes one insertion from the allowed word length.
Moving an adjoint to the opposite side preserves the allowed test set.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicDictionary SingletMinor
open scoped InnerProductSpace

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  {m : Model t x f} {n : Model u x' g} {p q : Prep I} {L : ℕ}

def Compares (L : ℕ) (m : Model t x f) (n : Model u x' g) (p q : Prep I) :=
  ∀ w : List (Test I), (∀ j ∈ w, Basic j) → p.1 + q.1 + w.length ≤ L →
    ⟪f p,word m.observe (f q) w⟫_ℂ = ⟪g p,word n.observe (g q) w⟫_ℂ

theorem Model.switch (m : Model t x f) (v w : K) (l : List (Test I)) :
    ⟪word m.observe v l,w⟫_ℂ = ⟪v,word m.observe w (l.reverse.map reverse)⟫_ℂ := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih =>
    rw [word,m.paired,ih,List.reverse_cons,List.map_append,List.map_singleton]
    have a (k : List (Test I)) :
        word m.observe w (k ++ [reverse j]) = word m.observe (m.observe (reverse j) w) k := by
      induction k with
      | nil => rfl
      | cons i k h => rw [List.cons_append,word,h,word]
    rw [a]

theorem Compares.swap (e : Compares L m n p q) : Compares L m n q p := by
  intro w b d
  have a : ∀ j ∈ w.reverse.map reverse, Basic j := by
    intro j h
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp h
    exact (b i (List.mem_reverse.mp v)).reverse
  have h := e _ a (by rw [List.length_map,List.length_reverse,add_comm p.1]; exact d)
  rw [← m.switch,← n.switch] at h
  rw [← inner_conj_symm,h,inner_conj_symm]

theorem Compares.extend {k : ℕ} (r : More k → I)
    (e : Compares L m n ⟨k,r ∘ up⟩ q) : Compares L m n ⟨k+1,r⟩ q := by
  intro w b d
  rw [← build (f := f) r,← build (f := g) r]
  apply sampled_creation m n
  intro a ha i
  rw [m.paired,n.paired]
  refine e (_ :: w) ?_ ?_
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact (basic_sample _ ha i).reverse
    exact b _ h
  simp only [List.length_cons] at d ⊢
  omega

theorem Compares.all_left (e : Compares L m n vac q) (p : Prep I) : Compares L m n p q := by
  obtain ⟨k,p⟩ := p
  induction k with
  | zero =>
    have a : p = vac.2 := funext fun i => i.1.elim0
    rw [a]
    exact e
  | succ k ih => exact Compares.extend p (ih _)

theorem Compares.low (e : Compares L m n vac vac) :
    ∀ p q : Prep I, p.1+q.1 ≤ L → ⟪f p,f q⟫_ℂ = ⟪g p,g q⟫_ℂ := by
  intro p q d
  exact ((e.all_left q).swap.all_left p) [] (by simp) d

theorem short_readings (e : ∀ w : List (Test I), (∀ j ∈ w, Basic j) → w.length ≤ L →
      response m.observe (f vac) w = response n.observe (g vac) w) :
    ∀ p q : Prep I, p.1+q.1 ≤ L → ⟪f p,f q⟫_ℂ = ⟪g p,g q⟫_ℂ := by
  apply Compares.low (m := m) (n := n)
  intro w b h
  exact e w b (by simpa only [vac,zero_add] using h)

theorem four_readings (e : ∀ w : List (Test I), (∀ j ∈ w, Basic j) → w.length ≤ 4 →
      response m.observe (f vac) w = response n.observe (g vac) w) :
    LowWords f g := short_readings e

end
end Theory.QuadraticWords
