import math.QuadraticComplete
import math.QuadraticFour

/-!
# A four-component separating experiment

Whenever any smooth pulse distinguishes the two models, four components
suffice. The component strengths are signed reciprocals, the phases are
1 or i, and a uniform positive separation persists for all sufficiently
short durations of the chosen experiment.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies Filter Topology CyclicDictionary
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  (m : Model t x f) (n : Model u x' g) {α : Act I}
  (h : Stationary α x) (k : Stationary α x')

theorem component_count (α : Act I) (d : ℕ) (w : List (Test I)) (b : ∀ j ∈ w, Basic j) :
    (experiment α d w).n = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨z,a,l,_,e,_⟩ := b j (List.mem_cons_self ..)
    change (experiment α d w).n + j.1.n = (j :: w).length
    rw [ih (fun i a => b i (List.mem_cons_of_mem _ a)),e]
    rfl

theorem four_separate (a : ¬ SameData m n h k) :
    ∃ w : List (Test I), (∀ j ∈ w, Basic j) ∧ w.length ≤ 4 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d in atTop,
        δ < dist (m.response h (experiment α d w)) (n.response k (experiment α d w)) := by
  have p : ¬ ∀ w : List (Test I), (∀ j ∈ w, Basic j) → w.length ≤ 4 →
      response m.observe (f vac) w = response n.observe (g vac) w := by
    intro b
    exact a ((source_iff_words m n h k).mpr (complete_low m n (four_readings b)))
  push Not at p
  obtain ⟨w,b,d,z⟩ := p
  have q := dist_pos.mpr z
  exact ⟨w,b,d,_,half_pos q,
    ((m.readings h w).dist (n.readings k w)).eventually (lt_mem_nhds (half_lt_self q))⟩

theorem four_criterion :
    SameData m n h k ↔ ∀ J : Pulse I, J.n ≤ 4 → m.response h J = n.response k J := by
  refine ⟨fun a J _ => a J,?_⟩
  intro b
  by_contra a
  obtain ⟨w,c,d,δ,z,e⟩ := four_separate m n h k a
  obtain ⟨l,u⟩ := e.exists
  rw [b _ ((component_count α l w c).trans_le d),dist_self] at u
  exact (not_lt.mpr z.le) u

theorem four_limit :
    SameData m n h k ↔ ∀ w : List (Test I), (∀ j ∈ w, Basic j) → w.length ≤ 4 →
      Tendsto (fun d => dist (m.response h (experiment α d w))
        (n.response k (experiment α d w))) atTop (𝓝 0) := by
  constructor
  · intro a w _ _
    simp only [show ∀ J, m.response h J = n.response k J from a,dist_self]
    exact tendsto_const_nhds
  intro p
  by_contra a
  obtain ⟨w,b,d,δ,z,e⟩ := four_separate m n h k a
  obtain ⟨l,u,v⟩ := (e.and ((p w b d).eventually (gt_mem_nhds z))).exists
  exact (lt_asymm u v)

end
end Theory.QuadraticWords
