import FromAxioms.GradedOrdering

/-!
# Separating two sets of contracted slots

A stable partition contributes a fermionic shuffle sign. Moving two
matched endpoints through the partition leaves exactly the two signs
computed by Wick expansion within the separate subwords.
-/
namespace FromAxioms.Diagrams
noncomputable section

variable {F : Type*}
variable (odd keep : F → Bool)

def shuffle : List F → ℂ
  | [] => 1
  | f::l => (if keep f then 1 else jump odd f (l.filter keep)) * shuffle l

theorem swap_symm (f g : F) : swap odd f g = swap odd g f := by
  simp [swap,Bool.and_comm]

theorem jump_append (f : F) (p l : List F) :
    jump odd f (p++l) = jump odd f p * jump odd f l := by simp [jump]

theorem jump_square (f : F) (l : List F) : jump odd f l * jump odd f l = 1 := by
  rw [jump_sign,← mul_pow]
  simp

theorem jump_split (f : F) (l : List F) :
    jump odd f l = jump odd f (l.filter keep) * jump odd f (l.filter (!keep ·)) := by
  induction l with
  | nil => simp [jump]
  | cons g l ih =>
    change swap odd f g * jump odd f l = _
    rw [ih]
    cases h : keep g <;> simp [h,jump] <;> ring

theorem keep_insert (g : F) (hg : keep g = true) (p l : List F) :
    shuffle odd keep (p++g::l) =
      jump odd g (p.filter (!keep ·)) * shuffle odd keep (p++l) := by
  induction p with
  | nil => simp [shuffle,hg,jump]
  | cons f p ih =>
    cases h : keep f
    · simp only [List.cons_append,shuffle,h,Bool.false_eq_true,↓reduceIte,ih,
        List.filter_append,List.filter_cons_of_pos hg,Bool.not_false,List.filter_cons_of_pos,
        jump_append]
      simp only [jump,List.map_cons,List.prod_cons,swap_symm odd f g]
      ring
    · simp [shuffle,h,ih]

theorem drop_insert (g : F) (hg : keep g = false) (p l : List F) :
    shuffle odd keep (p++g::l) =
      jump odd g (l.filter keep) * shuffle odd keep (p++l) := by
  induction p with
  | nil => simp [shuffle,hg]
  | cons f p ih =>
    cases h : keep f <;> simp [shuffle,ih,h,hg]
    ring


theorem shuffle_step (f g : F) (p l : List F) (h : keep f = keep g) (ho : odd f = odd g) :
    jump odd f p * shuffle odd keep (p++l) =
      shuffle odd keep (f::(p++g::l)) *
        (if keep f then jump odd f (p.filter keep) else jump odd f (p.filter (!keep ·))) := by
  have he : jump odd g = jump odd f := by
    have hs : swap odd g = swap odd f := by funext a; simp [swap,ho]
    funext u
    simp [jump,hs]
  rw [shuffle,jump_split odd keep f p]
  cases hg : keep g
  · rw [drop_insert odd keep g hg,he]
    simp only [h,hg,Bool.false_eq_true,↓reduceIte,List.filter_append,
      List.filter_cons_of_neg (by simp [hg] : ¬keep g = true),jump_append]
    linear_combination -(jump odd f (p.filter keep)*jump odd f (p.filter (!keep ·)) *
      shuffle odd keep (p++l))*jump_square odd f (l.filter keep)
  · rw [keep_insert odd keep g hg,he]
    simp only [h,hg,↓reduceIte]
    ring


def restrict : Diagram F → Diagram F
  | [] => []
  | e :: d =>
    if keep e.first then Line.mk e.first e.last (e.skipped.filter keep) :: restrict d
    else restrict d

theorem restrict_matching {x : List F} {d : Diagram F} (h : Matches x d)
    (hc : ∀ e ∈ d, keep e.first = keep e.last) :
    Matches (x.filter keep) (restrict keep d) := by
  induction h with
  | nil => exact .nil
  | link f g p l d hd ih =>
    have he : keep f = keep g := hc _ (List.mem_cons_self ..)
    have hi := ih (fun e hh => hc e (List.mem_cons_of_mem _ hh))
    rw [List.filter_append] at hi
    cases hg : keep g
    · simpa [restrict,he,hg] using hi
    · simpa [restrict,he,hg] using
        Matches.link f g (p.filter keep) (l.filter keep) (restrict keep d) hi

theorem factor_matching (c : F → F → ℂ) {x : List F} {d : Diagram F} (h : Matches x d)
    (hc : ∀ e ∈ d, keep e.first = keep e.last) (ho : ∀ e ∈ d, odd e.first = odd e.last) :
    weight odd c d = shuffle odd keep x *
      weight odd c (restrict keep d) * weight odd c (restrict (!keep ·) d) := by
  induction h with
  | nil => simp [weight,restrict,shuffle]
  | link f g p l d _ ih =>
    have he := shuffle_step odd keep f g p l (hc _ (List.mem_cons_self ..))
      (ho _ (List.mem_cons_self ..))
    have hi := ih (fun e hh => hc e (List.mem_cons_of_mem _ hh))
      (fun e hh => ho e (List.mem_cons_of_mem _ hh))
    change jump odd f p * c f g * weight odd c d = _
    rw [hi]
    cases hk : keep f <;> simp [restrict,hk] at he ⊢
    all_goals
      rw [show ∀ e : Line F, ∀ a : Diagram F, weight odd c (e::a) =
          jump odd e.first e.skipped * c e.first e.last * weight odd c a from fun _ _ => rfl]
      dsimp only
      linear_combination (c f g * weight odd c (restrict keep d) *
        weight odd c (restrict (!keep ·) d)) * he


end
end FromAxioms.Diagrams
