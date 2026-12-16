import FromAxioms.GradedContraction

/-!
# Enumerating labeled Wick diagrams

A line records both endpoints and the intervening fields, so that
repeated labels still give separate contractions. A matching is read in
the order in which the leftmost remaining field is paired.
-/
namespace FromAxioms.Diagrams
noncomputable section

variable {F : Type*}

structure Line (F : Type*) where
  first : F
  last : F
  skipped : List F

abbrev Diagram (F : Type*) := List (Line F)

def scan (next : List F → List (Diagram F)) (f : F) (p : List F) : List F → List (Diagram F)
  | [] => []
  | g::l => ((next (p++l)).map (Line.mk f g p :: ·)) ++ scan next f (p++[g]) l

def draw : ℕ → List F → List (Diagram F)
  | 0, [] => [[]]
  | 0, _::_ => []
  | _+1, [] => [[]]
  | n+1, f::l => scan (draw n) f [] l

def diagrams (x : List F) := draw x.length x

def weight (odd : F → Bool) (c : F → F → ℂ) (d : Diagram F) :=
  (d.map (fun e => jump odd e.first e.skipped * c e.first e.last)).prod

def total (odd : F → Bool) (c : F → F → ℂ) (ds : List (Diagram F)) := (ds.map (weight odd c)).sum

theorem scan_sum (odd : F → Bool) (c : F → F → ℂ) (next : List F → List (Diagram F))
    (f : F) (p l : List F) :
    total odd c (scan next f p l) =
      contract odd c (fun x => total odd c (next x)) f p l := by
  induction l generalizing p with
  | nil => rfl
  | cons g l ih =>
    rw [scan,contract,← ih]
    have he : ∀ d, weight odd c (Line.mk f g p :: d) =
        (jump odd f p * c f g) * weight odd c d := fun d => rfl
    simp only [total,List.map_append,List.sum_append,List.map_map,Function.comp_def,he,
      List.sum_map_mul_left]

theorem scan_replace (odd : F → Bool) (c : F → F → ℂ) (V W : List F → ℂ)
    (f : F) (p l : List F) (h : ∀ s : List F, s.length < p.length + l.length → V s = W s) :
    contract odd c V f p l = contract odd c W f p l := by
  induction l generalizing p with
  | nil => rfl
  | cons g l ih =>
    rw [contract,contract,h (p++l) (by simp),ih (p++[g])]
    simpa [add_assoc,add_comm,add_left_comm] using h

variable {A : Type*} [Ring A] [Algebra ℂ A] (D : Free F A)

theorem draw_sum (n : ℕ) (x : List F) (hx : x.length ≤ n) :
    total D.odd D.c (draw n x) = D.expect x := by
  induction n generalizing x with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)]
    simp [total,draw,weight,Free.expect,Free.word,D.unit]
  | succ n ih =>
    cases x with
    | nil => simp [total,draw,weight,Free.expect,Free.word,D.unit]
    | cons f l =>
      rw [draw,scan_sum,D.recurrence]
      apply scan_replace
      intro s hs
      simp only [List.length_nil,zero_add,List.length_cons] at *
      exact ih s (by omega)

theorem wick (x : List F) : D.expect x = total D.odd D.c (diagrams x) :=
  (draw_sum D _ _ le_rfl).symm


end
end FromAxioms.Diagrams
