import FromAxioms.ContractionLists

/-!
# Exact enumeration of perfect matchings
-/
namespace FromAxioms.Diagrams
noncomputable section

variable {F : Type*}

theorem scan_iff (next : List F → List (Diagram F)) (f : F) (p l : List F) (d : Diagram F) :
    d ∈ scan next f p l ↔ ∃ a g b r, l = a ++ g :: b ∧
      d = Line.mk f g (p++a) :: r ∧ r ∈ next ((p++a)++b) := by
  induction l generalizing p with
  | nil => simp [scan]
  | cons g l ih =>
    rw [scan,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨r,h,rfl⟩|⟨a,x,b,r,hl,hd,h⟩)
      · exact ⟨[],g,l,r,rfl,by simp,by simpa using h⟩
      · refine ⟨g::a,x,b,r,by simp [hl],?_,?_⟩
        · simpa using hd
        · simpa using h
    · rintro ⟨_|⟨y,a⟩,x,b,r,he,hd,h⟩
      · simp only [List.nil_append,List.cons.injEq] at he
        rcases he with ⟨rfl,rfl⟩
        exact Or.inl ⟨r,by simpa using h,by simpa using hd.symm⟩
      · simp only [List.cons_append,List.cons.injEq] at he
        rcases he with ⟨rfl,hl⟩
        exact Or.inr ⟨a,x,b,r,hl,by simpa using hd,by simpa using h⟩

theorem scan_nodup (next : List F → List (Diagram F)) (h : ∀ x, (next x).Nodup)
    (f : F) (p l : List F) : (scan next f p l).Nodup := by
  induction l generalizing p with
  | nil => simp [scan]
  | cons g l ih =>
    rw [scan,List.nodup_append]
    refine ⟨(h _).map List.cons_injective,ih _,?_⟩
    intro a ha b hb
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,x,v,s,_,rfl,_⟩ := (scan_iff _ _ _ _ _).mp hb
    intro he
    have hp := congrArg (fun e : Line F => e.skipped.length) (List.cons.inj he).1
    simp only [List.length_append,List.length_cons,List.length_nil] at hp
    omega

theorem unique_draw (n : ℕ) (x : List F) : (draw n x).Nodup := by
  induction n generalizing x with
  | zero => cases x <;> simp [draw]
  | succ n ih =>
    cases x with
    | nil => simp [draw]
    | cons f l => exact scan_nodup _ ih f [] l

/-- Each step pairs two actual positions and removes exactly those positions. -/
inductive Matches : List F → Diagram F → Prop
  | nil : Matches [] []
  | link (f g : F) (p l : List F) (d : Diagram F) (h : Matches (p++l) d) :
      Matches (f :: (p ++ g :: l)) (Line.mk f g p :: d)

theorem Matches.count {x : List F} {d : Diagram F} (h : Matches x d) :
    x.length = 2 * d.length := by
  induction h with
  | nil => rfl
  | link _ _ _ _ _ _ ih =>
    simp only [List.length_cons,List.length_append] at *
    omega


theorem valid (n : ℕ) (x : List F) (d : Diagram F) (h : d ∈ draw n x) :
    Matches x d := by
  induction n generalizing x d with
  | zero =>
    cases x with
    | nil => simp [draw] at h; subst d; exact .nil
    | cons => simp [draw] at h
  | succ n ih =>
    cases x with
    | nil => simp [draw] at h; subst d; exact .nil
    | cons f l =>
      rw [draw,scan_iff] at h
      obtain ⟨p,g,b,r,rfl,rfl,he⟩ := h
      exact .link _ _ _ _ _ (ih _ _ he)

theorem exhaustive {x : List F} {d : Diagram F} (h : Matches x d) (n : ℕ)
    (hn : x.length ≤ n) : d ∈ draw n x := by
  induction h generalizing n with
  | nil => cases n <;> simp [draw]
  | link f g p l d _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [draw,scan_iff]
      refine ⟨p,g,l,d,rfl,rfl,ih n ?_⟩
      simp only [List.length_cons,List.length_append] at *
      omega

theorem exact_matchings (x : List F) :
    (diagrams x).Nodup ∧ ∀ d, d ∈ diagrams x ↔ Matches x d :=
  ⟨unique_draw _ _,fun d => ⟨valid _ _ d,fun h => exhaustive h _ le_rfl⟩⟩


end
end FromAxioms.Diagrams
