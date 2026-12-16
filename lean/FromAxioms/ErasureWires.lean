import FromAxioms.ErasureOverlap

/-!
# Two erasure patterns on a finite register

A true bit denotes an erased position. A cut splits the word into
the erased and surviving symbols. A pair of cuts splits it into the
four possibilities. This gives the common register in the two-decoder
bound without fixing an order of the erased positions.
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]

abbrev Wires (Q : Type) (s : N → Bool) (b : Bool) := {i // s i = b} → Q
abbrev Part (Q : Type) (s t : N → Bool) (a b : Bool) := {i // s i = a ∧ t i = b} → Q

def cut (s : N → Bool) (b : Bool) (x : N → Q) : Wires Q s b := fun i => x i

def divide (s : N → Bool) (Q : Type) : (N → Q) ≃ Wires Q s true × Wires Q s false :=
  (Equiv.piEquivPiSubtypeProd (fun i => s i = true) (fun _ => Q)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr
      (Equiv.subtypeEquivRight (fun i => show (s i ≠ true) ↔ s i = false by simp))
      (Equiv.refl _)))

def refineCut (s t : N → Bool) (Q : Type) (b : Bool) :
    Wires Q s b ≃ Part Q s t b true × Part Q s t b false :=
  (divide (fun i : {i // s i = b} => t i) Q).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun i => s i = b) (fun i => t i = true)) (Equiv.refl _))
      (Equiv.arrowCongr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun i => s i = b) (fun i => t i = false)) (Equiv.refl _)))

def reverse (s t : N → Bool) (Q : Type) (b : Bool) :
    Wires Q t b ≃ Part Q s t true b × Part Q s t false b :=
  (refineCut t s Q b).trans (Equiv.prodCongr
    (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => and_comm) (Equiv.refl _))
    (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => and_comm) (Equiv.refl _)))

def four (s t : N → Bool) (Q G : Type) : (G × (N → Q)) ≃
    Part Q s t false false × (G × Part Q s t true true) ×
      Part Q s t true false × Part Q s t false true :=
  ((Equiv.prodCongr (Equiv.refl G) ((divide s Q).trans
    (Equiv.prodCongr (refineCut s t Q true) (refineCut s t Q false))))).trans
    ⟨fun ⟨g,⟨d,a⟩,b,c⟩ => (c,(g,d),a,b),fun ⟨c,⟨g,d⟩,a,b⟩ => (g,(d,a),b,c),
      fun _ => rfl,fun _ => rfl⟩

/-- A decoder for a given flag pattern. The auxiliary vector has norm
at most one. The zero vector permits declaring failure on a bad cut. -/
structure Read (K G Q : Type) [Fintype K] [Fintype G] [Fintype Q] [DecidableEq Q]
    (s : N → Bool) where
  I : Type
  [finite : Fintype I]
  U : Matrix (K × I) (Wires Q s false) ℂ
  iso : Uᴴ * U = 1
  β : G × Wires Q s true → I → ℂ
  small : (∑ d, ∑ i, Complex.normSq (β d i)) ≤ 1

attribute [instance] Read.finite


variable {s t : N → Bool} {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq B] [DecidableEq C]

def Read.aim (r : Read K G Q s) (x : G × (N → Q)) (k : K) :=
  target r.U r.β (x.1,cut s true x.2) (cut s false x.2) k

def Read.view (r : Read K G Q s) (e : Wires Q s true ≃ D × A)
    (f : Wires Q s false ≃ B × C) : View K (G × D) A B C r.I where
  U := r.U.submatrix id f.symm
  u := by
    ext a b
    have h := congrArg (fun M : Matrix (Wires Q s false) (Wires Q s false) ℂ =>
      M (f.symm a) (f.symm b)) r.iso
    simpa [Matrix.mul_apply,one_apply] using h
  β := fun d a => r.β (d.1,e.symm (d.2,a))
  bound := by
    simp only [Fintype.sum_prod_type]
    have h := r.small
    rw [Fintype.sum_prod_type] at h
    apply le_trans _ h
    apply le_of_eq
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp e.symm (fun w => ∑ i, Complex.normSq (r.β (g,w) i))

theorem Read.at_view (r : Read K G Q s) (e : Wires Q s true ≃ D × A)
    (f : Wires Q s false ≃ B × C) (x : G × (N → Q)) (k : K) :
    r.aim x k = (r.view e f).wave (x.1,(e (cut s true x.2)).1) (f (cut s false x.2)).2 k
      (e (cut s true x.2)).2 (f (cut s false x.2)).1 := by
  simp [Read.aim,Read.view,View.wave,target]


theorem pair (r : Read K G Q s) (u : Read K G Q t)
    (X : G × (N → Q) → K → ℂ) :
    mass X ≤ 2 * Fintype.card (Part Q s t false false) +
        3 * (gap X r.aim + gap X u.aim) := by
  let e := four s t Q G
  let v := r.view (refineCut s t Q true) (refineCut s t Q false)
  let w := u.view (reverse s t Q true) (reverse s t Q false)
  refine singleton e.symm v w X r.aim u.aim ?_ ?_
  · intro c d a b k
    have h (x : G × (N → Q)) :
        r.aim x k = v.wave (e x).2.1 (e x).1 k (e x).2.2.1 (e x).2.2.2 :=
      r.at_view _ _ _ _
    rw [h,e.apply_symm_apply]
  · intro c d a b k
    have h (x : G × (N → Q)) :
        u.aim x k = w.wave (e x).2.1 (e x).1 k (e x).2.2.2 (e x).2.2.1 :=
      u.at_view _ _ _ _
    rw [h,e.apply_symm_apply]


end
end FromAxioms.Erasure
