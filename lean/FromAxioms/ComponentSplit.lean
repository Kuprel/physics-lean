import FromAxioms.DiagramComponents

/-!
# Bijection of diagrams at fixed perturbative order

P can enforce any specified external labels and connectivity among
those insertions. It is evaluated only on the components that touch an
external leg. The vacuum sector has no such components.
-/
namespace FromAxioms.Diagrams.Components
noncomputable section
open scoped Classical

variable {C : Type*}

namespace Rules
open Finset.HasAntidiagonal PowerSeries

variable (R : Rules C) (P : Counts C → Prop)

def full (d : Counts C) := P (R.visible d)
def clean (d : Counts C) := R.visible d = d ∧ P d
def empty (d : Counts C) := R.bubbles d = d

theorem visible_id (d : Counts C) : R.visible (R.visible d) = R.visible d := by
  ext c
  by_cases h : R.external c <;> simp [visible,h]

theorem bubbles_id (d : Counts C) : R.bubbles (R.bubbles d) = R.bubbles d := by
  ext c
  by_cases h : R.external c <;> simp [bubbles,h]

theorem parts {a b : Counts C} (ha : R.visible a = a) (hb : R.bubbles b = b) :
    R.visible (a+b) = a ∧ R.bubbles (a+b) = b := by
  have hab : R.visible b = 0 := by
    rw [← hb]
    ext c
    by_cases h : R.external c <;> simp [visible,bubbles,h]
  have hba : R.bubbles a = 0 := by
    rw [← ha]
    ext c
    by_cases h : R.external c <;> simp [visible,bubbles,h]
  exact ⟨(Finsupp.filter_add.trans (congrArg₂ (· + ·) ha hab)).trans (add_zero _),
    (Finsupp.filter_add.trans (congrArg₂ (· + ·) hba hb)).trans (zero_add _)⟩

abbrev Split (n : ℕ) :=
  Σ k : ↥(antidiagonal n), R.At (R.clean P) k.val.1 × R.At R.empty k.val.2

theorem split_ext {n} {x y : R.Split P n}
    (ha : x.2.1.val = y.2.1.val) (hb : x.2.2.val = y.2.2.val) : x = y := by
  have he : x.1 = y.1 := by
    apply Subtype.ext
    apply Prod.ext
    · exact x.2.1.property.1.symm.trans ((congrArg R.order ha).trans y.2.1.property.1)
    · exact x.2.2.property.1.symm.trans ((congrArg R.order hb).trans y.2.2.property.1)
  rcases x with ⟨i,a,b⟩
  rcases y with ⟨j,c,d⟩
  change i = j at he
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

def separate (n : ℕ) : R.At (R.full P) n ≃ R.Split P n where
  toFun d :=
    ⟨⟨(R.order (R.visible d.val),R.order (R.bubbles d.val)),
        mem_antidiagonal.mpr ((R.order_split d.val).trans d.property.1)⟩,
      ⟨R.visible d.val,rfl,R.visible_id _,d.property.2⟩,
      ⟨R.bubbles d.val,rfl,R.bubbles_id _⟩⟩
  invFun s := by
    have ha := (R.parts s.2.1.property.2.1 s.2.2.property.2).1
    have hb := (R.parts s.2.1.property.2.1 s.2.2.property.2).2
    refine ⟨s.2.1.val+s.2.2.val,?_,?_⟩
    · rw [← R.order_split,ha,hb,s.2.1.property.1,s.2.2.property.1]
      exact mem_antidiagonal.mp s.1.property
    · rw [full,ha]
      exact s.2.1.property.2.2
  left_inv d := Subtype.ext (R.split _)
  right_inv s := R.split_ext P (R.parts s.2.1.property.2.1 s.2.2.property.2).1
    (R.parts s.2.1.property.2.1 s.2.2.property.2).2

end Rules


end
end FromAxioms.Diagrams.Components
