import math.D3Selection
import math.D3Rotation
import math.OccupationEmbedding

/-!
# Wave functions on any number of spherical giants

Use the Hilbert sum over brane number. The norm in each summand is
the integrated product norm. A predicate on individual charges
allows comparison of different physical choices. For positive
charges the constant one-brane wave plays no role as an excitation.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open DiagonalEnergy BosonLevels
open scoped ComplexConjugate InnerProductSpace Classical

variable {N : ℕ}

abbrev Band (P : Slot N → Prop) (m : ℕ) := {p : Profile N m // Meets P p}
abbrev Index (P : Slot N → Prop) := Σ m : ℕ, Band P m
abbrev States (P : Slot N → Prop) := Space (Index P)
abbrev Wave := (m : ℕ) → Config m → ℂ

variable {P : Slot N → Prop}

def row (v : Index P → ℂ) (m : ℕ) (p : Profile N m) :=
  if h : Meets P p then v ⟨m,p,h⟩ else 0

def realize (v : Index P → ℂ) : Wave := fun m => symmetrize (row v m)

theorem row_hit (v : Index P → ℂ) (m : ℕ) (p : Band P m) :
    row v m p.val = v ⟨m,p⟩ := by
  rw [row,dite_eq_left p.property]

theorem selected (v : Index P → ℂ) (m : ℕ) : Selected P (realize v m) := by
  refine ⟨regular_synthesis _,symmetric _,(selection _ _).mpr ?_⟩
  intro p h
  exact of_not_not fun e => h (dite_eq_right e)

theorem realize_injective : Function.Injective (realize (P := P)) := by
  intro v w e
  funext ⟨m,p⟩
  rw [← row_hit v m p,← row_hit w m p]
  exact congrFun (unique_coeffs (congrFun e m)) p.val

theorem realize_range (P : Slot N → Prop) (f : Wave) :
    (∀ m, Selected P (f m)) ↔ ∃ v : Index P → ℂ, realize v = f := by
  constructor
  · intro h
    choose a ha using fun m => ((selected_basis P _).mp (h m)).exists
    let v : Index P → ℂ := fun i => a i.1 i.2.val
    refine ⟨v,funext fun m => ?_⟩
    refine Eq.trans (congrArg symmetrize ?_) (ha m).1
    funext p
    by_cases d : Meets P p
    · exact row_hit v m ⟨p,d⟩
    rw [row,dite_eq_right d]
    exact (of_not_not fun e => d ((ha m).2 p e)).symm
  rintro ⟨v,rfl⟩
  exact selected v

theorem row_gram (v w : Index P → ℂ) (m : ℕ) :
    productGram N (realize v m) (realize w m) =
      ∑ p : Band P m, conj (v ⟨m,p⟩) * w ⟨m,p⟩ := by
  rw [realize,realize,norm_sum]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro p h
    have d : ¬ Meets P p := fun e => h ⟨⟨p,e⟩,rfl⟩
    simp [row,d]
  intro p
  rw [row_hit,row_hit]

def mass (N : ℕ) (f : Wave) (m : ℕ) := (productGram N (f m) (f m)).re

theorem row_mass (v : Index P → ℂ) (m : ℕ) :
    mass N (realize v) m = ∑' p : Band P m, ‖v ⟨m,p⟩‖^2 := by
  rw [mass,row_gram,Complex.re_sum,tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def Normalizable (P : Slot N → Prop) (f : Wave) :=
  (∀ m, Selected P (f m)) ∧ Summable (mass N f)

def wave (v : States P) : Wave := realize (P := P) v

theorem summable (v : Index P → ℂ) :
    Memℓp v 2 ↔ Summable (mass N (realize v)) := by
  rw [FockSlices.square,summable_sigma_of_nonneg (fun i => sq_nonneg ‖v i‖)]
  rw [show mass N (realize v) = _ from funext (row_mass v)]
  exact and_iff_right (fun _ => (hasSum_fintype _).summable)

theorem hilbert (P : Slot N → Prop) (f : Wave) :
    Normalizable P f ↔ ∃! v : States P, wave v = f := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨v,rfl⟩ := (realize_range P f).mp h
    exact ⟨⟨v,(summable v).mpr k⟩,rfl,fun _ e => lp.ext (realize_injective e)⟩
  rintro ⟨v,rfl,_⟩
  exact ⟨selected (P := P) v,(summable (P := P) v).mp (lp.memℓp v)⟩

theorem physical_inner (v w : States P) :
    HasSum (fun m => productGram N (wave v m) (wave w m)) ⟪v,w⟫_ℂ := by
  apply (lp.hasSum_inner v w).sigma
  intro m
  rw [wave,wave,row_gram]
  simp only [RCLike.inner_apply']
  exact hasSum_fintype _

end
end Theory.Giant
