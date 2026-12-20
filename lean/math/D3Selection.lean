import math.D3Symmetric

/-!
# Testing the individual charges of a symmetric state

Test the first argument against a Fourier harmonic and leave all
other arguments free. Symmetry makes this a test of every argument.
The result identifies exactly the permitted occupation lists.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Pattern Equiv

variable {N m : ℕ}

def Spectrum (P : Slot N → Prop) : {m : ℕ} → (Config m → ℂ) → Prop
  | 0, _ => True
  | m+1, f => ∀ (j : Slot N), ¬ P j → ∀ x : Config m,
      fourier (fun z => f (Fin.cons z x)) j.val = 0

def Meets (P : Slot N → Prop) (p : Profile N m) := ∀ j, 0 < p j → P j

def Selected (P : Slot N → Prop) (f : Config m → ℂ) :=
  Regular N f ∧ Symmetric f ∧ Spectrum P f

theorem read_first (p : Coeff N (m+1)) (j : Slot N) (x : Config m) :
    fourier (fun z => synthesis p (Fin.cons z x)) j.val =
      synthesis (fun a => p (Fin.cons j a)) x * factor j := by
  simp_rw [split,frame,extract]

theorem zero_row (p : Coeff N (m+1)) (j : Slot N) :
    (∀ x : Config m, fourier (fun z => synthesis p (Fin.cons z x)) j.val = 0) ↔
    ∀ a : ListOf N m, p (Fin.cons j a) = 0 := by
  simp only [read_first,mul_eq_zero,or_iff_left (factor_ne j)]
  refine ⟨fun e => ?_,fun e x => by simp [synthesis,e]⟩
  have h : synthesis (fun a : ListOf N m => p (Fin.cons j a)) = synthesis (0 : Coeff N m) := by
    funext x
    rw [e]
    simp [synthesis]
  exact congrFun (faithful h)

theorem can_lead {p : Profile N (m+1)} {j : Slot N} (h : 0 < p j) :
    ∃ a : ListOf N m, profile (Fin.cons j a) = p := by
  obtain ⟨b,rfl⟩ := onto p
  obtain ⟨i,e⟩ := (occupied b j).mp h
  let c := b ∘ swap 0 i
  have d : c 0 = j := by simp [c,e]
  refine ⟨Fin.tail c,?_⟩
  rw [← d,Fin.cons_self_tail]
  exact permute _ _

theorem selection (P : Slot N → Prop) (b : Profile N m → ℂ) :
    Spectrum P (symmetrize b) ↔ ∀ p, b p ≠ 0 → Meets P p := by
  cases m with
  | zero =>
    refine ⟨fun _ p _ j h => ?_,fun _ => trivial⟩
    obtain ⟨a,rfl⟩ := onto p
    obtain ⟨i,_⟩ := (occupied _ _).mp h
    exact Fin.elim0 i
  | succ m =>
    rw [symmetrize,Spectrum]
    constructor
    · intro h p hp j hj
      by_contra d
      obtain ⟨a,ha⟩ := can_lead hj
      have z := (zero_row (spread b) j).mp (h j d) a
      rw [spread,ha] at z
      exact hp ((div_eq_zero_iff.mp z).resolve_right (divisor_ne _))
    intro h j d
    apply (zero_row _ _).mpr
    intro a
    have n : b (profile (Fin.cons j a)) = 0 := by
      by_contra e
      exact d (h _ e j ((occupied _ _).mpr ⟨0,Fin.cons_zero _ _⟩))
    rw [spread,n,zero_div]

theorem selected_basis (P : Slot N → Prop) (f : Config m → ℂ) :
    Selected P f ↔ ∃! b : Profile N m → ℂ,
      symmetrize b = f ∧ ∀ p, b p ≠ 0 → Meets P p := by
  constructor
  · rintro ⟨r,s,h⟩
    obtain ⟨b,rfl,u⟩ := (symmetric_basis N f).mp ⟨r,s⟩
    exact ⟨b,⟨rfl,(selection P b).mp h⟩,fun c e => u c e.1⟩
  rintro ⟨b,⟨rfl,h⟩,_⟩
  exact ⟨regular_synthesis _,symmetric b,(selection _ _).mpr h⟩

end
end Theory.Giant
