import Mathlib
import math.Irreducible

/-!
# Taylor subtraction on Hepp sector faces

For rational functions regular on the closed cube the exact remainder
after removing the constant term has one coordinate factor, with a
regular quotient even at the face. Iterate to the pole order. This
algebraic proof works at intersections of faces as well as on their
relative interiors.
-/
namespace Theory.FaceTaylor
open MeasureTheory
noncomputable section

variable {ι : Type} [DecidableEq ι]
abbrev Point (ι : Type) := ι → ℝ
abbrev Fn (ι : Type) := Point ι → ℝ

def cube (ι : Type) := Set.Icc (0 : Point ι) 1
def face (i : ι) (x : Point ι) : Point ι := fun j => if j = i then 0 else x j

theorem mem {x : Point ι} (hx : x ∈ cube ι) (i : ι) : face i x ∈ cube ι := by
  constructor <;> intro j <;> simp only [Pi.zero_apply,Pi.one_apply,face] <;>
    split <;> first | exact hx.1 j | exact hx.2 j | norm_num

inductive Regular : Fn ι → Prop where
  | const (c : ℝ) : Regular (fun _ => c)
  | coord (i : ι) : Regular (fun x => x i)
  | add {f g : Fn ι} : Regular f → Regular g → Regular (fun x => f x + g x)
  | mul {f g : Fn ι} : Regular f → Regular g → Regular (fun x => f x * g x)
  | inv {f : Fn ι} : Regular f → (∀ x ∈ cube ι, f x ≠ 0) → Regular (fun x => (f x)⁻¹)

namespace Regular
omit [DecidableEq ι]
variable {f g : Fn ι}

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add ((Regular.const (-1)).mul hg)

theorem div (hf : Regular f) (hg : Regular g) (h : ∀ x ∈ cube ι, g x ≠ 0) :
    Regular (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem pow (hf : Regular f) (n : ℕ) : Regular (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (const (ι := ι) 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {J : Type} (s : Finset J) {F : J → Fn ι} (hf : ∀ j ∈ s, Regular (F j)) :
    Regular (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (ι := ι) 0)
  | @insert j s h ih =>
    rw [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert h]
    exact hf.1.add (ih hf.2)

theorem prod {J : Type} (s : Finset J) {F : J → Fn ι} (hf : ∀ j ∈ s, Regular (F j)) :
    Regular (fun x => ∏ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (ι := ι) 1)
  | @insert j s h ih =>
    rw [Finset.forall_mem_insert] at hf
    simp only [Finset.prod_insert h]
    exact hf.1.mul (ih hf.2)

theorem continuous (hf : Regular f) : ContinuousOn f (cube ι) := by
  induction hf with
  | const => exact continuousOn_const
  | coord i => exact (continuous_apply i).continuousOn
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | inv _ h u => exact u.inv₀ h

theorem finite [Fintype ι] (hf : Regular f) : IntegrableOn f (cube ι) :=
  hf.continuous.integrableOn_compact isCompact_Icc

theorem factor [DecidableEq ι] (i : ι) (hf : Regular f) :
    Regular (fun x => f (face i x)) ∧
    ∃ q : Fn ι, Regular q ∧ ∀ x ∈ cube ι, f x = f (face i x) + x i * q x := by
  induction hf with
  | const c => exact ⟨const c,_,const 0,by simp⟩
  | coord j =>
    by_cases h : j = i
    · subst j
      simp only [face,ite_true]
      exact ⟨const 0,_,const 1,by simp⟩
    · simp only [face,ite_eq_right h]
      exact ⟨coord j,_,const 0,by simp⟩
  | add _ _ u v =>
    obtain ⟨a,p,hp,ep⟩ := u
    obtain ⟨b,q,hq,eq⟩ := v
    exact ⟨a.add b,_,hp.add hq,fun x hx => by dsimp; rw [ep x hx,eq x hx]; ring⟩
  | @mul f g hf hg u v =>
    obtain ⟨a,p,hp,ep⟩ := u
    obtain ⟨b,q,hq,eq⟩ := v
    refine ⟨a.mul b,_,(hp.mul hg).add (a.mul hq),fun x hx => ?_⟩
    dsimp
    rw [ep x hx,eq x hx]
    ring
  | @inv f hf h u =>
    obtain ⟨a,p,hp,ep⟩ := u
    have ha : ∀ x ∈ cube ι, f (face i x) ≠ 0 := fun x hx => h _ (mem hx i)
    refine ⟨a.inv ha,_,((const (-1)).mul hp).div (hf.mul a)
      (fun x hx => mul_ne_zero (h x hx) (ha x hx)),fun x hx => ?_⟩
    have hn := h x hx
    have he := ha x hx
    field_simp
    linarith [ep x hx]

end Regular

/-- Exact Taylor remainder on the i face. The polynomial coefficients
are independent of the normal coordinate. The regularity of the quotient
ensures the remainder vanishes to order n. -/
def Taylor (i : ι) (n : ℕ) (f q : Fn ι) : Prop :=
  ∃ c : ℕ → Fn ι, ∀ x ∈ cube ι,
    f x = (∑ k ∈ Finset.range n, x i ^ k * c k (face i x)) + x i ^ n * q x

theorem subtract (i : ι) (n : ℕ) {f : Fn ι} (h : Regular f) :
    ∃ q, Regular q ∧ Taylor i n f q := by
  induction n with
  | zero => exact ⟨f,h,fun _ _ => 0,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,c,hc⟩ := ih
    obtain ⟨_,q,hq,eq⟩ := hg.factor i
    refine ⟨q,hq,fun k => if k = n then g else c k,fun x hx => ?_⟩
    dsimp only
    rw [Finset.sum_range_succ,ite_eq_left rfl,hc x hx,eq x hx]
    have e : (∑ k ∈ Finset.range n, x i ^ k *
        (if k = n then g else c k) (face i x)) =
        ∑ k ∈ Finset.range n, x i ^ k * c k (face i x) := by
      exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_range.mp hk).ne]
    rw [e]
    ring

/-- Each step removes the Taylor jet and cancels the corresponding
inverse power. The other scale variables are held fixed. -/
inductive Forest (poles : ι → ℕ) : List ι → Fn ι → Fn ι → Prop where
  | empty (f) : Forest poles [] f f
  | next {i is f g q} (step : Taylor i (poles i) f g) (reg : Regular g)
      (rest : Forest poles is g q) : Forest poles (i::is) f q

theorem iterate (poles : ι → ℕ) (is : List ι) {f : Fn ι} (hf : Regular f) :
    ∃ q, Regular q ∧ Forest poles is f q := by
  induction is generalizing f with
  | nil => exact ⟨f,hf,.empty f⟩
  | cons i is ih =>
    obtain ⟨g,hg,e⟩ := subtract i (poles i) hf
    obtain ⟨q,hq,r⟩ := ih hg
    exact ⟨q,hq,.next e hg r⟩


end
end Theory.FaceTaylor
