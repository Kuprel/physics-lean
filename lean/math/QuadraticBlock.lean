import math.PairPrimaries

/-!
# Raising an orthonormal basis by two units of energy

After division by the predicted rates the raised basis remains
orthonormal. The prescribed single particle of higher charge is
orthogonal to its entire image.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis
open scoped InnerProductSpace
variable {n p : ℕ} [NeZero n]

structure Block (h : 2 ≤ n) (p : ℕ) where
  basis : OrthonormalBasis (Shell n p) ℂ (Level n p)
  fixed : p ≠ 2 → ∀ i ∈ marked n p, basis i = special n p
  diagonal : ∀ i, destroy h p (create n p (basis i)) =
    (rate h i.val : ℂ)^2 • basis i

variable {h : 2 ≤ n} (b : Block h p)

def raised (i : Shell n p) : Level n (p+2) :=
  (rate h i.val : ℂ)⁻¹ • create n p (b.basis i)

omit [NeZero n] in
theorem rate_ne (h : 2 ≤ n) (a : Counts n) : (rate h a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rate_pos h a).ne'

theorem raise_identity (i : Shell n p) :
    create n p (b.basis i) = (rate h i.val : ℂ) • raised b i :=
  (smul_inv_smul₀ (rate_ne h i.val) _).symm

theorem lower_identity (i : Shell n p) :
    destroy h p (raised b i) = (rate h i.val : ℂ) • b.basis i := by
  rw [raised,map_smul,b.diagonal,smul_smul,sq,inv_mul_cancel_left₀ (rate_ne _ _)]

theorem raised_orthonormal : Orthonormal ℂ (raised b) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  conv_lhs => lhs; rw [raised]
  rw [inner_smul_left,paired h,lower_identity,inner_smul_right,
    orthonormal_iff_ite.mp b.basis.orthonormal,map_inv₀,Complex.conj_ofReal]
  split
  next e => rw [e,mul_one,inv_mul_cancel₀ (rate_ne _ _)]
  next => rw [mul_zero,mul_zero]

theorem raised_special (ne : p+2 ≠ 2) (i : Shell n p) :
    ⟪raised b i,special n (p+2)⟫_ℂ = 0 := by
  rw [raised,inner_smul_left,special_orthogonal ne,mul_zero]

def assigned (h : 2 ≤ n) (p : ℕ) : Set (Shell n (p+2)) :=
  Set.range (advance (p := p) h) ∪ {a | a ∈ marked n (p+2) ∧ p+2 ≠ 2}

open scoped Classical in
def prescribe (a : Shell n (p+2)) : Level n (p+2) :=
  if e : a ∈ Set.range (advance (p := p) h) then raised b e.choose else special n (p+2)

theorem prescribed_raised (a : Shell n p) : prescribe b (advance h a) = raised b a := by
  have e : advance h a ∈ Set.range (advance (p := p) h) := ⟨_,rfl⟩
  rw [prescribe,dite_eq_left e,(advance_injective h) e.choose_spec]

theorem prescribed_special (a : Shell n (p+2)) (ha : a ∈ marked n (p+2)) (ne : p+2 ≠ 2) :
    prescribe b a = special n (p+2) := by
  rw [prescribe,dite_eq_right (by rw [has_parent,marked_empty h ha ne]; simp)]

theorem prescribed_orthonormal : Orthonormal ℂ ((assigned h p).domRestrict (prescribe b)) := by
  constructor
  · rintro ⟨a,ha⟩
    change ‖prescribe b a‖ = 1
    rcases ha with ⟨i,rfl⟩|⟨ha,ne⟩
    · rw [prescribed_raised]
      exact (raised_orthonormal b).1 i
    · rw [prescribed_special b a ha ne]
      exact marked_unit ha
  rintro ⟨a,ha⟩ ⟨c,hc⟩ e
  change ⟪prescribe b a,prescribe b c⟫_ℂ = 0
  have d : a ≠ c := fun w => e (Subtype.ext w)
  clear e
  rcases ha with ⟨i,rfl⟩|⟨ha,na⟩ <;> rcases hc with ⟨j,rfl⟩|⟨hc,nc⟩
  · rw [prescribed_raised,prescribed_raised]
    exact (raised_orthonormal b).2 fun eq => d (congrArg _ eq)
  · rw [prescribed_raised,prescribed_special b c hc nc,raised_special b nc]
  · rw [prescribed_raised,prescribed_special b a ha na,inner_eq_zero_symm,raised_special b na]
  · exact (d (congrArg Subtype.val (Subsingleton.elim (⟨a,ha⟩ : marked n (p+2)) ⟨c,hc⟩))).elim

end
end Theory.MatrixOscillator.PairMode
