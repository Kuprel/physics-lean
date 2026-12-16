import FromAxioms.GramCompletion

/-!
# Vacuum reconstruction on finite sequences of real test functions

W [f₁,…,fₙ] denotes a tempered n-point function evaluated on a tensor
product of real test functions. The algebraic reconstruction needs only
positivity on complex linear combinations of words and normalization.
The topology and spacetime action enter separately. Fields on this
common dense domain are not assumed to be bounded operators.
-/
namespace FromAxioms.WightmanDomain
noncomputable section
open GramCompletion
open scoped ComplexConjugate InnerProductSpace

abbrev Words (T : Type*) := List T →₀ ℂ
variable {T : Type*}

def ket (x : List T) : Words T := Finsupp.single x 1

def form (W : List T → ℂ) : Words T →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (Words T) :=
  Finsupp.lsum ℂ fun x => {
    toFun := fun c => conj c • Finsupp.linearCombination ℂ (fun y => W (x.reverse ++ y))
    map_add' := by intros; rw [map_add,add_smul]
    map_smul' := by intros; rw [smul_eq_mul,map_mul,smul_smul] }

theorem entry (W : List T → ℂ) (x y : List T) (a b : ℂ) :
    form W (Finsupp.single x a) (Finsupp.single y b) =
      conj a * (b * W (x.reverse ++ y)) := by
  simp [form,Finsupp.lsum_single,Finsupp.linearCombination_single]

structure Moments (T : Type*) where
  W : List T → ℂ
  unit : W [] = 1
  positive : ∀ v, 0 ≤ (form W v v).re ∧ (form W v v).im = 0

namespace Moments
variable (w : Moments T)

/-- Positivity gives Hermiticity by polarization, including for null words. -/
theorem hermitian (u v : Words T) : conj (form w.W v u) = form w.W u v := by
  have h := (w.positive (u+v)).2
  have g := (w.positive (u+Complex.I • v)).2
  simp only [map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,
    smul_eq_mul,Complex.conj_I,Complex.add_im,Complex.mul_im,Complex.neg_re,
    Complex.neg_im,Complex.I_re,Complex.I_im,Complex.mul_re,Complex.add_re,RingHom.id_apply] at h g
  apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im] <;>
    linarith [(w.positive u).2,(w.positive v).2]

@[instance_reducible] def core : PreInnerProductSpace.Core ℂ (Words T) where
  inner := fun x y => form w.W x y
  conj_inner_symm := w.hermitian
  re_inner_nonneg := fun x => (w.positive x).1
  add_left := fun x y z => by rw [map_add,LinearMap.add_apply]
  smul_left := fun x y r => by rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]

def representation := build w.core

end Moments

def prepend (f : T) : Module.End ℂ (Words T) :=
  Finsupp.linearCombination ℂ fun x => ket (f :: x)

theorem single (x : List T) (a : ℂ) :
    Finsupp.single x a = a • ket x := by simp [ket]

theorem prepend_ket (f : T) (x : List T) : prepend f (ket x) = ket (f :: x) := by
  simp [prepend,ket,Finsupp.linearCombination_single]

theorem induction {P : Words T → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : ℂ) x, P x → P (a • x)) (word : ∀ x, P (ket x)) (v : Words T) : P v := by
  induction v using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single x a => rw [single]; exact smul _ _ (word x)

variable {w : Moments T} (M : Model w.core)

theorem gram (u v : Words T) : ⟪M.j u, M.j v⟫_ℂ = form w.W u v := M.gram u v

theorem correlation (x y : List T) : ⟪M.j (ket x), M.j (ket y)⟫_ℂ = w.W (x.reverse ++ y) := by
  rw [gram, ket, ket, entry]
  simp

theorem symmetric (f : T) (u v : Words T) :
    ⟪M.j (prepend f u), M.j v⟫_ℂ = ⟪M.j u, M.j (prepend f v)⟫_ℂ := by
  induction u using WightmanDomain.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,inner_add_left,hx,hy]
  | smul a x h => simp only [map_smul,inner_smul_left,h]
  | word x =>
    induction v using WightmanDomain.induction with
    | zero => simp
    | add u v hu hv => simp only [map_add,inner_add_right,hu,hv]
    | smul a v h => simp only [map_smul,inner_smul_right,h]
    | word y => simp only [prepend_ket,correlation,List.reverse_cons,List.append_assoc,
        List.singleton_append]


/-- Null vectors are stable under left insertion, with no bound on the field. -/
theorem respects (f : T) {u v : Words T} (h : M.j u = M.j v) :
    M.j (prepend f u) = M.j (prepend f v) := by
  apply sub_eq_zero.mp
  apply total M
  intro x
  rw [inner_sub_right,← symmetric,← symmetric,h,sub_self]

abbrev domain := LinearMap.range M.j

theorem dense : Dense (domain M : Set M.F) := M.dense

def vector := M.j.rangeRestrict
def Ω := vector M (ket [])

theorem normalized : ⟪(Ω M).val,(Ω M).val⟫_ℂ = 1 := by
  change ⟪M.j (ket []),M.j (ket [])⟫_ℂ = 1
  rw [correlation]
  exact w.unit

theorem onto (x : domain M) : ∃ v, vector M v = x := by
  obtain ⟨y,hy⟩ := x.property
  exact ⟨y,Subtype.ext hy⟩

private def representative : domain M →ₗ[ℂ] Words T :=
  (M.j.rangeRestrict.exists_rightInverse_of_surjective M.j.range_rangeRestrict).choose

def field (f : T) : Module.End ℂ (domain M) :=
  (vector M).comp ((prepend f).comp (representative M))

theorem field_vector (f : T) (v : Words T) :
    field M f (vector M v) = vector M (prepend f v) := by
  have h : (vector M).comp (representative M) = LinearMap.id :=
    (M.j.rangeRestrict.exists_rightInverse_of_surjective M.j.range_rangeRestrict).choose_spec
  exact Subtype.ext (respects M f (congrArg Subtype.val (LinearMap.congr_fun h (vector M v))))

theorem symmetric_on_domain (f : T) (x y : domain M) :
    ⟪(field M f x).val,y.val⟫_ℂ = ⟪x.val,(field M f y).val⟫_ℂ := by
  obtain ⟨u,rfl⟩ := onto M x
  obtain ⟨v,rfl⟩ := onto M y
  rw [field_vector,field_vector]
  exact symmetric M f u v

theorem words (x : List T) : x.foldr (fun f v => field M f v) (Ω M) = vector M (ket x) := by
  induction x with
  | nil => rfl
  | cons f x ih => rw [List.foldr_cons,ih,field_vector,prepend_ket]

theorem vacuum_value (x : List T) :
    ⟪(Ω M).val,(x.foldr (fun f v => field M f v) (Ω M)).val⟫_ℂ = w.W x := by
  rw [words]
  exact correlation M [] x

theorem word_ext {x y : M.F}
    (h : ∀ l, ⟪M.j (ket l),x⟫_ℂ = ⟪M.j (ket l),y⟫_ℂ) : x = y := by
  apply sub_eq_zero.mp
  apply total M
  intro u
  induction u using WightmanDomain.induction with
  | zero => simp
  | add x y hx hy => rw [map_add,inner_add_left,hx,hy,add_zero]
  | smul a x hx => rw [map_smul,inner_smul_left,hx,mul_zero]
  | word x => rw [inner_sub_right,h x,sub_self]

theorem on_words {A B : Module.End ℂ (domain M)}
    (h : ∀ x, A (vector M (ket x)) = B (vector M (ket x))) : A = B := by
  ext u
  obtain ⟨v,rfl⟩ := onto M u
  induction v using WightmanDomain.induction with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | smul a x hx => simp [hx]
  | word x => rw [h x]

/-- Locality of Wightman functions in adjacent slots gives locality as
an operator identity on the whole common invariant domain. -/
theorem local_commutation (f g : T)
    (h : ∀ l r, w.W (l ++ f :: g :: r) = w.W (l ++ g :: f :: r)) :
    Commute (field M f) (field M g) := by
  apply on_words
  intro x
  simp only [Module.End.mul_apply,field_vector,prepend_ket]
  apply Subtype.ext
  apply word_ext M
  intro l
  exact (correlation M l _).trans ((h _ _).trans (correlation M l _).symm)


theorem uniqueness (N : Model w.core) :
    ∃! U : M.F ≃ₗᵢ[ℂ] N.F, (∀ x, U (M.j x) = N.j x) ∧
      U (Ω M).val = (Ω N).val ∧
      ∀ f v, U (field M f (vector M v)).val = (field N f (vector N v)).val := by
  obtain ⟨A,ha⟩ := CyclicIsometry.extension M.j N.j (total M)
    (fun x y => (M.gram x y).trans (N.gram x y).symm)
  obtain ⟨B,hb⟩ := CyclicIsometry.extension N.j M.j (total N)
    (fun x y => (N.gram x y).trans (M.gram x y).symm)
  have sur : Function.Surjective A := by
    intro y
    refine ⟨B y, ?_⟩
    exact CyclicIsometry.determine (total N) (A := A.comp B) (B := LinearIsometry.id)
      (fun x => by change A (B (N.j x)) = N.j x; rw [hb,ha]) y
  refine ⟨LinearIsometryEquiv.ofSurjective A sur, ⟨ha,ha _,?_⟩,?_⟩
  · intro f v
    rw [field_vector,field_vector]
    exact ha _
  · intro U h
    ext x
    exact CyclicIsometry.determine (total M) (A := U.toLinearIsometry) (B := A)
      (fun v => (h.1 v).trans (ha v).symm) x

section RealTests
variable [AddCommGroup T] [Module ℝ T]

/-- Separate real linearity on the real Schwartz tests. -/
structure Multilinear (w : Moments T) : Prop where
  add : ∀ l r f g, w.W (l ++ (f+g) :: r) = w.W (l ++ f :: r) + w.W (l ++ g :: r)
  smul : ∀ l r (a : ℝ) f, w.W (l ++ (a • f) :: r) = a • w.W (l ++ f :: r)

def scalar (h : Multilinear w) : T →ₗ[ℝ] Module.End ℂ (domain M) where
  toFun := field M
  map_add' f g := by
    apply on_words
    intro x
    simp only [LinearMap.add_apply,field_vector,prepend_ket]
    apply Subtype.ext
    apply word_ext M
    intro l
    change ⟪_,M.j (ket ((f+g) :: x))⟫_ℂ =
      ⟪_,M.j (ket (f :: x)) + M.j (ket (g :: x))⟫_ℂ
    rw [inner_add_right,correlation,correlation,correlation,h.add]
  map_smul' a f := by
    apply on_words
    intro x
    simp only [LinearMap.smul_apply,field_vector,prepend_ket,RingHom.id_apply]
    apply Subtype.ext
    apply word_ext M
    intro l
    change ⟪_,M.j (ket ((a • f) :: x))⟫_ℂ = ⟪_,a • M.j (ket (f :: x))⟫_ℂ
    rw [← Complex.coe_smul,inner_smul_right,correlation,correlation,h.smul,Complex.real_smul]

end RealTests

end
end FromAxioms.WightmanDomain
