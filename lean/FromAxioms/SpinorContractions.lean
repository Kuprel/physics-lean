import FromAxioms.MatterVertices

/-!
# Invariant tensors for a doublet and a Weyl kinetic term

The weak group acts on two doublets in a Yukawa vertex. The Lorentz
group acts on two undotted and two dotted indices in a derivative
vertex. The latter is the spinor form of a vector derivative between
a Weyl field and its adjoint. We start with unrestricted complex
multilinear coefficients. No invariant tensor basis is assumed.
-/
namespace FromAxioms.SpinorContractions
open Complex
noncomputable section

abbrev V := ℂ × ℂ
abbrev Bil (M : Type*) [AddCommGroup M] [Module ℂ M] := V →ₗ[ℂ] V →ₗ[ℂ] M
def e : V := (1,0)
def f : V := (0,1)
def wedge (x y : V) := x.1*y.2-x.2*y.1
def act (a b c d : ℂ) (x : V) : V := (a*x.1+b*x.2,c*x.1+d*x.2)

theorem determinant {a b c d : ℂ} (hd : a*d-b*c = 1) (x y : V) :
    wedge (act a b c d x) (act a b c d y) = wedge x y := by
  simp only [wedge,act]
  linear_combination (x.1*y.2-x.2*y.1) * hd

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

private theorem expand (B : Bil M) (h₁ : B e e = 0) (h₂ : B f f = 0)
    (h₃ : B f e = -B e f) (x y : V) : B x y = wedge x y • B e f := by
  have split (z : V) : z = z.1 • e + z.2 • f := by ext <;> simp [e,f]
  calc
    B x y = B (x.1 • e + x.2 • f) (y.1 • e + y.2 • f) := by
      rw [← split x,← split y]
    _ = _ := by
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        h₁,h₂,h₃,wedge]
      module

def weak (B : Bil M) := ∀ a b : ℂ, a*star a + b*star b = 1 → ∀ x y,
  B (act a (-star b) b (star a) x) (act a (-star b) b (star a) y) = B x y

theorem weak_iff (B : Bil M) :
    weak B ↔ ∀ x y, B x y = wedge x y • B e f := by
  constructor
  · intro h
    have hi : I*star I + (0:ℂ)*star 0 = 1 := by simp
    have he : act I (-star 0) 0 (star I) e = I • e := by ext <;> simp [act,e]
    have hf : act I (-star 0) 0 (star I) f = (-I) • f := by ext <;> simp [act,f]
    have hh (x : M) (hneg : -x = x) : x = 0 := by
      have hz : (2:ℂ) • x = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp hneg
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    apply expand
    · have h₀ := h I 0 hi e e
      rw [he,map_smul,map_smul,LinearMap.smul_apply,smul_smul,I_mul_I,neg_one_smul] at h₀
      exact hh _ h₀
    · have h₀ := h I 0 hi f f
      rw [hf,map_smul,map_smul,LinearMap.smul_apply,smul_smul,neg_mul_neg,I_mul_I,
        neg_one_smul] at h₀
      exact hh _ h₀
    · have h₀ := h 0 1 (by simp) e f
      rw [show act 0 (-star 1) 1 (star 0) e = f by ext <;> simp [act,e,f],
        show act 0 (-star 1) 1 (star 0) f = -e by ext <;> simp [act,e,f],map_neg] at h₀
      exact neg_eq_iff_eq_neg.mp h₀
  · intro h a b ha x y
    rw [h,h x y,determinant (show a*star a - -star b*b = 1 by
      rw [neg_mul,sub_neg_eq_add,mul_comm (star b),ha])]

/-- Convert a conjugate doublet into a fundamental one. -/
def dual (x : V) : V := (-star x.2,star x.1)

theorem hermitian (B : Bil M) (h : weak B) (x y : V) :
    B y (dual x) = (star x.1*y.1 + star x.2*y.2) • B e f := by
  rw [(weak_iff B).mp h]
  congr 1
  simp only [dual,wedge]
  ring

abbrev Tensor := Bil (Bil ℂ)

def lorentz (T : Tensor) :=
  ∀ a b c d : ℂ, a*d-b*c = 1 → ∀ x y u v,
    T (act a b c d x) (act a b c d y)
      (act (star a) (star b) (star c) (star d) u)
      (act (star a) (star b) (star c) (star d) v) = T x y u v

private theorem odd (B : Bil M) (z : ℂ) (x y u v : V) :
    B (x+z • u) (y+z • v) - B (x+(-z) • u) (y+(-z) • v) =
      (2*z) • (B u y + B x v) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  module

/-- A real shear and an imaginary shear separate the dotted and
undotted infinitesimal actions without complexifying the group. -/
private theorem separate (T : Tensor) (N : V → V)
    (square : ∀ z : ℂ, ∀ x, N (x + z • N x) = N x)
    (cov : ∀ z : ℂ, ∀ x y u v,
      T (x+z • N x) (y+z • N y) (u+star z • N u) (v+star z • N v) = T x y u v)
    (x y u v : V) :
    (T (N x) y u v + T x (N y) u v = 0) ∧ (T x y (N u) v + T x y u (N v) = 0) := by
  have move (z : ℂ) : T (x+z • N x) (y+z • N y) u v =
      T x y (u+(-star z) • N u) (v+(-star z) • N v) := by
    have h := cov z x y (u+(-star z) • N u) (v+(-star z) • N v)
    rw [square,square] at h
    simpa only [neg_smul,add_assoc,neg_add_cancel,add_zero] using h
  let A := T (N x) y u v + T x (N y) u v
  let B := T x y (N u) v + T x y u (N v)
  have lin (z : ℂ) : 2*z*A = 2*(-star z)*B := by
    have h := congrArg (fun M : Bil ℂ => M u v) (odd T z x y (N x) (N y))
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul] at h
    rw [move,move,star_neg,neg_neg] at h
    have g := odd (T x y) (-star z) u v (N u) (N v)
    rw [neg_neg,smul_eq_mul] at g
    exact h.symm.trans g
  have h₁ : A = -B := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    simpa using lin 1
  have h₂ : A = B := by
    apply mul_left_cancel₀ (by simp : 2*I ≠ 0)
    simpa using lin I
  change A = 0 ∧ B = 0
  constructor
  · linear_combination h₁/2 + h₂/2
  · linear_combination h₁/2 - h₂/2

def U (x : V) : V := (x.2,0)
def L (x : V) : V := (0,x.1)

private theorem from_shears (B : Bil M)
    (hu : ∀ x y, B (U x) y + B x (U y) = 0)
    (hl : ∀ x y, B (L x) y + B x (L y) = 0) (x y : V) :
    B x y = wedge x y • B e f := by
  apply expand
  · simpa only [show U f = e from rfl,show U e = 0 from rfl,map_zero,add_zero] using hu f e
  · simpa only [show L e = f from rfl,show L f = 0 from rfl,map_zero,add_zero] using hl e f
  · exact eq_neg_of_add_eq_zero_right (hu f f)

theorem kinetic_iff (T : Tensor) :
    lorentz T ↔ ∀ x y u v, T x y u v = wedge x y * wedge u v * T e f e f := by
  constructor
  · intro h
    have ha := separate T U (by intros; simp [U]) (by
      intro z x y u v
      have ha (t : ℂ) (a : V) : act 1 t 0 1 a = a+t • U a := by ext <;> simp [act,U]
      simpa only [ha,star_one,star_zero] using h 1 z 0 1 (by simp) x y u v)
    have hb := separate T L (by intros; simp [L]) (by
      intro z x y u v
      have ha (t : ℂ) (a : V) : act 1 0 t 1 a = a+t • L a := by ext <;> simp [act,L,add_comm]
      simpa only [ha,star_one,star_zero] using h 1 0 z 1 (by simp) x y u v)
    have hl := from_shears T
      (fun x y => LinearMap.ext fun u => LinearMap.ext fun v => (ha x y u v).1)
      (fun x y => LinearMap.ext fun u => LinearMap.ext fun v => (hb x y u v).1)
    have hr := from_shears (T e f) (fun u v => (ha e f u v).2) (fun u v => (hb e f u v).2)
    intro x y u v
    rw [hl,LinearMap.smul_apply,LinearMap.smul_apply,hr,smul_eq_mul,smul_eq_mul,mul_assoc]
  · intro h a b c d ht x y u v
    have hs : star a * star d - star b * star c = 1 := by
      simpa only [star_sub,star_mul,star_one,mul_comm] using congrArg star ht
    rw [h,h x y u v,determinant ht,determinant hs]

end
end FromAxioms.SpinorContractions
