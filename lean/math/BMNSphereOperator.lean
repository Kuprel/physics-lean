import math.BMNSphereSymbol
import math.BMNSphereOrder

/-!
# Quantizing the averaged interaction on the paired oscillator states
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open FiniteBosons DiagonalEnergy

/-- The normal ordering convention is part of the model. The three
quartic monomials act by products of actual oscillator operators. -/
def Acts (K : Symbol) (x z : Waves) :=
  ∃ a b c : Waves, Ordered false false x a ∧ Ordered false true x b ∧
    Ordered true true x c ∧ z = (K.left:ℂ) • a + (K.mixed:ℂ) • b + (K.right:ℂ) • c

def Symbol.level (K : Symbol) (m : Occupation) :=
  K.left * pairs false false m + K.mixed * pairs false true m + K.right * pairs true true m

theorem Acts.coordinates {K : Symbol} {x z : Waves} (h : Acts K x z) (m : Occupation) :
    z m = (K.level m:ℂ)*x m := by
  obtain ⟨a,b,c,r,s,t,rfl⟩ := h
  simp only [FunLike.coe_add,FunLike.coe_smul,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    count r,count s,count t,Symbol.level]
  push_cast
  ring

theorem Acts.unique {K : Symbol} {x y z : Waves} (a : Acts K x y) (b : Acts K x z) :
    y = z :=
  lp.ext (funext fun m => (a.coordinates m).trans (b.coordinates m).symm)

theorem acts_basis (K : Symbol) (m : Occupation) :
    Acts K (state m) ((K.level m:ℂ) • state m) := by
  refine ⟨_,_,_,ordered_basis _ _ m,ordered_basis _ _ m,ordered_basis _ _ m,?_⟩
  unfold Symbol.level
  push_cast
  simp only [add_smul,mul_smul]

theorem level_iff (K : Symbol) (m : Occupation) (a : ℝ) :
    Acts K (state m) ((a:ℂ) • state m) ↔ a = K.level m := by
  constructor
  · intro h
    have e := h.unique (acts_basis K m)
    have k : (a:ℂ)*state m m = (K.level m:ℂ)*state m m :=
      congrArg (fun x : Waves => x m) e
    simpa [state,ket] using k
  · rintro rfl
    exact acts_basis K m

theorem normal_operator (K : Symbol) :
    IsSelfAdjoint (DiagonalEnergy.energy K.level) := self_adjoint _

theorem normal_extension {K : Symbol} {x y : Waves} (h : Acts K x y) :
    ∃ d : x ∈ (DiagonalEnergy.energy K.level).domain,
      DiagonalEnergy.energy K.level ⟨x,d⟩ = y := by
  have e : (fun m => (K.level m:ℂ)*x m) = ⇑y := funext fun m => (h.coordinates m).symm
  have d : Memℓp (fun m => (K.level m:ℂ)*x m) 2 := by rw [e]; exact (lp.memℓp y)
  exact ⟨d,lp.ext e⟩

theorem single_pair (K : Symbol) : K.level (balanced 1) = K.mixed := by
  simp [Symbol.level,pairs,balanced]

theorem pair_shift (x a : ℝ) :
    Acts (interaction x) (state (balanced 1)) ((a:ℂ) • state (balanced 1)) ↔
    a = -2*x := by
  rw [level_iff,single_pair]
  rfl

theorem all_balanced (x : ℝ) (k : ℕ) :
    (interaction x).level (balanced k) =
      -x/(1+x)*k*(k-1:ℝ) - 2*x*k^2 := by
  simp [Symbol.level,pairs,balanced,interaction,div_mul_eq_div_div]
  ring

end
end Theory.PlaneWave.Sphere
