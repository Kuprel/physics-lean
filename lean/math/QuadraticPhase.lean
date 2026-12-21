import math.QuadraticReconstruction

/-!
# Independent packet phases

A phase attached to each packet appears once per leg. One additional
common phase per pair leaves the word Gram matrix unchanged. It can be
chosen to cancel the phase of any fixed pair.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletMinor SingletClusters SingletLoops
open PacketFamily (Act Stationary)
open scoped InnerProductSpace ComplexConjugate

variable {H K I : Type} {k : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {x : I → H} {f : Prep I → K} {t : ℂ} {α : Act I}

structure Phase (I : Type) where
  val : I → ℂ
  unit : ∀ i, conj (val i) * val i = 1

variable (b : Phase I) (c : ℂ)

def Phase.relabel (x : I → H) (i : I) := b.val i • x i
def Phase.factor (p : Slots k → I) := ∏ i, b.val (p i)
def Phase.tag (p : Prep I) := c^p.1 * b.factor p.2
def Phase.mark (f : Prep I → K) (p : Prep I) := b.tag c p • f p

theorem Phase.normal (d : conj c*c = 1) (p : Prep I) :
    conj (b.tag c p)*b.tag c p = 1 := by
  have a : conj (b.factor p.2) * b.factor p.2 = 1 := by
    rw [Phase.factor,map_prod,← Finset.prod_mul_distrib]
    simp only [b.unit,Finset.prod_const_one]
  rw [Phase.tag,map_mul,map_pow,mul_mul_mul_comm,← mul_pow,d,one_pow,a,one_mul]

theorem Phase.empty : b.tag c vac = 1 := by
  simp [Phase.tag,Phase.factor,vac]
  exact Finset.prod_eq_one fun i _ => i.1.elim0

theorem Phase.add_leg (z : Fin 2 → I) (p : Prep I) :
    b.tag c ⟨p.1+1,prepend z p.2⟩ = (c*(b.val (z 0)*b.val (z 1))) * b.tag c p := by
  have e : b.factor (prepend z p.2) = b.val (z 0) * (b.val (z 1) * b.factor p.2) := by
    rw [Phase.factor,← Equiv.prod_comp (draw p.1) (fun i => b.val (prepend z p.2 i)),
      Fintype.prod_option,Fintype.prod_option]
    rfl
  simp only [Phase.tag,e,pow_succ]
  ring

theorem Phase.kernel (x : I → H) (p q : Slots k → I) (t : ℂ) :
    PairRemoval.kernel t (b.relabel x ∘ p) (b.relabel x ∘ q) =
      conj (b.factor p) * b.factor q * PairRemoval.kernel t (x ∘ p) (x ∘ q) := by
  have a (e : Wick k) : value (propagator (b.relabel x ∘ p) (b.relabel x ∘ q)) e =
      conj (b.factor p) * b.factor q * value (propagator (x ∘ p) (x ∘ q)) e := by
    simp only [value,propagator,Function.comp_apply,Phase.relabel,inner_smul_left,
      inner_smul_right,Finset.prod_mul_distrib,Phase.factor,map_prod]
    rw [Equiv.prod_comp e (fun i => b.val (q i)),mul_assoc,mul_left_comm]
  simp only [PairRemoval.kernel,series,a]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Phase.model (m : Model t x f) (d : conj c*c = 1) :
    Model t (b.relabel x) (b.mark c f) := by
  refine ⟨m.contraction,⟨?_,?_⟩,?_⟩
  · intro k p q
    rw [Phase.mark,Phase.mark,inner_smul_left,inner_smul_right,m.realizes.same,b.kernel]
    simp only [Phase.tag,map_mul,map_pow]
    rw [← mul_assoc,mul_mul_mul_comm,← mul_pow,d,one_pow,one_mul]
  · intro k l p q a
    rw [Phase.mark,Phase.mark,inner_smul_left,inner_smul_right,
      m.realizes.distinct _ _ a,mul_zero,mul_zero]
  intro y h
  apply m.total
  intro p
  have e := h p
  rw [Phase.mark,inner_smul_left] at e
  exact (mul_eq_zero.mp e).resolve_left (left_ne_zero_of_mul (by rw [b.normal _ d]; simp :
    conj (b.tag c p) * b.tag c p ≠ 0))

def Phase.fixed (α : Act I) := ∀ r i, b.val (α.change r i) = b.val i

theorem Phase.stationary (g : b.fixed α) (h : Stationary α x) : Stationary α (b.relabel x) := by
  constructor
  · intro r i j
    simp only [Phase.relabel,g r,inner_smul_left,inner_smul_right,h.invariant]
  intro i j
  simp only [Phase.relabel,inner_smul_left,inner_smul_right,show ∀ r, b.val (α.change r j) = _ from
    fun r => g r j]
  exact continuous_const.mul (continuous_const.mul (h.regular i j))

end
end Theory.QuadraticWords
