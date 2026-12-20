import math.D3Diagram

/-!
# Signed jumps on brane occupation tables

Raise or lower a single level and sort the result, with a minus
sign per exchange. Coincident levels are forbidden. These are
finite operations on every input, including the unbounded lowering
weights. The brane constraint is the vanishing of the first fall.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset

variable {N : ℕ}

theorem table_induction {P : Table N → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ (c : ℂ) x, P x → P (c • x))
    (atom : ∀ a, P (ket a)) (x : Table N) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single a c => simpa [ket] using scale c _ (atom a)

def rise (N k : ℕ) : Module.End ℂ (Table N) :=
  Finsupp.linearCombination ℂ fun a =>
    ∑ i : Fin N, arrange (Function.update (levels a) i (levels a i + k))

def fall (N k : ℕ) : Module.End ℂ (Table N) :=
  Finsupp.linearCombination ℂ fun a =>
    ∑ i : Fin N, ((levels a i).descFactorial k:ℂ) •
      arrange (Function.update (levels a) i (levels a i - k))

def constrained (N : ℕ) := LinearMap.ker (fall N 1)

theorem rise_formula (k : ℕ) (x : Table N) :
    expand N (rise N k x) = power N k * expand N x := by
  induction x using table_induction with
  | zero => rw [map_zero,map_zero,mul_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
  | scale c x h => rw [map_smul,map_smul,h,map_smul,mul_smul_comm]
  | atom a =>
    rw [expand_ket,state,raise_det,rise,ket,Finsupp.linearCombination_single,one_smul,map_sum]
    simp_rw [expand_arrange]

theorem fall_formula (k : ℕ) (x : Table N) :
    expand N (fall N k x) = down N k (expand N x) := by
  induction x using table_induction with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | scale c x h => rw [map_smul,map_smul,h,map_smul,map_smul]
  | atom a =>
    rw [expand_ket,state,down_det,fall,ket,Finsupp.linearCombination_single,one_smul,map_sum]
    simp_rw [map_smul,expand_arrange]
    rfl

theorem range_mul (k : ℕ) {p : MatrixOscillator.Poly (Fin N)}
    (h : p ∈ LinearMap.range (expand N)) :
    power N k * p ∈ LinearMap.range (expand N) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,rise_formula k x⟩

theorem trace_stable {f : MatrixOscillator.Poly (Entry N)} (h : f ∈ traces N)
    (p : MatrixOscillator.Poly (Fin N)) (e : p ∈ LinearMap.range (expand N)) :
    restrict f * p ∈ LinearMap.range (expand N) := by
  unfold traces at h
  induction h using Algebra.adjoin_induction generalizing p with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    rw [restrict_trace]
    simpa only [MvPolynomial.psum,power] using range_mul (i.val+1) e
  | algebraMap c =>
    rw [AlgHom.commutes,← Algebra.smul_def]
    exact (LinearMap.range _).smul_mem c e
  | add f g _ _ a b =>
    rw [map_add,add_mul]
    exact (LinearMap.range _).add_mem (a p e) (b p e)
  | mul f g _ _ a b =>
    rw [map_mul,mul_assoc]
    exact a _ (b p e)

theorem complete (p : MatrixOscillator.Poly (Fin N)) :
    p ∈ LinearMap.range (expand N) ↔ Alternating p := by
  constructor
  · rintro ⟨x,rfl⟩
    exact antisymmetric x
  intro h
  obtain ⟨f,⟨hf,rfl⟩,_⟩ := class_iff_alternating.mp h
  apply trace_stable (class_iff_mem.mp hf)
  exact ⟨ket (zeroIndex positiveCharge),by rw [expand_ket,state,rest,ground_det]⟩

end
end Theory.Giant.Sea
