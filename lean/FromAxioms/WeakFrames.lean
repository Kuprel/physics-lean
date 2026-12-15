import FromAxioms.SpinTwoSpectrum

/-!
# Coordinate changes for the weak-field symbol

A symmetric field is spanned by rank-one tensors. On these tensors the
five expressions in the uniqueness argument transform by the Lorentz
frame law. This file imposes no relations on their coefficients.
-/
namespace FromAxioms.WeakField
noncomputable section
open Matrix Forces VariationalResponse

abbrev Vec := Fin 4 → ℝ
abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ
abbrev Op := Field →L[ℝ] Field
abbrev Symbol := Vec → Op

def plane (t s : ℝ) : Vec := ![t,s,0,0]
def time : Vec := plane 1 0
def outer (x y : Vec) : Field := fun i j => x i * y j
def dyad (x : Vec) := outer x x

theorem sym_dyad (x : Vec) : Sym (dyad x) := fun _ _ => mul_comm _ _

def push (L : Frame) : Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h i j => ∑ p, ∑ q, L i p * L j q * h p q
    map_add' := by intros; funext i j; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r h
      funext i j
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }

theorem push_entry (L : Frame) (h : Field) (i j : Fin 4) :
    push L h i j = ∑ p, ∑ q, L i p * L j q * h p q := rfl

theorem push_outer (L : Frame) (x y : Vec) :
    push L (outer x y) = outer (L *ᵥ x) (L *ᵥ y) := by
  funext i j
  simp only [push_entry, outer, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem push_dyad (L : Frame) (x : Vec) :
    push L (dyad x) = dyad (L *ᵥ x) := push_outer L x x

theorem push_neg (L : Frame) : push (-L) = push L := by
  ext h i j
  simp [push_entry]

theorem push_one : push 1 = ContinuousLinearMap.id ℝ Field := by
  ext h i j
  simp [push_entry, Matrix.one_apply, ite_mul]

theorem eta_eq (i j : Fin 4) : eta i j = Gauge.metric i j := by
  fin_cases i <;> fin_cases j <;> simp [eta, sgn, Gauge.metric]

theorem push_eta {L : Frame} (hl : Wigner.IsFrame L) : push L eta = eta := by
  funext i j
  rw [push_entry, eta_eq, ← hl.row, Wigner.row_entry]
  simp [eta, sgn, Fin.sum_univ_four]

theorem interval (k : Vec) : ksq k = Wigner.interval k := by
  rw [ksq_eq, Wigner.interval]
  ring

theorem dot_frame {L : Frame} (hl : Wigner.IsFrame L) (k x : Vec) :
    kdot (L *ᵥ k) (L *ᵥ x) = kdot k x := by
  have polar (u v : Vec) : ksq (u+v) = ksq u + ksq v + 2 * kdot u v := by
    simp only [ksq, kdot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he := hl.interval_mulVec (k+x)
  rw [mulVec_add, ← interval, polar, interval, interval,
    hl.interval_mulVec, hl.interval_mulVec, ← interval (k+x), polar, interval, interval] at he
  linarith

theorem form_dyad (a b c d e : ℝ) (k x : Vec) :
    candidate a b c d e k (dyad x) =
      (a * kdot k k) • dyad x + (b * kdot k x) • (outer k x + outer x k) +
      (c * kdot x x) • dyad k + (d * kdot k k * kdot x x + e * kdot k x ^ 2) • eta := by
  have ht : tr (dyad x) = kdot x x := by simp [tr, dyad, outer, kdot, mul_assoc]
  have hd (i : Fin 4) : contract k (dyad x) i = kdot k x * x i := by
    simp [contract, dyad, outer, kdot, Finset.sum_mul, mul_assoc]
  have hs : contract2 k (dyad x) = kdot k x ^ 2 := by
    simp only [contract2, dyad, outer, kdot, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  funext i j
  rw [candidate, hd, hd, ht, hs]
  simp only [show ksq k = kdot k k from rfl, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, dyad, outer]
  ring

theorem frame_dyad (a b c d e : ℝ) {L : Frame} (hl : Wigner.IsFrame L) (k x : Vec) :
    candidate a b c d e (L *ᵥ k) (dyad (L *ᵥ x)) =
      push L (candidate a b c d e k (dyad x)) := by
  simp only [form_dyad, map_add, map_smul, push_dyad, push_outer, push_eta hl, dot_frame hl]

end
end FromAxioms.WeakField
