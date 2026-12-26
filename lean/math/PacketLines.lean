import math.PacketLimit
import math.SpatialExcitation

/-!
# One-particle transitions at finite and infinite cutoffs

Index an experiment by the number of retained positive modes. The
top element keeps all modes. In each transition amplitude the cutoff
is just the indicator that the outgoing mode has been retained.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open BosonLevels OccupationEmbedding SpatialSource
open scoped InnerProductSpace ComplexConjugate

abbrev Depth := WithTop ℕ

def device (m : Depth) : Address → Fock →L[ℂ] Fock := m.recTopCoe probe cutoff

theorem device_cont (m : Depth) : Continuous (device m) := by
  induction m using WithTop.recTopCoe
  · exact probe_cont
  · exact cutoff_cont _

theorem device_symm (m : Depth) (q : Address) (v w : Fock) :
    ⟪device m q v,w⟫_ℂ = ⟪v,device m q w⟫_ℂ := by
  induction m using WithTop.recTopCoe
  · exact switch_pair _ _ v w
  · exact switch_pair _ _ v w

theorem time_ground (t : ℝ) : time.U t ground = ground := by
  have h : total 0 = 0 := by simp [total]
  have a := on_basis total 0 t
  rw [h] at a
  unfold time ground
  simpa only [Nat.cast_zero,mul_zero,QuantumField.phase,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_smul] using a

theorem cutoff_apply (m : ℕ) (q : Address) :
    cutoff m q ground = sumModes m (position q) := by
  have a := include_probe q (vacuum (allowed (m+1)))
  rw [finite_at,finite_value] at a
  exact a.symm

theorem cutoff_at (m j : ℕ) (q : Address) :
    cutoff m q ground (oneIndex j) =
      if j < m then component 1 (position q) j else 0 := by
  rw [cutoff_apply,← read_basis,sumModes,inner_sum]
  have d (i : ℕ) (h : i ≠ j) : ⟪basis (oneIndex j),contribution i (position q)⟫_ℂ = 0 := by
    rw [contribution,inner_smul_right,BosonLevels.orthonormal.2 (oneIndex.injective.ne h.symm),
      mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr h) (fun i _ => d i)]
    rw [contribution,inner_smul_right,orthonormal_iff_ite.mp BosonLevels.orthonormal,ite_eq_left rfl,mul_one]
  · exact Finset.sum_eq_zero fun i hi => d i (fun e => h (e ▸ Finset.mem_range.mp hi))

theorem device_at (m : Depth) (j : ℕ) (q : Address) :
    device m q ground (oneIndex j) =
      if (j:Depth) < m then component 1 (position q) j else 0 := by
  induction m using WithTop.recTopCoe with
  | top =>
    change probe q ground (oneIndex j) = _
    have hj : (j:Depth) < ⊤ := WithTop.coe_lt_top j
    rw [ite_eq_left hj,probe_at,packet,embed_apply,hit]
    rfl
  | coe m =>
    change cutoff m q ground (oneIndex j) = _
    have hj : (j:Depth) < (m:Depth) ↔ j < m := WithTop.coe_lt_coe
    rw [cutoff_at]
    split_ifs <;> first | rfl | exact False.elim (by tauto)

theorem device_miss (m : Depth) (q : Address) (x : Occupation) (e : x ∉ Set.range oneIndex) :
    device m q ground x = 0 := by
  induction m using WithTop.recTopCoe with
  | top =>
    change probe q ground x = _
    rw [probe_at,packet,embed_apply,miss _ _ e]
  | coe m =>
    change cutoff m q ground x = _
    rw [cutoff_apply,← read_basis,sumModes,inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    have d : x ≠ oneIndex i := fun a => e ⟨i,a.symm⟩
    rw [contribution,inner_smul_right,BosonLevels.orthonormal.2 d,mul_zero]

end
end Theory.KaluzaKlein
