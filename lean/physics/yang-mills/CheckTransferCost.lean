import CheckCrossing

/-!
# Uniform bounds at any fixed layer above the reference

Transport the source budget forward through the finitely many
intermediate layers. Neither the terminal cutoff nor the period
enters the resulting constant.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d N p n : ℕ} {C : YM.Family G} (h : C.Makes)
open Real
variable {m : ℕ}

def stageEntry (v : C.label d) (N p m : ℕ) :=
  (C.factory d N p).entries m ((C.factory d N p).terminal.symm v)

def coeffCap (v : C.label d) (m : ℕ) :=
  (C.labels.level d).coeffSize v *
    ∏ j ∈ Finset.Ico (C.ref d) m, (C.path.levels.params (j+1)).columns

def stageCap (v : C.label d) (m : ℕ) :=
  (C.path.levels.params m).columns * coeffCap v m

theorem columns_pos (C : YM.Family G) (m : ℕ) : 0 < (C.path.levels.params m).columns :=
  lt_of_lt_of_le zero_lt_one (C.path.levels.params m).columns_ge

theorem coeffCap_pos (v : C.label d) (m : ℕ) : 0 ≤ coeffCap v m :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => (columns_pos C _).le)

theorem stageCap_pos (v : C.label d) (m : ℕ) : 0 ≤ stageCap v m :=
  mul_nonneg (columns_pos C _).le (coeffCap_pos v _)

theorem core_bound (F : Frame G d) (v : F.Coeff) : F.coeffSize (F.core v) ≤ F.coeffSize v := by
  apply Finset.sum_le_sum
  intro i _
  change ‖Function.update v 0 0 i‖ ≤ _
  by_cases e : i = 0 <;> simp [e]

include h in
theorem stage_coeff (v : C.label d) (a : C.ref d ≤ m) (b : m ≤ N) (p : ℕ) :
    (C.labels.level d).coeffSize (stageEntry v N p m).x ≤ coeffCap v m := by
  induction m, a using Nat.le_induction with
  | base =>
    have g : (stageEntry v N p (C.ref d)).x = v := C.normalized (p := p) h b v
    rw [g]
    simp [coeffCap]
  | succ m e ih =>
    have z := (h.calibrated d N p (e.trans (Nat.le_of_succ_le b))).back m e b
      ((C.factory d N p).terminal.symm v)
    apply (z.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le b)) (columns_pos C _).le)).trans_eq
    rw [coeffCap,coeffCap,Finset.prod_Ico_succ_top e]
    ring

def stageAllowance (C : YM.Family G) (m : ℕ) := sqrt (C.path.levels.clock.forcedAllowance m)

include h in
theorem stage_bound (v : C.label d) (a : C.ref d ≤ m) (b : m ≤ N) (p : ℕ) :
    (stageEntry v N p m).remBound 0 (C.path.rep N p m) (stageAllowance C m) (stageCap v m) := by
  obtain ⟨y,z,l,r,t,u,g,f⟩ := (h.calibrated d N p (a.trans b)).cap m a b
    ((C.factory d N p).terminal.symm v)
  exact ⟨y,z,l,r,t.trans (mul_le_mul_of_nonneg_left
    ((core_bound _ _).trans (stage_coeff h v a b p)) (columns_pos C _).le),u,g,f⟩

def stageMean (v : C.label d) (L : ℂ →L[ℝ] ℝ) (b : m ≤ N) (p : ℕ) :=
  (coarse h.wilson N p m b).op (localRead N p v L 0)

def stageValue (v : C.label d) (N p m : ℕ) :=
  quotient (stageEntry v N p m) 0 (C.localSection d) (C.path.rep N p m)

theorem stage_value (v : C.label d) (L : ℂ →L[ℝ] ℝ) (a : C.ref d ≤ m) (b : m ≤ N)
    (U : Config G (C.side m p)) :
    L (stageValue v N p m U) = (C.S.a m)^d * stageMean h v L b p U := by
  change L (marker N p v m U / (weight h.wilson N p m b U : ℂ)) = _
  rw [div_eq_mul_inv,mul_comm,← Complex.ofReal_inv,← Complex.real_smul,
    map_smul,smul_eq_mul,marker_identity h N p v L a b]
  unfold stageMean
  have z := (weight_pos h.wilson N p m b U).ne'
  field_simp

theorem stage_variation (v : C.label d) (L : ℂ →L[ℝ] ℝ) (a : C.ref d ≤ m) (b : m ≤ N)
    (U V : Config G (C.side m p)) :
    (C.S.a m)^d * |stageMean h v L b p U - stageMean h v L b p V| ≤
      ‖L‖ * ‖stageValue v N p m U - stageValue v N p m V‖ := by
  have y := L.le_opNorm (stageValue v N p m U - stageValue v N p m V)
  rw [map_sub,stage_value h v L a b,stage_value h v L a b,← mul_sub,Real.norm_eq_abs,
    abs_mul,abs_of_pos (pow_pos (C.S.a_pos m) d)] at y
  exact y

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.stage_coeff
#print axioms WilsonPublicCheck.Blocking.stage_bound
#print axioms WilsonPublicCheck.Blocking.stage_value
#print axioms WilsonPublicCheck.Blocking.stage_variation
