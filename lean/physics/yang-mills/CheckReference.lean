import CheckNormalized

/-!
# Uniform constants for the reference-scale conditional mean

The source normalization fixes the coefficient at the reference
layer. Width, exponent and prefactor are then independent of the
terminal lattice and period. The gas weights remain explicit.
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

def reach (C : YM.Family G) (d : ℕ) :=
  (C.localSection d).stencil.sup (fun x => Finset.univ.sup fun i => (x i).natAbs) + 1

include h in
theorem section_subset (b : C.ref d ≤ N) (p M : ℕ) (j : reach C d ≤ n) :
    (inspected ((C.localSection d).footprint (0 : Site (C.side N p))) : Set (Site (C.side N p))) ⊆
      around 0 M n := by
  let r := (C.localSection d).stencil.sup fun x => Finset.univ.sup fun i => (x i).natAbs
  have s (x) (a : x ∈ (C.localSection d).footprint (0 : Site (C.side N p))) :
      separation 0 x ≤ r := by
    obtain ⟨y,u,rfl⟩ := Finset.mem_image.mp a
    rw [separation,add_zero,zero_sub,pdist_neg,pdist]
    apply le_trans _ (Finset.le_sup (f := fun x : Cover => Finset.univ.sup fun i => (x i).natAbs) u)
    apply Finset.sup_le
    intro i e
    have z := h.places d N p b y u i
    have v : lift (wrap (C.side N p) y) i = y i := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      exact ⟨rfl,by rw [Set.mem_Ioc]; constructor <;> omega⟩
    rw [v]
    exact Finset.le_sup (f := fun i => (y i).natAbs) e
  intro x a
  exact ((inspect_radius s x a).trans j).trans (Nat.le_mul_of_pos_right _ (by omega))

def refGas (C : YM.Family G) (d N p : ℕ) := gas (C.path.rep N p (C.ref d))

def refMean (v : C.label d) (L : ℂ →L[ℝ] ℝ) (b : C.ref d ≤ N) (p : ℕ) :=
  (coarse h.wilson N p (C.ref d) b).op (localRead N p v L 0)

def refEntry (v : C.label d) (N p : ℕ) :=
  (C.factory d N p).entries (C.ref d) ((C.factory d N p).terminal.symm v)

def refValue (v : C.label d) (N p : ℕ) :=
  quotient (refEntry v N p) 0 (C.localSection d) (C.path.rep N p (C.ref d))

theorem ref_value (v : C.label d) (L : ℂ →L[ℝ] ℝ) (b : C.ref d ≤ N)
    (U : Config G (C.side (C.ref d) p)) :
    L (refValue v N p U) = (C.S.a (C.ref d))^d * refMean h v L b p U := by
  change L (marker N p v (C.ref d) U / (weight h.wilson N p (C.ref d) b U : ℂ)) = _
  rw [div_eq_mul_inv,mul_comm,← Complex.ofReal_inv,← Complex.real_smul,
    map_smul,smul_eq_mul,marker_identity h N p v L le_rfl b]
  unfold refMean
  have z := (weight_pos h.wilson N p (C.ref d) b U).ne'
  field_simp

def refCap (v : C.label d) :=
  (C.path.levels.params (C.ref d)).columns *
    (C.labels.level d).coeffSize ((C.labels.level d).core v)

def refAllowance (C : YM.Family G) (d : ℕ) :=
  sqrt (C.path.levels.clock.forcedAllowance (C.ref d))

def refPrice (v : C.label d) (L : ℂ →L[ℝ] ℝ) :=
  2 * ‖L‖ * refCap v * (1 + refAllowance C d) / (C.S.a (C.ref d))^d

def refBudget (C : YM.Family G) (d : ℕ) := C.path.levels.budget (C.ref d)

include h in
theorem ref_cap (v : C.label d) (b : C.ref d ≤ N) (p : ℕ) :
    (refEntry v N p).remBound 0 (C.path.rep N p (C.ref d)) (refAllowance C d) (refCap v) := by
  have q := (h.calibrated d N p b).cap _ le_rfl b ((C.factory d N p).terminal.symm v)
  rw [show ((C.factory d N p).entries (C.ref d) ((C.factory d N p).terminal.symm v)).x = v
    from C.normalized (p := p) h b v] at q
  exact q

include h in
theorem ref_variation (v : C.label d) (b : C.ref d ≤ N)
    {U V : Config G (C.side (C.ref d) p)} (j : reach C d ≤ n)
    (e : Agrees (around 0 (refBudget C d).B n) U V) :
    refGas C d N p U * refGas C d N p V * ‖refValue v N p U - refValue v N p V‖ ≤
      2 * exp (-(refBudget C d).supportExponent*n) * refCap v * (1 + refAllowance C d) := by
  let m := C.ref d
  have x := h.wilson.represents N p m b
  have f := x.good.labels
  have s := (h.calibrated d N p b).format _ le_rfl b ((C.factory d N p).terminal.symm v)
  have t := weight_pos h.wilson N p m b
  have l := agrees_mono e (section_subset h (le_refl (C.ref d)) p _ j)
  have a : Agrees (around 0 (C.path.rep N p m).p.B n) U V := by rw [x.vac]; exact e
  have g := quotient_weighted (C.localSection d) (i := t U) (j := t V)
    f.boundK (allowance_small C.path m) f.forced s (ref_cap h v b p) l a
  rw [x.vac] at g
  exact g

theorem ref_locality (v : C.label d) (L : ℂ →L[ℝ] ℝ) (b : C.ref d ≤ N)
    {U V : Config G (C.side (C.ref d) p)} (j : reach C d ≤ n)
    (e : Agrees (around 0 (refBudget C d).B n) U V) :
    refGas C d N p U * refGas C d N p V * |refMean h v L b p U - refMean h v L b p V| ≤
      refPrice v L * exp (-(refBudget C d).supportExponent*n) := by
  have u : 0 < refGas C d N p U := gas_pos (R := C.path.rep N p (C.ref d))
    (weight_pos h.wilson N p _ b U)
  have t : 0 < refGas C d N p V := gas_pos (R := C.path.rep N p (C.ref d))
    (weight_pos h.wilson N p _ b V)
  have z := pow_pos (C.S.a_pos (C.ref d)) d
  have y := L.le_opNorm (refValue v N p U - refValue v N p V)
  rw [map_sub,ref_value h v L b,ref_value h v L b,← mul_sub,Real.norm_eq_abs,
    abs_mul,abs_of_pos z] at y
  have q := mul_le_mul_of_nonneg_left y (mul_pos u t).le
  rw [mul_left_comm (refGas _ _ _ _ _ * _ : ℝ) ‖L‖] at q
  have r := q.trans (mul_le_mul_of_nonneg_left (ref_variation h v b j e) (norm_nonneg _))
  rw [refPrice,div_mul_eq_mul_div,le_div_iff₀ z]
  linarith only [r]

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.section_subset
#print axioms WilsonPublicCheck.Blocking.ref_value
#print axioms WilsonPublicCheck.Blocking.ref_cap
#print axioms WilsonPublicCheck.Blocking.ref_variation
#print axioms WilsonPublicCheck.Blocking.ref_locality
