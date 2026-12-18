import CheckPositive

/-!
# The grade-zero output of a fusion is a scalar

The free-field coordinates include only weighted polynomials in
derivatives of curvature. Each generator has positive weight. Thus
the lowest physical grade consists only of multiples of the unit,
and its contribution to a correlation can be evaluated exactly.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

theorem coeff_zero {B : Maxwell.Reference g} (u : B.sector 0)
    {s : B.Key →₀ ℕ} (h : s ≠ 0) : MvPolynomial.coeff s u.val = 0 := by
  by_contra b
  have t := (MvPolynomial.mem_restrictSupport_iff ℂ).mp
    (((B.sector_iff 0 u.val).mp u.property).1) (MvPolynomial.mem_support_iff.mpr b)
  change Finsupp.weight (fun i : B.Key => i.1+2) s ≤ 0 at t
  apply h
  ext i
  change s i = 0
  by_contra z
  have r := Finsupp.le_weight_of_ne_zero' (fun i : B.Key => i.1+2) z
  exact (Nat.not_succ_le_zero _ (r.trans t))

/-- Every nonzero element of the free grade zero spans the grade. -/
theorem constant_span {B : Maxwell.Reference g} (u : B.sector 0) (h : u ≠ 0)
    (v : B.sector 0) : ∃ c : ℂ, v = c • u := by
  have k : MvPolynomial.coeff 0 u.val ≠ 0 := by
    intro z
    apply h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro s
    rw [Submodule.coe_zero,MvPolynomial.coeff_zero]
    by_cases e : s = 0
    · exact e.symm ▸ z
    exact coeff_zero u e
  refine ⟨MvPolynomial.coeff 0 v.val / MvPolynomial.coeff 0 u.val,?_⟩
  apply Subtype.ext
  apply MvPolynomial.ext
  intro s
  rw [Submodule.coe_smul_of_tower,MvPolynomial.coeff_smul,smul_eq_mul]
  by_cases e : s = 0
  · subst s
    rw [div_mul_cancel₀ _ k]
  rw [coeff_zero u e,coeff_zero v e,mul_zero]

theorem unit_label_ne (h : Reconstruction.TableLaws T) :
    T.toLabel 4 T.unitAtFour ≠ 0 := by
  intro a
  let v := fun _ : Fin 1 => (⟨4,T.unitAtFour⟩ : T.Tag)
  have q : (0 : Points 1) ∈ WilsonFamily.separated 1 :=
    fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨L,f⟩ := h.multilinear none 1 0 q
  have b := h.unit none v 0 q 0 rfl
  rw [h.empty,f,L.map_coord_zero 0 a] at b
  exact zero_ne_one b

theorem grade_zero (h : ContinuumLimit D V p T) (v : T.Field 0) :
    ∃ c : ℂ, T.toLabel 0 v = c • T.toLabel 4 T.unitAtFour := by
  obtain ⟨u,e⟩ := h.fieldSpace.unitInGrade 0
  obtain ⟨F,_⟩ := h.ultraviolet
  let r := F.frame 1 0
  have t : r.symm u ≠ 0 := by
    intro z
    have q : u = 0 := r.symm.injective (z.trans (map_zero _).symm)
    exact unit_label_ne h.fieldSpace (e.symm.trans (by rw [q,map_zero]))
  obtain ⟨c,k⟩ := constant_span (r.symm u) t (r.symm v)
  have a : v = c • u := r.symm.injective (k.trans (map_smul _ _ _).symm)
  exact ⟨c,by rw [a,map_smul,e]⟩

/-- Separated, unordered Euclidean readings in the Wilson mixture. -/
def momentAt (T : Hierarchy C) (v : Fin n → T.Tag) (x : Fin n → Spacetime) :=
  T.correlation none v (WithLp.toLp 2 x)

def first (a : T.Tag) (v : Fin n → T.Tag) : Fin (n+1) → T.Tag :=
  Fin.cons (α := fun _ => T.Tag) a v

def point (o : Spacetime) (x : Fin n → Spacetime) : Fin (n+1) → Spacetime :=
  Fin.cons (α := fun _ => Spacetime) o x

theorem moment_first {x : Fin (n+1) → Spacetime} (h : Reconstruction.TableLaws T)
    (e : Injective x) (v : Fin n → T.Tag) :
    ∃ L : T.labels.carrier →ₗ[ℂ] ℂ, ∀ a : T.Tag,
      momentAt T (first a v) x = L (T.toLabel a.1 a.2) := by
  obtain ⟨M,f⟩ := h.multilinear none (n+1) (WithLp.toLp 2 x) e
  let w (i : Fin (n+1)) := T.toLabel ((first ⟨4,T.unitAtFour⟩ v i).1)
    ((first ⟨4,T.unitAtFour⟩ v i).2)
  refine ⟨M.toLinearMap w 0,?_⟩
  intro a
  rw [momentAt,f]
  apply congrArg M
  ext1 i
  cases i using Fin.cases with
  | zero => rw [update_self]; rfl
  | succ i => rw [update_of_ne (Fin.succ_ne_zero _)]; rfl

/-- The scalar depends on the channel alone, independently of the number
and placement of its spectators. -/
theorem grade_zero_scalar (h : ContinuumLimit D V p T) (v : T.Field 0) :
    ∃ c : ℂ, ∀ {n : ℕ} (u : Fin n → T.Tag) (o : Spacetime) (x : Fin n → Spacetime),
      Injective (point o x) →
        momentAt T (first ⟨0,v⟩ u) (point o x) = c * momentAt T u x := by
  obtain ⟨c,k⟩ := grade_zero h v
  refine ⟨c,?_⟩
  intro n u o x e
  obtain ⟨L,t⟩ := moment_first h.fieldSpace e u
  have b : momentAt T (first ⟨4,T.unitAtFour⟩ u) (point o x) = momentAt T u x := by
    have j := h.fieldSpace.unit none (first ⟨4,T.unitAtFour⟩ u)
      (WithLp.toLp 2 (point o x)) e 0 rfl
    rw [Fin.succAbove_zero] at j
    exact j
  rw [t] at b
  rw [t]
  change L (T.toLabel 0 v) = _
  rw [k,map_smul,smul_eq_mul]
  exact congrArg (c * ·) b



end Reflected


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.constant_span
#print axioms WilsonPublicCheck.Reflected.grade_zero
#print axioms WilsonPublicCheck.Reflected.grade_zero_scalar
