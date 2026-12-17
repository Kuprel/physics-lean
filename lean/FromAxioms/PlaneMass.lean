import FromAxioms.PlanePoincare
import FromAxioms.PlaneSeparation

/-!
# A common lower energy bound in all frames gives an invariant mass gap

The null rays are excluded by an explicit rapidity. For timelike
momentum the observer in its rest frame measures exactly its mass.
-/
namespace FromAxioms.PlaneMass
open BulkDistribution (Plane)
open PlanePoincare (interval)
open Real
noncomputable section

def read (a : ℝ) (p : Plane) := cosh a * p.1 - sinh a * p.2
def shell : Set Plane := {p | p = 0 ∨ 0 ≤ p.1 ∧ (1/16:ℝ)^2 ≤ interval p}

theorem closed : IsClosed shell := by
  have h : Continuous interval := by unfold interval; fun_prop
  have z : IsClosed {p : Plane | p = 0} := isClosed_eq continuous_id continuous_const
  exact z.union ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const h))

theorem future (p : Plane) (h : ∀ a, 0 ≤ read a p) : |p.2| ≤ p.1 := by
  have u : 0 ≤ p.1+(-p.2) := by
    apply PlaneSeparation.null_bound
    intro a
    rw [mul_neg,← sub_eq_add_neg]
    exact h a
  have v : 0 ≤ p.1+p.2 := by
    apply PlaneSeparation.null_bound
    intro a
    simpa only [read,cosh_neg,sinh_neg,neg_mul,sub_neg_eq_add] using h (-a)
  exact abs_le.mpr (by constructor <;> linarith)

theorem light {p : Plane} (h : 0 < p.1) (e : |p.2| = p.1) :
    ∃ a : ℝ, read a p = 1/32 := by
  let a := log (32*p.1)
  have d : exp (-a) * p.1 = 1/32 := by
    rw [exp_neg,show exp a = _ from exp_log (by positivity : 0 < 32*p.1)]
    field_simp
  rcases le_total 0 p.2 with q|q
  · rw [abs_of_nonneg q] at e
    refine ⟨a,?_⟩
    rw [read,e,cosh_eq,sinh_eq]
    linarith only [d]
  rw [abs_of_nonpos q] at e
  refine ⟨-a,?_⟩
  rw [read,cosh_neg,sinh_neg,show p.2 = -p.1 by linarith,cosh_eq,sinh_eq]
  linarith only [d]

theorem rest {p : Plane} (h : 0 < p.1) (b : 0 < interval p) :
    ∃ a, read a p = Real.sqrt (interval p) := by
  let m := Real.sqrt (interval p)
  have u : 0 < m := Real.sqrt_pos.mpr b
  have e : m^2 = interval p := Real.sq_sqrt b.le
  let v : Plane := (p.1/m,p.2/m)
  have l : interval v = 1 := by
    change (p.1/m)^2 - (p.2/m)^2 = 1
    rw [div_pow,div_pow,← sub_div,e]
    exact div_self b.ne'
  obtain ⟨a,d⟩ := PlanePoincare.proper_time (u := v) (div_pos h u) l
  have q := congrArg PlanePoincare.shift (d 1)
  change PlaneAction.boost.L a (1,0) = (1:ℝ) • v at q
  rw [one_smul,PlaneAction.boost_coordinates] at q
  have f : cosh a = p.1/m := by simpa [v] using congrArg Prod.fst q
  have g : sinh a = p.2/m := by simpa [v] using congrArg Prod.snd q
  refine ⟨a,?_⟩
  rw [read,f,g,div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div]
  change _ = m
  apply (div_eq_iff u.ne').mpr
  rw [← sq m,e,interval]
  ring

theorem massive (p : Plane) (h : ∀ a, read a p = 0 ∨ 1/16 ≤ read a p) : p ∈ shell := by
  have c := future p (fun a => by rcases h a with e|e <;> linarith)
  have v := (abs_nonneg p.2).trans c
  rcases v.eq_or_lt with e|e
  · have d := abs_nonpos_iff.mp (c.trans_eq e.symm)
    exact Or.inl (Prod.ext e.symm d)
  have k : |p.2| < p.1 := by
    refine lt_of_le_of_ne c fun b => ?_
    obtain ⟨a,u⟩ := light e b
    rcases h a with q|q <;> linarith only [q,u]
  have m : 0 < interval p := by
    have j := mul_pos (sub_pos.mpr k) (add_pos_of_pos_of_nonneg e (abs_nonneg p.2))
    rw [sub_mul, mul_add, mul_add] at j
    unfold interval
    nlinarith [sq_abs p.2]
  obtain ⟨a,d⟩ := rest e m
  have r : 1/16 ≤ Real.sqrt (interval p) := by
    have q := h a
    rw [d] at q
    exact q.resolve_left (Real.sqrt_pos.mpr m).ne'
  exact Or.inr ⟨v,(pow_le_pow_left₀ (by norm_num) r 2).trans_eq (Real.sq_sqrt m.le)⟩

end
end FromAxioms.PlaneMass
