import math.HaarTrace

/-!
# Connected chains of real Wilson traces

Use k independent Haar links between k+1 faces. Each interior link
appears with opposite orientations on its two incident faces.
Any proper nonempty subcollection of the faces has zero moment.
-/
namespace Theory.HaarGraph
noncomputable section
set_option autoImplicit false
open MeasureTheory Matrix Wilson
open scoped Classical

variable {G n : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [SecondCountableTopology G]
  [Fintype n] [DecidableEq n] [Nonempty n] {k : ℕ}

def links (ν : Measure G) (k : ℕ) := Measure.pi (fun _ : Fin k => ν)

instance probLinks (ν : Measure G) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (links ν k) := by unfold links; infer_instance

theorem first (ν : Measure G) [IsProbabilityMeasure ν] {f : (Fin (k+1) → G) → ℝ}
    (h : Continuous f) :
    (∫ w, f w ∂links ν (k+1)) = ∫ g, ∫ u, f (Fin.cons g u) ∂links ν k ∂ν := by
  have r : Continuous (fun z : G × (Fin k → G) => f (Fin.cons z.1 z.2)) := by
    refine h.comp (f := fun z : G × (Fin k → G) => (Fin.cons z.1 z.2 : Fin (k+1) → G)) ?_
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simpa using (continuous_fst : Continuous (fun z : G × (Fin k → G) => z.1))
    | succ i =>
      simp only [Fin.cons_succ]
      fun_prop
  rw [← integral_prod (f := fun z : G × (Fin k → G) => f (Fin.cons z.1 z.2))
    (finite (ν.prod (links ν k)) r)]
  rw [links,← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) 0).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero',links]

variable [Group G] [IsTopologicalGroup G] (R : Colour G n)

def faces : (k : ℕ) → G → G → (Fin k → G) → Fin (k+1) → ℝ
  | 0,x,c,_ => fun _ => R.χ (x*c)
  | k+1,x,c,u => Fin.cons (R.χ (x*u 0))
      (faces k (u 0)⁻¹ c (fun i => u i.succ))

def product (k : ℕ) (p : Fin (k+1) → Prop) (x c : G) (u : Fin k → G) :=
  ∏ i, if p i then faces R k x c u i else 1

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G] [Nonempty n] in
theorem continuous_face {Y : Type*} [TopologicalSpace Y] {a b : Y → G}
    {u : Y → Fin k → G} (x : Continuous a) (y : Continuous b) (w : Continuous u)
    (i : Fin (k+1)) : Continuous fun z => faces R k (a z) (b z) (u z) i := by
  induction k generalizing a with
  | zero => exact R.χ.continuous.comp (x.mul y)
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [faces,Fin.cons_zero]
      exact R.χ.continuous.comp (x.mul ((continuous_apply _).comp w))
    | succ i =>
      simp only [faces,Fin.cons_succ]
      exact ih (((continuous_apply _).comp w).inv)
        (continuous_pi fun j => (continuous_apply _).comp w) i

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G] [Nonempty n] in
theorem continuous_product {Y : Type*} [TopologicalSpace Y] {a b : Y → G}
    {u : Y → Fin k → G} (x : Continuous a) (y : Continuous b) (w : Continuous u)
    (p : Fin (k+1) → Prop) : Continuous fun z => product R k p (a z) (b z) (u z) := by
  unfold product
  refine continuous_finsetProd _ (fun i _ => ?_)
  by_cases h : p i
  · simpa only [ite_eq_left h] using (continuous_face R x y w i :
      Continuous (fun z => faces R k (a z) (b z) (u z) i))
  simp only [ite_eq_right h]
  exact continuous_const

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G] [Nonempty n]
    [IsTopologicalGroup G] in
theorem extend (p : Fin (k+2) → Prop) (x c g : G) (u : Fin k → G) :
    product R (k+1) p x c (Fin.cons g u) =
      (if p 0 then R.χ (x*g) else 1) * product R k (fun i => p i.succ) g⁻¹ c u := by
  simp only [product,Fin.prod_univ_succ,faces,Fin.cons_zero,Fin.cons_succ]

variable (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant]

omit [SecondCountableTopology G] in
theorem peel (x c : G) :
    (∫ g, R.χ (x*g) * R.χ (g⁻¹*c) ∂ν) = R.coeff ν * R.χ (x*c) := by
  have e := integral_inv_eq_self (fun g => R.χ g * R.χ (g*(x*c))) ν
  rw [R.convolution] at e
  rw [← e,← integral_mul_left_eq_self (μ := ν)
    (fun g => R.χ g⁻¹ * R.χ (g⁻¹*(x*c))) x]
  simp only [R.χ_inv]
  simp only [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]

def moment (k : ℕ) (p : Fin (k+1) → Prop) (x c : G) :=
  ∫ u, product R k p x c u ∂links ν k

omit [Nonempty n] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] in
theorem step (p : Fin (k+2) → Prop) (x c : G) :
    moment R ν (k+1) p x c =
      ∫ g, (if p 0 then R.χ (x*g) else 1) *
        moment R ν k (fun i => p i.succ) g⁻¹ c ∂ν := by
  unfold moment
  rw [first ν (f := product R (k+1) p x c)
    (continuous_product R continuous_const continuous_const continuous_id p)]
  simp only [extend,integral_const_mul]

theorem chain (k : ℕ) (p : Fin (k+1) → Prop) (x c : G) :
    moment R ν k p x c =
      if ∀ i, p i then R.coeff ν ^ k * R.χ (x*c)
      else if ∀ i, ¬p i then 1 else 0 := by
  induction k generalizing x with
  | zero =>
    by_cases h : p 0 <;> simp [moment,product,faces,Fin.forall_fin_succ,h]
  | succ k ih =>
    have a₁ : (∀ i, p i) ↔ p 0 ∧ ∀ i, p (Fin.succ i) := Fin.forall_fin_succ
    have a₂ : (∀ i, ¬p i) ↔ ¬p 0 ∧ ∀ i, ¬p (Fin.succ i) := Fin.forall_fin_succ
    rw [step]
    simp only [ih,a₁,a₂]
    by_cases d : ∀ i, p (Fin.succ i)
    · have w : ¬∀ i, ¬p (Fin.succ i) := fun f => f 0 (d 0)
      by_cases a : p 0
      · simp [a,d,mul_left_comm (R.χ _) (R.coeff ν ^ k),integral_const_mul,peel,pow_succ,mul_assoc]
      simp only [ite_eq_right a,one_mul,ite_eq_left d,ite_eq_right (show ¬(p 0 ∧ ∀ i, p (Fin.succ i)) from
        fun e => a e.1),ite_eq_right (show ¬(¬p 0 ∧ ∀ i, ¬p (Fin.succ i)) from fun e => w e.2),integral_const_mul]
      rw [integral_inv_eq_self (fun g => R.χ (g*c)),integral_mul_right_eq_self,mean_zero,mul_zero]
    by_cases e : ∀ i, ¬p (Fin.succ i)
    · by_cases a : p 0
      · simp [e,a,integral_mul_left_eq_self,mean_zero]
      simp [e,a]
    simp [d,e]

end
end Theory.HaarGraph
