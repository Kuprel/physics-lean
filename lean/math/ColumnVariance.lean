import Mathlib
import math.Irreducible

/-!
# Variance under replacement of independent columns

On two independent samples, coordinate exchanges are commuting involutions.
The sum of the squared diagonals of a quadrilateral is bounded by the sum
of its squared sides. Averaging this inequality proves the variance bound
by induction on the set of exchanged coordinates.
-/
namespace Theory.ColumnVariance
open MeasureTheory ProbabilityTheory
noncomputable section

variable {I X : Type} [DecidableEq I] [MeasurableSpace X]
local notation "Pair" => (I → X) × (I → X)
def swap (s : Finset I) (z : Pair) : Pair :=
  (fun i => if i ∈ s then z.2 i else z.1 i,fun i => if i ∈ s then z.1 i else z.2 i)

def cost (f : (I → X) → ℝ) (s : Finset I) (z : Pair) :=
  (f z.1 - f (swap s z).1)^2

variable [Fintype I] (μ : Measure X) [IsProbabilityMeasure μ]
local notation "law" => Measure.pi (fun _ : I => μ)
local notation "double" => Measure.prod law law

theorem preserve (s : Finset I) : MeasurePreserving (swap s) double double := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X X I
  let act : I → X × X → X × X := fun i => if i ∈ s then Prod.swap else id
  have h := measurePreserving_arrowProdEquivProdArrow X X I (fun _ => μ) (fun _ => μ)
  have p : MeasurePreserving (fun z i => act i (z i))
      (Measure.pi fun _ => μ.prod μ) (Measure.pi fun _ => μ.prod μ) := by
    apply measurePreserving_pi
    intro i
    unfold act
    split
    · exact Measure.measurePreserving_swap
    exact MeasurePreserving.id _
  have eq : swap s = e ∘ (fun z i => act i (z i)) ∘ e.symm := by
    funext z
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swap,e,act,hi,
      MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow]
  rw [eq]
  exact h.comp (p.comp (MeasurePreserving.symm e h))

omit [Fintype I] [DecidableEq I] in
theorem average {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {τ : Measure B} {T : A → B} (h : MeasurePreserving T ν τ)
    {f : B → ℝ} (hf : Integrable f τ) : (∫ x, f (T x) ∂ν) = ∫ y, f y ∂τ := by
  rw [← integral_map h.measurable.aemeasurable (hf.aestronglyMeasurable.mono_ac
    h.quasiMeasurePreserving.absolutelyContinuous),h.map_eq]

omit [DecidableEq I] [IsProbabilityMeasure μ] in
theorem pull {f : Pair → ℝ} {T : Pair → Pair} (hf : Integrable f double)
    (ht : MeasurePreserving T double double) : Integrable (fun x => f (T x)) double :=
  (ht.integrable_comp hf.aestronglyMeasurable).2 hf

variable {f : (I → X) → ℝ}

theorem cost_int (hf : MemLp f 2 law) (s : Finset I) : Integrable (cost f s) double :=
  ((hf.comp_measurePreserving measurePreserving_fst).sub
    (hf.comp_measurePreserving (measurePreserving_fst.comp (preserve μ s)))).integrable_sq

theorem split (hf : MemLp f 2 law) {s : Finset I} {i : I} (hi : i ∉ s) :
    ∫ z, cost f (insert i s) z ∂double ≤
    (∫ z, cost f {i} z ∂double) + ∫ z, cost f s z ∂double := by
  let A := swap (X := X) {i}
  let B := swap (X := X) s
  have ba (z : Pair) : B (A z) = swap (insert i s) z := by
    apply Prod.ext <;> funext j <;> by_cases h : j = i <;> simp [A,B,swap,h,hi]
  have ab (z : Pair) : A (B z) = swap (insert i s) z := by
    apply Prod.ext <;> funext j <;> by_cases h : j = i <;> simp [A,B,swap,h,hi]
  have ca (z : Pair) : swap (insert i s) (A z) = B z := by
    apply Prod.ext <;> funext j <;> by_cases h : j = i <;> simp [A,B,swap,h,hi]
  have point (z : Pair) : cost f (insert i s) z + cost f (insert i s) (A z) ≤
      cost f {i} z + cost f s z + (cost f {i} (B z) + cost f s (A z)) := by
    unfold cost
    rw [ca,show swap {i} (B z) = _ from ab z,show swap s (A z) = _ from ba z]
    change _ ≤ (f z.1 - f (A z).1)^2 + (f z.1 - f (B z).1)^2 + _
    linarith only [sq_nonneg (f z.1 + f (swap (insert i s) z).1 - f (A z).1 - f (B z).1)]
  have pa : MeasurePreserving A double double := preserve μ _
  have pb : MeasurePreserving B double double := preserve μ _
  have ic := cost_int μ hf (insert i s)
  have ia := cost_int μ hf {i}
  have ib := cost_int μ hf s
  have d := integral_mono (ic.add (pull μ ic pa))
    ((ia.add ib).add ((pull μ ia pb).add (pull μ ib pa))) point
  rw [integral_add' ic (pull μ ic pa),integral_add' (ia.add ib)
    ((pull μ ia pb).add (pull μ ib pa)),
    integral_add' ia ib,integral_add' (pull μ ia pb) (pull μ ib pa),
    average pa ic,average pb ia,average pa ib] at d
  linarith

theorem independent (hf : MemLp f 2 law) :
    (∫ z, cost f Finset.univ z ∂double) = 2 * Var[f; law] := by
  have ha : MemLp (fun z : Pair => f z.1) 2 double := hf.comp_measurePreserving measurePreserving_fst
  have hb : MemLp (fun z : Pair => f z.2) 2 double := hf.comp_measurePreserving measurePreserving_snd
  have m : Integrable (fun z : Pair => f z.1 * f z.2) double := ha.integrable_mul hb
  have eq : cost f Finset.univ =
      fun z : Pair => (f z.1 ^ 2 + f z.2 ^ 2) - 2 * (f z.1 * f z.2) := by
    funext z
    simp [cost,swap]
    ring
  have hi : Integrable (fun z : Pair => f z.1 ^ 2 + f z.2 ^ 2) double :=
    ha.integrable_sq.add hb.integrable_sq
  rw [eq,integral_sub hi (m.const_mul 2),
    integral_add ha.integrable_sq hb.integrable_sq,integral_const_mul,
    integral_prod_mul f f,integral_fun_fst (fun x => f x ^ 2),
    integral_fun_snd (fun x => f x ^ 2),variance_eq_sub hf]
  simp only [probReal_univ,one_smul,Pi.pow_apply]
  ring

theorem efron_stein (hf : MemLp f 2 law) :
    2 * Var[f; law] ≤ ∑ i, ∫ z, cost f {i} z ∂double := by
  rw [← independent μ hf]
  suffices ∀ s : Finset I, (∫ z, cost f s z ∂double) ≤ ∑ i ∈ s, ∫ z, cost f {i} z ∂double
    from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [cost,swap]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (split μ hf hi).trans (add_le_add le_rfl ih)

/-- An estimate omitting one column can be compared to either sample. -/
theorem deletion (hf : MemLp f 2 law) (g : I → (I → X) → ℝ)
    (hg : ∀ i, MemLp (g i) 2 law)
    (drop : ∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y) :
    Var[f; law] ≤ 2 * ∫ x, ∑ i, (f x - g i x)^2 ∂law := by
  have hd (i) : Integrable (fun x => (f x - g i x)^2) law := (hf.sub (hg i)).integrable_sq
  have bd (i : I) : (∫ z, cost f {i} z ∂double) ≤ 4 * ∫ x, (f x - g i x)^2 ∂law := by
    let A := swap (X := X) {i}
    let d := fun z : Pair => (f z.1 - g i z.1)^2
    have p : MeasurePreserving A double double := preserve μ _
    have idd : Integrable d double :=
      (measurePreserving_fst.integrable_comp (hd i).aestronglyMeasurable).2 (hd i)
    have point (z : Pair) : cost f {i} z ≤ 2 * (d z + d (A z)) := by
      have eq : g i (A z).1 = g i z.1 := drop _ _ _ fun j hj => by simp [A,swap,hj]
      change (f z.1 - f (A z).1)^2 ≤ 2 * ((f z.1 - g i z.1)^2 + (f (A z).1 - g i (A z).1)^2)
      rw [eq]
      linarith only [sq_nonneg (f z.1 + f (A z).1 - 2 * g i z.1)]
    have r := integral_mono (cost_int μ hf {i}) ((idd.add (pull μ idd p)).const_mul 2) point
    rw [integral_const_mul,integral_add' idd (pull μ idd p),average p idd] at r
    unfold d at r
    rw [integral_fun_fst (fun x => (f x - g i x)^2),probReal_univ,one_smul] at r
    linarith
  have h := (efron_stein μ hf).trans (Finset.sum_le_sum fun i _ => bd i)
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hd i)] at h
  linarith

end
end Theory.ColumnVariance
