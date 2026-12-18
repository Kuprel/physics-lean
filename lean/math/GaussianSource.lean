import math.WickSeries
import math.ExponentialSamples
import math.FieldDuality

/-!
# Ordered sources and their two-point data

A source is a finite list of ordered pulses, each with a complex amplitude.
The degree cutoff depends only on labels and amplitudes and is common to all
models. For Gaussian words the cutoff converges, so no separate assumption
on the generating functional is needed. Two imaginary amplitudes suffice
to recover a complex ordered two-point function from two-pulse tests.
-/

namespace Theory.OrderedPairings
noncomputable section
open FreeField Filter Topology

variable {I T : Type*} [Fintype I]

private theorem distribute {X : Type*} (l : List X) (f : X → List ℂ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem scale {X : Type*} (l : List X) (f : X → ℂ) (c : ℂ) :
    c * (l.map f).sum = (l.map (fun i => c * f i)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [mul_add,ih]

def terms (z : I → ℂ) : ℕ → List (ℂ × List I)
  | 0 => [(1,[])]
  | n+1 => Finset.univ.toList.flatMap fun i =>
      (terms z n).map fun w => (z i * w.1,i :: w.2)

theorem sum_terms (z : I → ℂ) (n : ℕ) (W : List I → ℂ) :
    ((terms z n).map (fun w => w.1 * W w.2)).sum = power z n W := by
  classical
  induction n generalizing W with
  | zero => simp [terms,power]
  | succ n ih =>
    rw [terms,power,List.map_flatMap,distribute]
    rw [← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ih,List.map_map,scale]
    simp [Function.comp_def,mul_assoc]

structure Pulses (T : Type*) where
  length : ℕ
  label : Fin length → T
  amplitude : Fin length → ℂ

def functional (B : T → T → ℂ) (s : Pulses T) := source s.amplitude B s.label

def cutoff (s : Pulses T) (N : ℕ) : List (ℂ × List T) :=
  (List.range N).flatMap fun n =>
    (terms s.amplitude n).map fun x => (x.1 / n.factorial,arrange s.label x.2)

theorem partial_sum (s : Pulses T) (N : ℕ) (W : List T → ℂ) :
    ((cutoff s N).map (fun x => x.1 * W x.2)).sum =
    ∑ n ∈ Finset.range N, power s.amplitude n (fun l => W (arrange s.label l)) / (n.factorial:ℂ) := by
  rw [cutoff,List.map_flatMap,distribute,← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sum_terms,List.map_map,div_eq_mul_inv,mul_comm _ (↑n.factorial : ℂ)⁻¹,scale]
  simp [div_eq_mul_inv,Function.comp_def,mul_left_comm,mul_assoc]

theorem generates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : List T → H} {B : T → T → ℂ} (h : FieldGraph.value v = wick B) :
    FieldGraph.GeneratesFromFields atTop cutoff v (functional B) := by
  intro s
  rw [h]
  simp_rw [partial_sum]
  exact (ordered_series s.amplitude B s.label).tendsto_sum_nat

def pulses (x y : T) (t : ℝ) : Pulses T :=
  ⟨2,![x,y],fun _ => Complex.I * ↑(Real.sqrt t)⟩

def exponent (B : T → T → ℂ) (x y : T) := -(B x x + 2 * B x y + B y y)/2

theorem two_pulses (B : T → T → ℂ) (x y : T) {t : ℝ} (ht : 0 ≤ t) :
    functional B (pulses x y t) = ExponentialSamples.curve (exponent B x y) t := by
  change source (fun _ : Fin 2 => Complex.I * ↑(Real.sqrt t)) B ![x,y] = _
  rw [source,ExponentialSamples.curve]
  congr 1
  norm_num [quadratic,cross,kernel,exponent,Fin.sum_univ_two,Complex.real_smul]
  have e : (↑(Real.sqrt t) : ℂ)^2 = t := by exact_mod_cast Real.sq_sqrt ht
  ring_nf
  rw [Complex.I_sq,e]
  ring

/-- Recovering the phase does not require taking a complex logarithm.
Both orderings of distinct labels and repeated labels are available. -/
theorem detect {B C : T → T → ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (irr : Irrational (s/t)) :
    (∀ x y, functional B (pulses x y s) = functional C (pulses x y s) ∧
      functional B (pulses x y t) = functional C (pulses x y t)) ↔ B = C := by
  refine ⟨fun h => ?_,by rintro rfl x y; exact ⟨rfl,rfl⟩⟩
  have e (x y : T) : exponent B x y = exponent C x y := by
    have a := h x y
    rw [two_pulses _ _ _ hs,two_pulses _ _ _ hs,two_pulses _ _ _ ht,two_pulses _ _ _ ht] at a
    exact ExponentialSamples.identify irr a.1 a.2
  funext x y
  unfold exponent at e
  linear_combination ((1:ℂ)/4) * e x x + ((1:ℂ)/4) * e y y - e x y

end
end Theory.OrderedPairings
