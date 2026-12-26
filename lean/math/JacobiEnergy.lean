import math.JacobiSeparation
import math.EvaporationOperators
import math.Thermofield

/-!
# What a finite energy budget can detect

The obstruction at the last site is compatible with a small error on
every bounded energy sector. The error for the identity identification
is computed exactly, with any finite reference. At a Gibbs input its
square is suppressed by the Boltzmann factor at the top energy.
-/

namespace Theory.JacobiMoments
noncomputable section
open EvaporationOperators Matrix
open scoped Matrix.Norms.L2Operator

variable {R : Type} [Fintype R] {n : ℕ} {r s B : ℝ}

def energy (i : Fin (n+1)) := levels i.val

def occupation (x : Joint R (Space n)) (i : Fin (n+1)) : ℝ := ∑ j, ‖x j i‖^2

theorem occupation_nonneg (x : Joint R (Space n)) (i : Fin (n+1)) : 0 ≤ occupation x i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem occupation_sum (x : Joint R (Space n)) : ∑ i, occupation x i = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [occupation,EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]

def mean (x : Joint R (Space n)) := Thermal.meanEnergy energy (occupation x)

def operator (n : ℕ) (r : ℝ) : Space n →L[ℂ] Space n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n+1)) (path n (wall n r) coupling)

def errorSq (r s : ℝ) (x : Joint R (Space n)) :=
  ‖amplify R (operator n r) x - amplify R (operator n s) x‖^2

theorem difference (r s : ℝ) (x : Space n) (i : Fin (n+1)) :
    (operator n r x - operator n s x) i =
      if i = Fin.last n then (↑r - ↑s) * x i else 0 := by
  change step (wall n r) coupling x i - step (wall n s) coupling x i = _
  by_cases e : i = Fin.last n
  · subst i
    rw [ite_eq_left rfl]
    simpa [wall] using (wall_prefix n r s coupling).diagonal
      (x := x) (fun _ h => by omega) (Fin.last n) rfl
  · rw [ite_eq_right e,sub_eq_zero]
    exact (wall_prefix n r s coupling).same (x := x) (fun _ h => by omega) i
      (fun h => (e (Fin.ext h)).elim) (by omega)

theorem branch_gap (r s : ℝ) (x : Space n) :
    ‖operator n r x - operator n s x‖^2 = (r-s)^2 * ‖x (Fin.last n)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single (Fin.last n)]
  · rw [difference,ite_eq_left rfl,norm_mul,mul_pow,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · intro i _ hi
    rw [difference,ite_eq_right hi,norm_zero,zero_pow (by decide)]
  · simp

theorem gap (r s : ℝ) (x : Joint R (Space n)) :
    errorSq r s x = (r-s)^2 * occupation x (Fin.last n) := by
  rw [errorSq,PiLp.norm_sq_eq_of_L2,occupation,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => branch_gap _ _ (x j)

theorem last_cost (x : Joint R (Space n)) :
    occupation x (Fin.last n) * n ≤ mean x := by
  have h (i : Fin (n+1)) : 0 ≤ occupation x i * energy i :=
    mul_nonneg (occupation_nonneg _ _) (by unfold energy levels; positivity)
  exact Finset.single_le_sum (f := fun i => occupation x i * energy i)
    (fun i _ => h i) (Finset.mem_univ (Fin.last n))

theorem energy_bound (r s : ℝ) (hn : 0 < n) (x : Joint R (Space n)) (h : mean x ≤ B) :
    errorSq r s x ≤ (r-s)^2 * (B / n) := by
  rw [gap]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
    ((last_cost x).trans h)) (sq_nonneg _)

def bath (n : ℕ) (β : ℝ) : Joint (Fin (n+1)) (Space n) := WithLp.toLp 2 fun j =>
  WithLp.toLp 2 fun i => Thermofield.pair energy β (j,i)

theorem bath_weights (n : ℕ) (β : ℝ) :
    occupation (bath n β) = Thermal.gibbs energy 1 β⁻¹ := by
  funext i
  rw [occupation,Finset.sum_eq_single i]
  · simp [bath,Thermofield.pair,Complex.norm_real,Real.norm_eq_abs,
      Thermofield.amplitude_sq]
  · intro j _ hj
    simp [bath,Thermofield.pair,hj]
  · simp

theorem bath_unit (n : ℕ) (β : ℝ) : ‖bath n β‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← occupation_sum,bath_weights,Thermal.gibbs_sum,one_pow]

theorem thermal_error (r s : ℝ) (n : ℕ) (β : ℝ) :
    errorSq r s (bath n β) =
      (r-s)^2 * (Real.exp (-(n : ℝ) * β) / Thermal.partition (energy (n := n)) 1 β⁻¹) ∧
    errorSq r s (bath n β) ≤ (r-s)^2 * Real.exp (-(n : ℝ) * β) := by
  have h : 1 ≤ Thermal.partition (energy (n := n)) 1 β⁻¹ := by
    have e := Finset.single_le_sum (f := fun i : Fin (n+1) =>
      Real.exp (-energy i / (1 * β⁻¹))) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ 0)
    simpa [energy,levels,Thermal.partition] using e
  rw [gap,bath_weights,Thermal.gibbs,one_mul,div_inv_eq_mul]
  exact ⟨rfl,mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le h) (sq_nonneg _)⟩


/-- A product with one reference basis state suffices to realize any
prescribed distribution of energy levels. -/
theorem realize (j : R) {p : Fin (n+1) → ℝ} (hp : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1) :
    ∃ x : Joint R (Space n), ‖x‖ = 1 ∧ occupation x = p := by
  classical
  let v : Space n := WithLp.toLp 2 (fun i => ↑(Real.sqrt (p i)))
  let x : Joint R (Space n) := WithLp.toLp 2 fun l => if l = j then v else 0
  have e : occupation x = p := by
    funext i
    rw [occupation,Finset.sum_eq_single j]
    · simp [x,v,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hp i)]
    · intro l _ hl
      simp [x,hl]
    · simp
  refine ⟨x,?_,e⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← occupation_sum,e,unit,one_pow]

theorem attain (j : R) (hn : 0 < n) {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) :
    ∃ x : Joint R (Space n), ‖x‖ = 1 ∧ mean x = q * n ∧ occupation x (Fin.last n) = q := by
  let p (i : Fin (n+1)) := (if i = 0 then 1-q else 0) + (if i = Fin.last n then q else 0)
  have hp (i) : 0 ≤ p i := by unfold p; split_ifs <;> linarith
  have unit : ∑ i, p i = 1 := by simp [p,Finset.sum_add_distrib]
  obtain ⟨x,hx,e⟩ := realize j hp unit
  have ne : Fin.last n ≠ 0 := fun h => hn.ne' (congrArg Fin.val h)
  refine ⟨x,hx,?_,by simp [e,p,ne]⟩
  simp [mean,Thermal.meanEnergy,e,p,energy,levels,add_mul,ite_mul,Finset.sum_add_distrib]

/-- The optimal squared error for the identity identification. Entangling
the input with a reference of any finite dimension cannot raise this value. -/
theorem budget (R : Type) [Fintype R] [Nonempty R] (hn : 0 < n) (hB : 0 ≤ B) (r s : ℝ) :
    IsGreatest {v | ∃ x : Joint R (Space n), ‖x‖ = 1 ∧ mean x ≤ B ∧ v = errorSq r s x}
      ((r-s)^2 * min 1 (B/n)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  constructor
  · obtain ⟨j⟩ := ‹Nonempty R›
    obtain ⟨x,hx,e,g⟩ := attain j hn (le_min zero_le_one (div_nonneg hB hn'.le))
      (min_le_left _ _)
    refine ⟨x,hx,?_,by rw [gap,g]⟩
    rw [e]
    exact (le_div_iff₀ hn').mp (min_le_right _ _)
  rintro _ ⟨x,hx,e,rfl⟩
  rw [gap]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (sq_nonneg _)
  · have t := Finset.single_le_sum (f := occupation x) (fun i _ => occupation_nonneg x i)
      (Finset.mem_univ (Fin.last n))
    simpa [occupation_sum,hx] using t
  exact (le_div_iff₀ hn').mpr ((last_cost x).trans e)

open Filter Topology in
/-- The separation on the last vector persists only at increasing energy.
A single fixed energy budget gives convergence, even for changing references. -/
theorem vanishing {D : ℕ → Type} [∀ n, Fintype (D n)] (r s : ℝ)
    (x : ∀ n, Joint (D n) (Space n)) (h : ∀ n, mean (x n) ≤ B) :
    Tendsto (fun n => errorSq r s (x n)) atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x := B)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have u := t.const_mul ((r-s)^2)
  rw [mul_zero] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds u (Eventually.of_forall fun i => sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun i hi => energy_bound r s hi (x i) (h i))

end
end Theory.JacobiMoments
