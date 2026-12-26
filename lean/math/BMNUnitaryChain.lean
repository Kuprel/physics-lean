import math.BMNUnitaryContact
import math.BMNMatch
import math.BMNModesMixing

/-!
# A matrix limit for the cyclic chain at fixed bandwidth
-/
namespace Theory.PlaneWave.Comparison
noncomputable section
set_option autoImplicit false

open Matrix Real Filter Topology
variable {J M m n : ℕ}

def leading (g : ℝ) (n : ℕ) := g*(n:ℝ)^2 - g^2*n^4/4

def traceRate (g : ℝ) (m n : ℕ) :=
  if m = n then Modes.shift g n else -(g^2*(m:ℝ)^2*n^2)

theorem rate_symmetric (g : ℝ) (m n : ℕ) : traceRate g m n = traceRate g n m := by
  by_cases e : m = n
  · rw [e]
  rw [traceRate,traceRate,ite_eq_right e,ite_eq_right (Ne.symm e)]
  ring

theorem chain_rate (m n : ℕ) (g : ℝ) :
    Tendsto (fun J : ℕ => J*(amplitude J m n g - if m = n then leading g n else 0))
      atTop (𝓝 (traceRate g m n)) := by
  by_cases e : m = n
  · subst m
    simp only [traceRate,ite_true]
    have a := ((first_rate n).const_mul g).add ((second_cancellation n).const_mul (g^2))
    rw [mul_zero,add_zero,show g*(-2*(n:ℝ)^2) = Modes.shift g n by unfold Modes.shift; ring] at a
    apply a.congr'
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*n)] with J hJ hn
    simp only [trace_diag hJ hn,quadratic,leading]
    ring
  simp only [traceRate,ite_eq_right e]
  have c (i : ℕ) : Tendsto (fun J => cos (angle J i)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto _).comp (angle_zero i)
  have a := ((((spacing_scaled.mul (first_limit m)).mul (first_limit n)).mul
    (c m)).mul (c n)).const_mul (-g^2)
  simp only [one_mul,mul_one] at a
  rw [show -(g^2*(m:ℝ)^2*n^2) = -g^2*((m:ℝ)^2*n^2) by ring]
  apply a.congr'
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*m),
    eventually_ge_atTop (2*n)] with J hJ hm hn
  simp only [contact_formula hJ hm hn,ite_eq_right e,spacing]
  ring

/-- Compression to a fixed low-mode sector. In the limit 2M ≤ J holds. -/
def particle (M J : ℕ) (g : ℝ) : Operator M :=
  of fun i j => (if i = j then (2:ℝ) else 0) + amplitude J i.val j.val g

def plane (M : ℕ) (g : ℝ) : Operator M := diagonal fun i => 2 + leading g i.val

def interaction (M : ℕ) (g : ℝ) : Operator M :=
  of fun i j => traceRate g i.val j.val

theorem matrix_limit {α : Type*} {l : Filter α} {f : α → Operator M} {A : Operator M}
    (h : ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (A i j))) : Tendsto f l (𝓝 A) := by
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h i))

theorem particle_rate (M : ℕ) (g : ℝ) :
    Tendsto (fun J : ℕ => (J:ℝ) • (particle M J g - plane M g))
      atTop (𝓝 (interaction M g)) := by
  apply matrix_limit
  intro i j
  apply (chain_rate i.val j.val g).congr'
  refine Eventually.of_forall fun J => ?_
  by_cases e : i = j
  · subst i
    simp only [Matrix.smul_apply,Matrix.sub_apply,particle,of_apply,plane,diagonal_apply,ite_true,
      smul_eq_mul,add_sub_add_left_eq_sub]
  simp [particle,plane,e,show i.val ≠ j.val from fun h => e (Fin.ext h)]

end
end Theory.PlaneWave.Comparison
