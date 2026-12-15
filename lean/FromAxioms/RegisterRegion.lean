import FromAxioms.QuantumTheory
import FromAxioms.AreaCapacity

/-!
# The capacity of a reconstructed register

Specify a code by preparations and a single normalized family of laboratory
effects. Only after choosing a reconstruction do we use density matrices.
The allowed transfers to a black hole remain a separate physical input.
-/
namespace FromAxioms.RegisterRegion

open Matrix ModelOperations QuantumTheory StateAutomorphisms StateEffects KadisonWigner
open AreaCapacity
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {N W : ℕ}

structure Code (O : Operations V) (W : ℕ) where
  x : Fin W → V
  prep : ∀ i, x i ∈ O.states
  e : Fin W → Module.Dual ℝ V
  test : ∀ j, e j ∈ O.effects
  normalized : ∀ v ∈ O.states, ∑ j, e j v = 1
  decodes : ∀ i j, e j (x i) = if i = j then 1 else 0

variable {O : Operations V} {C : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ}

theorem realized (h : Identifies O C) (c : Code O W) :
    ∃ E : Fin W → Matrix (Fin N) (Fin N) ℂ, (∀ j, Effect (E j)) ∧
      (∀ v ∈ O.states, ∀ j, ((C v * E j).trace).re = c.e j v) ∧
      ∀ i j, (C (c.x i) * E j).trace = if i = j then 1 else 0 := by
  choose E he eq using fun j => h.effect _ (c.test j)
  have odds_eq (v) (hv : v ∈ O.states) (j) : ((C v * E j).trace).re = c.e j v := by
    rw [eq j v hv, trace_mul_comm]
    rfl
  refine ⟨E, he, odds_eq, fun i j => ?_⟩
  have hi := (Capacity.trace_mul_posSemidef_nonneg _ _
    (h.states.mapsTo (c.prep i)).1 (he j).1).2
  apply Complex.ext
  · rw [odds_eq _ (c.prep i), c.decodes]
    split <;> simp
  · rw [hi]
    split <;> simp

theorem upper (h : Identifies O C) (c : Code O W) : W ≤ N := by
  obtain ⟨E, he, _, hit⟩ := realized h c
  exact Capacity.capacity_le_mixed (C ∘ c.x) E (fun i => (h.states.mapsTo (c.prep i)).1)
    (fun j => (he j).1) (fun i => (hit i i).trans (if_pos rfl))
    (fun i j hij => (hit i j).trans (if_neg hij))

theorem uniform (h : Identifies O C) (c : Code O W) (hw : 0 < W) :
    Shannon.shannon 1 (fun j => c.e j (∑ i, (1 / (W : ℝ)) • c.x i)) = Real.log W := by
  obtain ⟨E, _, he, hit⟩ := realized h c
  have hread := perfect_readout_states hw (C ∘ c.x) E
    (fun i => by simp [hit]) (fun i j hij => by simp [hit, hij])
  rw [Shannon.state_entropy_eq_shannon, record_entropy hw] at hread
  rw [← hread]
  congr 1
  funext j
  rw [map_sum, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    show (1 / (W : ℂ)) = ((1 / (W : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  exact congrArg ((1 / (W : ℝ)) * ·) (he _ (c.prep i) j).symm

theorem basis_state (i : Fin N) : basisP i ∈ densities (Fin N) := ketbra_mem (by simp)

theorem basis_effect (i : Fin N) : Effect (basisP i) := by
  refine ⟨(basis_state i).1, ?_⟩
  have eq : (∑ j ∈ Finset.univ.erase i, basisP j) = 1 - basisP i := by
    rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ i)]
    simp only [basisP_eq, Matrix.sum_single_one]
  rw [← eq]
  exact Matrix.posSemidef_sum _ fun j _ => (basis_state j).1

theorem full (h : Identifies O C) : Nonempty (Code O N) := by
  choose x hx ex using fun i => h.states.surjOn (basis_state i)
  choose e he ee using fun j => h.test _ (basis_effect (N := N) j)
  refine ⟨⟨x, hx, e, he, ?_, ?_⟩⟩
  · intro v hv
    simp_rw [fun j => ee j v hv]
    change ∑ j, (basisP j * C v).trace.re = 1
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
    simp only [basisP_eq, Matrix.sum_single_one, one_mul, (h.states.mapsTo hv).2, Complex.one_re]
  · intro i j
    rw [ee j _ (hx i), ex i]
    change (basisP j * basisP i).trace.re = _
    by_cases hij : i = j
    · subst j
      simp [basisP_eq]
    · simp [basisP_eq, hij, Ne.symm hij]

theorem one (h : Identifies O C) (hn : 1 ≤ N) : Nonempty (Code O 1) := by
  obtain ⟨x, hx, _⟩ := h.states.surjOn (basis_state ⟨0, hn⟩)
  obtain ⟨e, he, ee⟩ := h.test 1 ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩
  have unit (v) (hv : v ∈ O.states) : e v = 1 := by
    rw [ee v hv]
    change ((1 * C v).trace).re = 1
    rw [one_mul, (h.states.mapsTo hv).2, Complex.one_re]
  exact ⟨⟨fun _ => x, fun _ => hx, fun _ => e, fun _ => he, fun v hv => by simp [unit v hv],
    fun i j => by rw [unit x hx, if_pos (Subsingleton.elim i j)]⟩⟩

variable {F : ℕ → StateCount.System} {ops : Family F}
  (r : Reconstructed ops N) (hn : 1 ≤ N) (available : ∀ M : ℝ, Transfer M → Prop)

def region (r : Reconstructed ops N) (hn : 1 ≤ N) (available : ∀ M : ℝ, Transfer M → Prop) :
    Region where
  reads W := Nonempty (Code (ops N) W)
  one := r.elim fun _ h => one h hn
  available := available

theorem capacity : IsGreatest {w | (region r hn available).reads w} N := by
  obtain ⟨C,h⟩ := r
  exact ⟨full h, fun _ hcode => Nonempty.elim hcode (upper h)⟩

theorem area_bound {G ℏ A : ℝ} (hG : 0 < G) (hh : 0 < ℏ)
    (ha : Admissible (region r hn available) G ℏ A) :
    Real.log N ≤ A / (4 * (G * ℏ)) := by
  obtain ⟨n,hmax,bound⟩ := area_limited_information hG hh ha
  rw [← (capacity r hn available).unique hmax] at bound
  exact (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < N from hn))).2 bound

include r in
theorem record (c : Code (ops N) W) (hw : 0 < W) :
    Shannon.shannon 1 (fun j => c.e j (∑ i, (1 / (W : ℝ)) • c.x i)) = Real.log W :=
  r.elim fun _ h => uniform h c hw

end
end FromAxioms.RegisterRegion
