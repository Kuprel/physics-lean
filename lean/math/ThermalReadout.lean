import math.OperationalEntropy
import math.ModeCutoff

/-!
# Fixed tests for finite and infinite mode statistics

The basis test is chosen once at each dimension. All energies and
temperatures can then be handled by varying only the state. In the
limit the mean and entropy require estimates beyond pointwise convergence.
-/
namespace Theory.ThermalReadout
open Matrix StateCount QuantumTheory ModelOperations StateAutomorphisms
  KadisonWigner Thermal Filter Topology Real Shannon ModeCutoff
open scoped ComplexOrder
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V} {N : ℕ}
  {L : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ}

/-- A single normalized detector reads every finite probability law. -/
theorem basis (h : Identifies O L) :
    ∃ f : Fin N → Module.Dual ℝ V, (∀ j, f j ∈ O.effects) ∧
      (∀ x ∈ O.states, ∑ j, f j x = 1) ∧
      ∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        ∃ x ∈ O.states, ∀ i, f i x = p i := by
  obtain ⟨f,hf,read,norm⟩ := OperationalEntropy.measurement h basisP
    RegisterRegion.basis_effect (by simp only [basisP_eq,Matrix.sum_single_one])
  refine ⟨f,hf,fun x hx => (norm x hx).2.1, fun p hp one => ?_⟩
  obtain ⟨x,hx,eq⟩ := h.states.surjOn
    (show diagonal (fun i => (p i:ℂ)) ∈ densities (Fin N) from
      ⟨TraceDistance.real_diagonal_pos hp,
        by rw [trace_diagonal,← Complex.ofReal_sum,one,Complex.ofReal_one]⟩)
  refine ⟨x,hx,fun i => ?_⟩
  rw [read i x hx,eq,trace_mul_comm,basisP_eq,trace_single_mul]
  simp

theorem tables (h : Identifies O L) (hn : 0 < N) :
    ∃ f : Fin N → Module.Dual ℝ V, (∀ j, f j ∈ O.effects) ∧
      (∀ x ∈ O.states, ∑ j, f j x = 1) ∧
      ∀ (E : Fin N → ℝ) (k T : ℝ), ∃ x ∈ O.states, ∀ j, f j x = gibbs E k T j := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  obtain ⟨f,hf,norm,s⟩ := basis h
  exact ⟨f,hf,norm,fun E k T => s _ (fun i => (gibbs_pos E k T i).le) (gibbs_sum E k T)⟩

/-- Statistics in nats, with x the energy spacing divided by kT. -/
structure Statistics (x : ℝ) (p : ∀ n, Fin (n+1) → ℝ) : Prop where
  point : ∀ i : ℕ, Tendsto (fun n => p (i+n) ⟨i,by omega⟩) atTop (𝓝 (modeWeight x i))
  mean : Tendsto (fun n => ∑ j : Fin (n+1), (j:ℝ) * p n j) atTop (𝓝 (1/(exp x - 1)))
  entropy : Tendsto (fun n => shannon 1 (p n)) atTop
    (𝓝 (x * (1/(exp x-1)) - log (1-exp (-x))))
  bias : ∀ n, IsGreatest {r : ℝ | ∃ g : ℕ → ℝ, (∀ i, g i ∈ Set.Icc 0 1) ∧
    r = |(∑ j : Fin (n+1), p n j * g j) - ∑' i, modeWeight x i * g i|} (tail x n)
  mean_error : ∀ n, 1/(exp x-1) - (∑ j : Fin (n+1), (j:ℝ)*p n j) =
    (n+1:ℝ) * tail x n / (1-tail x n)
  entropy_error : ∀ n, (x * (1/(exp x-1)) - log (1-exp (-x))) - shannon 1 (p n) =
    x * ((n+1:ℝ)*tail x n / (1-tail x n)) - log (1-tail x n)

theorem statistics {ε k T : ℝ} (hx : 0 < ε/(k*T)) :
    Statistics (ε/(k*T)) (levels ε k T) := by
  refine ⟨modeWeight_eq_gibbs_limit ε k T hx,modeMean_eq_gibbs_limit ε k T hx,
    ?_,sharp hx,mean_error hx,?_⟩
  · rw [← (entropy hx).tsum_eq]
    exact entropy_limit hx
  · intro n
    rw [← (entropy hx).tsum_eq]
    exact entropy_error hx n

variable {F : ℕ → System} (ops : Family F)

/-- All spacings and temperatures share one sequence of detectors. -/
theorem realize (models : ∀ n, Reconstructed ops (n+1)) :
    ∃ f : ∀ n, Fin (n+1) → Module.Dual ℝ (F (n+1)).Space,
      (∀ n j, f n j ∈ (ops (n+1)).effects) ∧
      (∀ n, ∀ x ∈ (ops (n+1)).states, ∑ j, f n j x = 1) ∧
      ∀ (ε k T : ℝ), 0 < ε → 0 < k → 0 < T → ∃ a : ∀ n, (F (n+1)).Space,
        (∀ n, a n ∈ (ops (n+1)).states) ∧
        (∀ n j, f n j (a n) = levels ε k T n j) ∧
        Statistics (ε/(k*T)) (fun n j => f n j (a n)) := by
  choose L h using models
  choose f hf one read using fun n => tables (h n) (Nat.succ_pos n)
  refine ⟨f,hf,one,fun ε k T he hk ht => ?_⟩
  choose a ha eq using fun n => read n (fun i => (i:ℝ)*ε) k T
  exact ⟨a,ha,eq,(show (fun n j => f n j (a n)) = levels ε k T from
    funext fun n => funext (eq n)).symm ▸ statistics (by positivity : 0 < ε/(k*T))⟩

/-- A vanishing free-energy error suffices for convergence even when
the bounded readout changes with the cutoff. -/
theorem approximate {ε k T : ℝ} (he : 0 < ε) (hk : 0 < k) (ht : 0 < T)
    (p : ∀ n, Fin (n+1) → ℝ) (hp : ∀ n i, 0 ≤ p n i) (one : ∀ n, ∑ i, p n i = 1)
    (small : Tendsto (fun n =>
      let E := fun i : Fin (n+1) => (i:ℝ)*ε
      let q := levels ε k T n
      meanEnergy E (p n) - meanEnergy E q - T * (shannon k (p n) - shannon k q)) atTop (𝓝 0))
    (g : ℕ → ℕ → ℝ) (hg : ∀ n i, g n i ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => |(∑ i : Fin (n+1), p n i * g n i) -
      ∑' i, modeWeight (ε/(k*T)) i * g n i|) atTop (𝓝 0) := by
  have hi := (tail_limit (show 0 < ε/(k*T) by positivity)).add (small.div_const (2*k*T)).sqrt
  rw [zero_div,Real.sqrt_zero,add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun _ => abs_nonneg _) fun n => stability he hk ht n _ (hp n) (one n) _ (hg n)

end
end Theory.ThermalReadout
