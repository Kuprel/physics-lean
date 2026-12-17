import FromAxioms.OperationalEntropy
import FromAxioms.RegisterRegion

/-! # Realizing the Gibbs cutoff sequence on reconstructed systems

This constructs preparations. It makes no assertion of equilibration for
an arbitrary physical process.
-/
namespace FromAxioms.ThermalReadout
open Matrix StateCount Laboratory QuantumTheory ModelOperations StateAutomorphisms
  KadisonWigner Reconstruction Thermal Filter

variable {F : ℕ → System} {I G H : Type*} [Group G] [Group H] (E : Experiments F I G H)
local notation "O" => observed E.m.D

/-- Every finite Gibbs table can be read out by a normalized basis test. -/
theorem finite {N : ℕ} (hn : 1 ≤ N) (energy : Fin N → ℝ) (k T : ℝ) :
    ∃ a ∈ (O N).states, ∃ f : Fin N → Module.Dual ℝ (F N).Space,
      (∀ j, f j ∈ (O N).effects) ∧ (∀ v ∈ (O N).states, ∑ j, f j v = 1) ∧
      ∀ j, f j a = gibbs energy k T j := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  obtain ⟨C,h⟩ := OperationalEntropy.coordinates E hn
  obtain ⟨a,ha,eq⟩ := h.states.surjOn (show density energy k T ∈ densities (Fin N)
    from density_state energy k T)
  choose f hf read using fun j => h.test _ (RegisterRegion.basis_effect (N := N) j)
  refine ⟨a,ha,f,hf,?_,?_⟩
  · intro v hv
    simp_rw [fun j => read j v hv]
    change ∑ j, (basisP j * C v).trace.re = 1
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
    simp only [basisP_eq, Matrix.sum_single_one, one_mul, (h.states.mapsTo hv).2, Complex.one_re]
  · intro j
    rw [read j a ha,eq]
    change (basisP j * density energy k T).trace.re = _
    simp [basisP_eq,trace_single_mul,density]

/-- One sequence gives both the individual probabilities and the occupation
mean. The mean uses its own limit theorem since occupation is unbounded. -/
theorem occupation {ε k T : ℝ} (he : 0 < ε) (hk : 0 < k) (ht : 0 < T) :
    ∃ (a : ∀ N, (F (N+1)).Space)
      (f : ∀ N, Fin (N+1) → Module.Dual ℝ (F (N+1)).Space),
      (∀ N, a N ∈ (O (N+1)).states ∧ (∀ j, f N j ∈ (O (N+1)).effects) ∧
        (∀ v ∈ (O (N+1)).states, ∑ j, f N j v = 1) ∧
        ∀ j, f N j (a N) = gibbs (fun m : Fin (N+1) => (m : ℝ) * ε) k T j) ∧
      (∀ n, Tendsto (fun N => f (n+N) ⟨n, by omega⟩ (a (n+N))) atTop
        (nhds (modeWeight (ε / (k * T)) n))) ∧
      Tendsto (fun N => ∑ j : Fin (N+1), (j : ℝ) * f N j (a N)) atTop
        (nhds (1 / (Real.exp (ε / (k * T)) - 1))) := by
  have hx : 0 < ε / (k * T) := by positivity
  choose a ha out using fun N : ℕ => finite E (Nat.succ_pos N)
    (fun m : Fin (N+1) => (m : ℝ) * ε) k T
  choose f hf norm eq using out
  refine ⟨a,f,fun N => ⟨ha N,hf N,norm N,eq N⟩,?_,?_⟩
  · intro n
    exact (modeWeight_eq_gibbs_limit ε k T hx n).congr fun N => (eq _ _).symm
  · refine (modeMean_eq_gibbs_limit ε k T hx).congr fun N => ?_
    exact Finset.sum_congr rfl fun j _ => by rw [eq]

end FromAxioms.ThermalReadout
