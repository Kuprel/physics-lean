import FromAxioms.Landauer

/-!
# Entropy cost of correlated finite baths at the Hawking temperature

Each step can use a different bath. Only the bath marginal is thermal.
The left-endpoint temperature gives a bound already at finite mesh.
-/
namespace FromAxioms.CorrelatedBath
open scoped ComplexOrder
open Matrix Composite Shannon Thermal Filter Topology Real
noncomputable section

def mutualInfo {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :=
  vonNeumann 1 (ptraceB ρ) + vonNeumann 1 (ptraceA ρ) - vonNeumann 1 ρ

/-- The cost and correlations here are measured in nats. -/
def Step (T loss gain corr : ℝ) : Prop :=
  ∃ (a b : ℕ) (E : Fin (b + 1) → ℝ)
    (ρ : Matrix (Fin a × Fin (b + 1)) (Fin a × Fin (b + 1)) ℂ)
    (U : unitaryGroup (Fin a × Fin (b + 1)) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ptraceA ρ = density E 1 T ∧
    let σ := U.val * ρ * star U.val
    loss = vonNeumann 1 (ptraceB ρ) - vonNeumann 1 (ptraceB σ) ∧
    gain = meanEnergy E (fun i => (ptraceA σ i i).re) - meanEnergy E (gibbs E 1 T) ∧
    corr = mutualInfo ρ

theorem cost {T loss gain corr : ℝ} (ht : 0 < T) (hs : Step T loss gain corr) :
    T * (loss - corr) ≤ gain := by
  obtain ⟨a,b,E,ρ,U,hρ,tr,bath,hl,hg,hc⟩ := hs
  let σ := U.val * ρ * star U.val
  have out := Capacity.unitary_keeps_states U.val ρ (Unitary.coe_star_mul_self U) hρ tr
  have hp : σ.PosSemidef := out.1
  have ht' : σ.trace = 1 := out.2.1
  have hu : vonNeumann 1 σ = vonNeumann 1 ρ := vonNeumann_unitary 1 hρ U
  have hb := quantum_gibbs_bound E one_pos ht (ptraceA_posSemidef hp)
    ((ptraceA_trace σ).trans ht')
  rw [hl,hc,hg,mutualInfo,bath]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) hb
  linarith only [hu, vonNeumann_subadd 1 one_pos hp ht']

def areaTerm (G h m : ℝ) := 4 * π * G * m^2 / h

theorem increment {G h m y loss corr : ℝ} (hG : 0 < G) (hh : 0 < h) (hm : 0 < m)
    (hs : Step (h / (8 * π * G * m)) loss (y - m) corr) :
    loss ≤ areaTerm G h y - areaTerm G h m + corr := by
  have ht : 0 < h / (8 * π * G * m) := by positivity
  apply sub_le_iff_le_add.mp
  apply le_of_mul_le_mul_left _ ht
  refine (cost ht hs).trans ?_
  unfold areaTerm
  field_simp
  nlinarith [sq_nonneg (y-m)]

/-- The variables S record the exterior entropy at successive cuts. -/
def Protocol (G h start finish drop budget : ℝ) : Prop :=
  ∃ (N : ℕ) (m S I : ℕ → ℝ), m 0 = start ∧ m N = finish ∧ S 0 - S N = drop ∧
    (∑ i ∈ Finset.range N, I i) ≤ budget ∧
    ∀ i < N, 0 < m i ∧ Step (h / (8 * π * G * m i)) (S i - S (i+1)) (m (i+1) - m i) (I i)

theorem finite {G h start finish drop budget : ℝ} (hG : 0 < G) (hh : 0 < h)
    (hp : Protocol G h start finish drop budget) :
    drop ≤ 4 * π * G * (finish^2 - start^2) / h + budget := by
  obtain ⟨N,m,S,I,rfl,rfl,rfl,hI,step⟩ := hp
  have bound := Finset.sum_le_sum (s := Finset.range N) fun i hi =>
    increment hG hh (step i (Finset.mem_range.mp hi)).1 (step i (Finset.mem_range.mp hi)).2
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => areaTerm G h (m i))] at bound
  have tel := Finset.sum_range_sub S N
  rw [Finset.sum_sub_distrib] at tel bound
  unfold areaTerm at bound
  rw [mul_sub, sub_div]
  linarith only [tel,bound,hI]

theorem limiting {G h start finish C D : ℝ} {loss corr : ℕ → ℝ} (hG : 0 < G) (hh : 0 < h)
    (hp : ∀ n, Protocol G h start finish (loss n) (corr n)) (hc : ∀ n, corr n ≤ C)
    (hl : Tendsto loss atTop (𝓝 D)) :
    D ≤ 4 * π * G * (finish^2 - start^2) / h + C :=
  le_of_tendsto hl (Eventually.of_forall fun n => (finite hG hh (hp n)).trans
    (add_le_add_right (hc n) _))

end
end FromAxioms.CorrelatedBath
