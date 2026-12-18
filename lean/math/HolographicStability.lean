import math.HolographicReference
import math.EntropyRigidity
import math.StateAutomorphisms

/-!
# Testing recovery with a single state

Let V encode the logical system K into the erased region A and retained
region B. A small entropy defect at a reference state γ controls leakage
for any input ρ dominated by γ up to a factor. A strictly positive γ
therefore tests all inputs at once. The estimate includes the correlations
with an arbitrary external register and uses the same erased state for all
inputs.

We keep support conditions explicit. A real value of a relative entropy
is used only for a positive-weight term in an ensemble or after support
has been established.
-/

noncomputable section
namespace Theory.HolographicCode
open Matrix Holevo Composite ComplementRecovery Universal QuantumCode QuantumChannels
  TraceDistance RelativeEntropy ConditionalInformation Shannon
open scoped ComplexOrder Kronecker

variable {X K A B R : Type*} [Fintype X] [Fintype K] [DecidableEq K]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {V : Matrix (A × B) K ℂ} {γ σ : Matrix K K ℂ} {p : X → ℝ}
  {ρ : X → Matrix K K ℂ}

omit [Fintype A] [DecidableEq A] [DecidableEq K] [DecidableEq B] in
theorem lost_average (V : Matrix (A × B) K ℂ) (p : X → ℝ) (ρ : X → Matrix K K ℂ) :
    lost V (average p ρ) = average p (fun i => lost V (ρ i)) := by
  ext a b
  simp only [lost_entry,average,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    Matrix.sum_apply,Matrix.smul_apply]

omit [Fintype B] [DecidableEq A] [DecidableEq K] [DecidableEq B] in
theorem kept_average (V : Matrix (A × B) K ℂ) (p : X → ℝ) (ρ : X → Matrix K K ℂ) :
    kept V (average p ρ) = average p (fun i => kept V (ρ i)) := by
  simp only [kept,Stinespring.reduce]
  exact (evolve_average (block V) p ρ).symm

/-- The entropy defect of the mean splits into the mean defect, information
about the label in A, and information about the label lost on passage to B. -/
theorem defect_average (V : Matrix (A × B) K ℂ) (p : X → ℝ) (ρ : X → Matrix K K ℂ) :
    defect V (average p ρ) = (∑ i, p i * defect V (ρ i)) +
      chi p (fun i => lost V (ρ i)) + (chi p ρ - chi p (fun i => kept V (ρ i))) := by
  simp only [defect,chi,lost_average,kept_average,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

/-- Three nonnegative contributions for a state compared with a fixed
reference. The last difference is the data-processing loss on B. -/
def informationLoss (V : Matrix (A × B) K ℂ) (σ γ : Matrix K K ℂ) :=
  defect V σ + (relativeEntropy (lost V σ) (lost V γ)).toReal +
    ((relativeEntropy σ γ).toReal - (relativeEntropy (kept V σ) (kept V γ)).toReal)

theorem loss_average (V : Matrix (A × B) K ℂ) (hp : ∀ i, 0 ≤ p i)
    (hρ : ∀ i, (ρ i).PosSemidef) :
    defect V (average p ρ) = ∑ i, p i * informationLoss V (ρ i) (average p ρ) := by
  rw [defect_average,chi_relative hp (fun i => lost_pos V (hρ i)),chi_relative hp hρ,
    chi_relative hp (fun i => kept_pos V (hρ i))]
  simp only [informationLoss,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    lost_average,kept_average]

omit [DecidableEq A] in
theorem kept_loss (hv : Vᴴ * V = 1) (hs : σ.PosSemidef) (hg : γ.PosSemidef)
    (h : Supported σ γ) :
    Supported (kept V σ) (kept V γ) ∧
    (relativeEntropy (kept V σ) (kept V γ)).toReal ≤ (relativeEntropy σ γ).toReal := by
  have hs' := support_evolve (block V) h
  have le := kraus_data_processing (complete hv) hs hg
  rw [of_support h,of_support hs',EReal.coe_le_coe_iff] at le
  rw [kept,kept,Stinespring.reduce,Stinespring.reduce]
  refine ⟨hs',?_⟩
  change (relativeEntropy (evolve (block V) σ) (evolve (block V) γ)).toReal ≤ _
  rw [of_support h,of_support hs',EReal.toReal_coe,EReal.toReal_coe]
  exact le

theorem loss_bounds (hv : Vᴴ * V = 1) (hs : σ.PosSemidef) (ts : σ.trace = 1)
    (hg : γ.PosSemidef) (tg : γ.trace = 1) (h : Supported σ γ)
    (ha : Supported (lost V σ) (lost V γ)) :
    0 ≤ (relativeEntropy (lost V σ) (lost V γ)).toReal ∧
    defect V σ + (relativeEntropy (lost V σ) (lost V γ)).toReal ≤ informationLoss V σ γ := by
  constructor
  · have a := QuantumPinsker.pinsker (lost_pos V hs) (lost_pos V hg)
      ((lost_trace hv _).trans ts) ((lost_trace hv _).trans tg)
    rw [of_support ha,EReal.coe_le_coe_iff] at a
    rw [of_support ha,EReal.toReal_coe]
    exact le_trans (by positivity) a
  exact le_add_of_nonneg_right (sub_nonneg.mpr (kept_loss hv hs hg h).2)

theorem ensemble_bound (hv : Vᴴ * V = 1) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hρ : ∀ i, (ρ i).PosSemidef) (tr : ∀ i, (ρ i).trace = 1) (i : X) :
    p i * informationLoss V (ρ i) (average p ρ) ≤ defect V (average p ρ) := by
  rw [loss_average V hp hρ]
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  by_cases hz : p j = 0
  · simp [hz]
  have ha : Supported (lost V (ρ j)) (lost V (average p ρ)) := by
    rw [lost_average]
    exact support_average hp (fun l => lost_pos V (hρ l)) hz
  obtain ⟨a,b⟩ := loss_bounds hv (hρ j) (tr j) (average_pos hp hρ)
    (average_trace sp tr) (support_average hp hρ hz) ha
  exact mul_nonneg (hp j) ((add_nonneg (defect_nonneg hv (hρ j) (tr j)) a).trans b)

variable {q : ℝ}

/-- A positive substate can be completed to a two-member ensemble. -/
theorem substate (hs : σ.PosSemidef) (ts : σ.trace = 1) (tg : γ.trace = 1)
    (hq : 0 < q) (dom : (γ - q • σ).PosSemidef) :
    ∃ (w : Bool → ℝ) (s : Bool → Matrix K K ℂ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, (s i).PosSemidef) ∧ (∀ i, (s i).trace = 1) ∧
      average w s = γ ∧ w true = q ∧ s true = σ := by
  have t : (γ - q • σ).trace = ((1-q : ℝ) : ℂ) := by
    simp [trace_sub,tg,trace_smul,ts,Complex.real_smul]
  have ge : 0 ≤ 1-q := by
    have h := dom.trace_nonneg
    rw [t] at h
    exact (Complex.nonneg_iff.mp h).1
  obtain ⟨τ,hτ,tτ,e⟩ : ∃ τ : Matrix K K ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      (1-q) • τ = γ - q • σ := by
    rcases ge.eq_or_lt with z|h
    · refine ⟨σ,hs,ts,?_⟩
      rw [← z,zero_smul,zero_of_trace dom (by rw [t,← z,Complex.ofReal_zero])]
    refine ⟨(1-q)⁻¹ • (γ - q • σ),dom.smul (by positivity),?_,?_⟩
    · rw [trace_smul,t,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast h.ne')]
    exact smul_inv_smul₀ h.ne' _
  refine ⟨fun i => if i then q else 1-q,fun i => if i then σ else τ,?_,?_,?_,?_,?_,rfl,rfl⟩
  · rintro (_|_) <;> first | exact ge | exact hq.le
  · simp
  · rintro (_|_) <;> first | exact hτ | exact hs
  · rintro (_|_) <;> first | exact tτ | exact ts
  simp [average,e]

/-- If γ contains σ with weight q, its entropy defect controls the
corresponding weighted contribution for σ alone. -/
theorem dominated (hv : Vᴴ * V = 1) (hs : σ.PosSemidef) (ts : σ.trace = 1) (tg : γ.trace = 1)
    (hq : 0 < q) (dom : (γ - q • σ).PosSemidef) :
    Supported σ γ ∧ Supported (lost V σ) (lost V γ) ∧ q * informationLoss V σ γ ≤ defect V γ := by
  obtain ⟨w,s,hw,tw,ps,t,e,a,b⟩ := substate hs ts tg hq dom
  have h : w true ≠ 0 := by rw [a]; exact hq.ne'
  have la := support_average hw (fun i => lost_pos V (ps i)) h
  rw [← lost_average] at la
  simpa only [e,a,b] using And.intro (support_average hw ps h)
    (And.intro la (ensemble_bound hv hw tw ps t true))

theorem dominates (hs : σ.PosSemidef) (ts : σ.trace = 1) (hq : 0 < q)
    (floor : (γ - q • (1 : Matrix K K ℂ)).PosSemidef) : (γ - q • σ).PosSemidef := by
  have a := floor.add ((StateAutomorphisms.complement_density ⟨hs,ts⟩).smul hq.le)
  rwa [smul_sub,sub_add_sub_cancel] at a

/-- One reference tests every logical state, with no commutativity
between that state and the reference. -/
theorem control (hv : Vᴴ * V = 1) (hs : σ.PosSemidef) (ts : σ.trace = 1)
    (hg : γ.PosSemidef) (tg : γ.trace = 1) (hq : 0 < q)
    (floor : (γ - q • (1 : Matrix K K ℂ)).PosSemidef) :
    q * defect V σ ≤ defect V γ := by
  obtain ⟨h,a,b⟩ := dominated hv hs ts tg hq (dominates hs ts hq floor)
  have ⟨c,d⟩ := loss_bounds hv hs ts hg tg h a
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right c).trans d) hq.le).trans b

/-- Exact reconstruction of all logical operators is certified by a
single entropy equality at any state with a positive spectral floor. -/
theorem faithful_criterion [Nonempty K] (hv : Vᴴ * V = 1)
    (hg : γ.PosSemidef) (tg : γ.trace = 1) (hq : 0 < q)
    (floor : (γ - q • (1 : Matrix K K ℂ)).PosSemidef) :
    Reconstructs V ↔ defect V γ = 0 := by
  rw [← criterion hv]
  constructor
  · intro h
    exact sub_eq_zero.mpr (entropy hv h hg tg).symm
  intro zero
  apply (reference_criterion hv).mpr
  have h := control hv (flat_pos K) (flat_trace K) hg tg hq floor
  rw [zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h hq)
    (defect_nonneg hv (flat_pos K) (flat_trace K))


variable [Fintype R] [DecidableEq R]

/-- Information escaping to A is measured against one and the same state
of A for all inputs. The comparison also keeps the external reference. -/
theorem pure_leakage (hv : Vᴴ * V = 1) (hg : γ.PosSemidef) (tg : γ.trace = 1)
    (hq : 0 < q) (floor : (γ - q • (1 : Matrix K K ℂ)).PosSemidef)
    {ψ : K × R → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    relativeEntropy (joint V ψ) (ptraceA (ketbra ψ ψ) ⊗ₖ lost V γ) ≤
      ↑(defect V γ / q) := by
  have hs := ptraceB_posSemidef (ketbra_posSemidef ψ)
  have ts := (ptraceB_trace (ketbra ψ ψ)).trans ((ketbra_trace ψ ψ).trans hψ)
  obtain ⟨h,a,b⟩ := dominated hv hs ts tg hq (dominates hs ts hq floor)
  have k := (loss_bounds hv hs ts hg tg h a).2
  have ht := le_trans (mul_le_mul_of_nonneg_left k hq.le) b
  rw [← joint_reference hv,MutualDivergence.product_chain (joint_pos V ψ)
    (ptraceB_posSemidef (joint_pos V ψ)) (lost_pos V hg),RelativeEntropy.self,zero_add,
    joint_lost,← defect_eq hv,of_support a,← EReal.coe_add,EReal.coe_le_coe_iff,
    le_div_iff₀' hq]
  rwa [of_support a,EReal.toReal_coe] at ht

/-- The logical input can be correlated with an arbitrary reference. -/
def leak (V : Matrix (A × B) K ℂ) (ω : Matrix (K × R) (K × R) ℂ) : Matrix (R × A) (R × A) ℂ :=
  Matrix.of fun i j =>
    lost V (ω.submatrix (fun k => (k,i.1)) (fun k => (k,j.1))) i.2 j.2

variable {D : Type*} [Fintype D] [DecidableEq D]

private def drop (R A : Type*) [DecidableEq R] [DecidableEq A] (d : D) :
    Matrix (R × A) ((R × D) × A) ℂ :=
  Matrix.of fun i j => if ((i.1,d),i.2) = j then 1 else 0

private theorem drop_sum : ∑ d : D, (drop R A d)ᴴ * drop R A d = 1 := by
  ext ⟨⟨r,d⟩,a⟩ ⟨⟨s,e⟩,b⟩
  simp [drop,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,ite_and,apply_ite,
    eq_comm,Fintype.sum_prod_type]
  split_ifs <;> simp_all

private theorem drop_apply (T : Matrix ((R × D) × A) ((R × D) × A) ℂ)
    (r s : R) (a b : A) :
    evolve (drop R A) T (r,a) (s,b) = ∑ d, T ((r,d),a) ((s,d),b) := by
  simp [evolve,drop,Matrix.sum_apply,Matrix.mul_apply,apply_ite]

private def regroup (φ : (K × R) × D → ℂ) (x : K × R × D) := φ ((x.1,x.2.1),x.2.2)

omit [DecidableEq K] [DecidableEq R] [DecidableEq D] in
private theorem regroup_norm (φ : (K × R) × D → ℂ) :
    star (regroup φ) ⬝ᵥ regroup φ = star φ ⬝ᵥ φ := by
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,regroup]

omit [DecidableEq K] [DecidableEq B] in
private theorem drop_leak (V : Matrix (A × B) K ℂ) (φ : (K × R) × D → ℂ) :
    evolve (drop R A) (joint V (regroup φ)) = leak V (ptraceB (ketbra φ φ)) := by
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [drop_apply,leak,Matrix.of_apply,lost_entry]
  have e : (ptraceB (ketbra φ φ)).submatrix (fun k => (k,r)) (fun k => (k,s)) =
      ∑ d, ketbra (column (regroup φ) (r,d)) (column (regroup φ) (s,d)) := by
    ext i j
    rw [submatrix_apply,ptraceB_apply,Matrix.sum_apply]
    rfl
  simp only [e,Matrix.mul_sum,trace_sum,joint_entry,lost_entry]

omit [DecidableEq K] in
private theorem drop_product (φ : (K × R) × D → ℂ) (τ : Matrix A A ℂ) :
    evolve (drop R A) (ptraceA (ketbra (regroup φ) (regroup φ)) ⊗ₖ τ) =
      ptraceA (ptraceB (ketbra φ φ)) ⊗ₖ τ := by
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [drop_apply]
  simp only [kronecker_apply,ptraceA_apply,ptraceB_apply,← Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl


variable {ω : Matrix (K × R) (K × R) ℂ}

omit [DecidableEq R] [DecidableEq A] [DecidableEq B] [Fintype R] in
theorem leak_reference (hv : Vᴴ * V = 1) (ω : Matrix (K × R) (K × R) ℂ) :
    ptraceB (leak V ω) = ptraceA ω := by
  ext i j
  rw [ptraceB_apply,ptraceA_apply]
  exact lost_trace hv (ω.submatrix (fun k => (k,i)) (fun k => (k,j)))

theorem leak_pos (V : Matrix (A × B) K ℂ) (hp : ω.PosSemidef) (ht : ω.trace = 1) :
    (leak V ω).PosSemidef := by
  obtain ⟨φ,_,rfl⟩ := Entanglement.purification hp ht
  rw [← drop_leak]
  exact evolve_pos _ (joint_pos V _)

/-- A uniform bound on distinguishability from a fixed replacement
channel, including arbitrary mixed and entangled reference inputs. -/
theorem leakage (hv : Vᴴ * V = 1) (hg : γ.PosSemidef) (tg : γ.trace = 1)
    (hq : 0 < q) (floor : (γ - q • (1 : Matrix K K ℂ)).PosSemidef)
    (hp : ω.PosSemidef) (ht : ω.trace = 1) :
    relativeEntropy (leak V ω) (ptraceA ω ⊗ₖ lost V γ) ≤ ↑(defect V γ / q) := by
  obtain ⟨φ,n,rfl⟩ := Entanglement.purification hp ht
  have h := pure_leakage (R := R × K × R) hv hg tg hq floor ((regroup_norm φ).trans n)
  rw [← drop_leak,← drop_product]
  exact (kraus_data_processing drop_sum (joint_pos V _)
    ((ptraceA_posSemidef (ketbra_posSemidef _)).kronecker (lost_pos V hg))).trans h

/-- The trace-distance estimate is independent of the size of the
reference. The distance is half the trace norm of the difference. -/
theorem leakage_distance (hv : Vᴴ * V = 1) (hg : γ.PosSemidef) (tg : γ.trace = 1)
    (hq : 0 < q) (floor : (γ - q • (1 : Matrix K K ℂ)).PosSemidef)
    (hp : ω.PosSemidef) (ht : ω.trace = 1) :
    2 * (distance (leak_pos V hp ht)
      ((ptraceA_posSemidef hp).kronecker (lost_pos V hg)))^2 ≤ defect V γ / q := by
  have t : (leak V ω).trace = 1 := by
    rw [← ptraceB_trace,leak_reference hv,ptraceA_trace,ht]
  have u : (ptraceA ω ⊗ₖ lost V γ).trace = 1 := by
    rw [trace_kronecker,ptraceA_trace,lost_trace hv,ht,tg,one_mul]
  exact EReal.coe_le_coe_iff.mp ((QuantumPinsker.pinsker _ _ t u).trans
    (leakage hv hg tg hq floor hp ht))

/-- The retained relative entropy against γ can decrease by at most
the same amount. Both values are finite on this domain. -/
theorem relative_loss (hv : Vᴴ * V = 1) (hs : σ.PosSemidef) (ts : σ.trace = 1)
    (hg : γ.PosSemidef) (tg : γ.trace = 1) (hq : 0 < q)
    (floor : (γ - q • (1 : Matrix K K ℂ)).PosSemidef) :
    Supported σ γ ∧ Supported (kept V σ) (kept V γ) ∧
      (relativeEntropy σ γ).toReal - (relativeEntropy (kept V σ) (kept V γ)).toReal ∈
        Set.Icc 0 (defect V γ / q) := by
  obtain ⟨h,a,b⟩ := dominated hv hs ts tg hq (dominates hs ts hq floor)
  obtain ⟨k,e⟩ := kept_loss hv hs hg h
  have d := add_nonneg (defect_nonneg hv hs ts) (loss_bounds hv hs ts hg tg h a).1
  refine ⟨h,k,sub_nonneg.mpr e,(le_div_iff₀' hq).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left d) hq.le).trans b

end Theory.HolographicCode
end
