import math.SymmetricPackets

/-!
# The maximal energy domain and unitary dynamics of independent bosons
-/
namespace Theory.SymmetricPackets
noncomputable section
open MeasureTheory Set Filter Topology SchrodingerMath
open scoped ENNReal InnerProductSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) {e : X → ℝ}
  (he : Measurable e)

def motion : Stone.Flow (Fock μ) :=
  Multiplier.flow (LinearIsometryEquiv.refl ℂ (Fock μ)) (measurable_total he)

def hamiltonian : Fock μ →ₗ.[ℂ] Fock μ := Stone.generator (motion μ he)

theorem self_adjoint : IsSelfAdjoint (hamiltonian μ he) :=
  Stone.self_adjoint (motion μ he)

theorem domain_dense : Dense ((hamiltonian μ he).domain : Set (Fock μ)) :=
  Stone.dense (motion μ he)

/-- Equality of the graph, including the converse. -/
theorem graph (u v : Fock μ) :
    (u,v) ∈ (hamiltonian μ he).graph ↔
      ⇑v =ᵐ[space μ] fun z => (total e z : ℂ) * u z :=
  Multiplier.graph (LinearIsometryEquiv.refl ℂ (Fock μ)) (measurable_total he) u v

/-- The sum has to be finite across all particle numbers. -/
theorem domain (u : Fock μ) :
    u ∈ (hamiltonian μ he).domain ↔
      (∑' n : ℕ, ∫⁻ x, ‖((∑ i, e (x i) : ℝ) : ℂ) * u (pack n x)‖ₑ ^ 2 ∂sector μ n) < ∞ := by
  have h : Measurable (fun z => (total e z : ℂ) * u z) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_total he)).mul (Lp.stronglyMeasurable u).measurable
  have m : u ∈ (hamiltonian μ he).domain ↔ MemLp (fun z => (total e z : ℂ) * u z) 2
      (space μ) := Multiplier.domain (LinearIsometryEquiv.refl ℂ (Fock μ)) (measurable_total he) u
  rw [m,square_sum μ h]
  simp_rw [total_pack]

theorem value (u : (hamiltonian μ he).domain) :
    ⇑(hamiltonian μ he u) =ᵐ[space μ] fun z => (total e z : ℂ) * u.val z :=
  (graph μ he _ _).mp ((hamiltonian μ he).mem_graph_iff.mpr ⟨u,rfl,rfl⟩)

theorem sector_energy (u : (hamiltonian μ he).domain) (n : ℕ) :
    ∀ᵐ x ∂sector μ n, (hamiltonian μ he u) (pack n x) =
      ((∑ i, e (x i) : ℝ) : ℂ) * u.val (pack n x) := by
  simpa only [total_pack] using lift_ae μ (value μ he u) n

theorem action (t : ℝ) (u : Fock μ) :
    ⇑((motion μ he).U t u) =ᵐ[space μ] fun z => Multiplier.phase (total e z) t * u z :=
  Multiplier.formula (LinearIsometryEquiv.refl ℂ (Fock μ)) (measurable_total he) t u

theorem sector_action (u : Fock μ) (n : ℕ) (t : ℝ) :
    ∀ᵐ x ∂sector μ n, ((motion μ he).U t u) (pack n x) =
      Multiplier.phase (∑ i, e (x i)) t * u (pack n x) := by
  simpa only [total_pack] using lift_ae μ (action μ he t u) n

theorem vacuum_ae :
    ⇑(vacuum μ) =ᵐ[space μ] (empty X).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

omit [MeasurableSpace X] in
theorem total_empty (z : Configuration X) (hz : z ∈ empty X) : total e z = 0 := by
  have l : z.labels = 0 := Multiset.card_eq_zero.mp hz
  simp [total,l]

theorem vacuum_energy : (vacuum μ,0) ∈ (hamiltonian μ he).graph := by
  rw [graph]
  filter_upwards [vacuum_ae μ,Lp.coeFn_zero ℂ 2 (space μ)] with z hv hz
  rw [hz,hv]
  by_cases h : z ∈ empty X
  · simp [total_empty (e:=e) z h]
  simp [h]

theorem vacuum_fixed (t : ℝ) : (motion μ he).U t (vacuum μ) = vacuum μ := by
  apply Lp.ext
  filter_upwards [vacuum_ae μ,action μ he t (vacuum μ)] with z hv hz
  rw [hz,hv]
  by_cases h : z ∈ empty X
  · simp [total_empty (e:=e) z h,Multiplier.phase]
  simp [h]

theorem positive (hn : ∀ x, 0 ≤ e x) (u : (hamiltonian μ he).domain) :
    0 ≤ (⟪u.val,hamiltonian μ he u⟫_ℂ).re := by
  have p (z : Configuration X) : 0 ≤ total e z := by
    obtain ⟨n,x,rfl⟩ := enumerate z
    rw [total_pack]
    exact Finset.sum_nonneg fun _ _ => hn _
  rw [L2.inner_def,← RCLike.re_to_complex,← integral_re (L2.integrable_inner _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [value μ he u] with z hz
  rw [RCLike.inner_apply,hz,mul_assoc,Complex.mul_conj,← Complex.ofReal_mul]
  exact mul_nonneg (p _) (Complex.normSq_nonneg _)

/-- The unit conversion h leaves the energy operator unchanged.
Physical time t corresponds to t/h in its unitary group. -/
def evolution (h : ℝ) : Stone.Flow (Fock μ) where
  U t := (motion μ he).U (t/h)
  zero u := by rw [zero_div,(motion μ he).zero]
  add t s u := by rw [add_div,(motion μ he).add]
  strong u := ((motion μ he).strong u).comp (continuous_id.div_const h)

theorem schrodinger (h : ℝ) (u : (hamiltonian μ he).domain) (t : ℝ) :
    HasDerivAt (fun s => (evolution μ he h).U s u.val)
      ((-Complex.I / (h:ℂ)) • (evolution μ he h).U t (hamiltonian μ he u)) t := by
  refine ((Stone.schrodinger (motion μ he) u (t/h)).scomp t
    ((hasDerivAt_id' t).div_const h)).congr_deriv ?_
  change (1/h) • (-Complex.I • (evolution μ he h).U t (hamiltonian μ he u)) = _
  rw [← smul_assoc,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,one_div,
    mul_comm,← div_eq_mul_inv]


end
end Theory.SymmetricPackets
