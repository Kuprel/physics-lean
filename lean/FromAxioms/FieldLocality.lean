import FromAxioms.PhysicalConsequences
import FromAxioms.LocalPairs
import FromAxioms.LabInterference

/-!
# Spacelike locality from binary field experiments

The field clause of A20 compares readings before and after a controllable
change. It asks for a link only if the readings differ. A21 bounds these
same links. Neither premise mentions a commutator or an exchange sign.
-/
namespace FromAxioms
noncomputable section
open SourceNode PremiseLinks LabInterference LocalPairs
open scoped NNReal

namespace FieldLocality

/-- The ports can stand for extended regions. The time and distance
entries for two ports bound the allowed endpoints of a link. Records
compare a binary probability with and without a local intervention,
with no selection of outcomes at the sending port. -/
structure Experiment (Frame Site Link : Type*) where
  dt : Frame → Link → ℝ
  dist : Frame → Link → ℝ≥0
  elapsed : Frame → Site → Site → ℝ
  gap : Frame → Site → Site → ℝ≥0
  records : Site → Site → Set (ℝ × ℝ)

variable {Frame Site Link E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Local reversible operations on a common domain, possibly incomplete. -/
structure Controls (Site E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  gates : Site → Set (E ≃ₗ[ℂ] E)
  iso : ∀ p, ∀ U ∈ gates p, preserves U

def phase (V : E ≃ₗ[ℂ] E) (z : ℂ) (x : E) : ℝ :=
  (4 * ‖x‖^2)⁻¹ * ‖x + z • V x‖^2

theorem phase_bounds {V : E ≃ₗ[ℂ] E} (hv : preserves V) {z : ℂ}
    (hz : z = 1 ∨ z = Complex.I) {x : E} (hx : x ≠ 0) :
    phase V z x ∈ Set.Icc (0 : ℝ) 1 := by
  have hz' : ‖z‖ = 1 := by rcases hz with rfl | rfl <;> simp
  have h := norm_add_le x (z • V x)
  rw [norm_smul,hz',one_mul,lengths hv] at h
  have pos := norm_pos_iff.mpr hx
  unfold phase
  refine ⟨by positivity,?_⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < 4 * ‖x‖^2),mul_one]
  nlinarith [norm_nonneg (x + z • V x)]

variable (T : Experiment Frame Site Link) (K : Controls Site E)

def Connects (p q : Site) : Prop :=
  ∃ l, ∀ i, T.dt i l ≤ T.elapsed i p q ∧ T.gap i p q ≤ T.dist i l

/-- A single frame outside the forward cone suffices. -/
def Outside (c : ℝ) (p q : Site) : Prop :=
  ∃ i, c * T.elapsed i p q < (T.gap i p q : ℝ)

/-- The remote phase experiment has a physical binary implementation.
Use the same yes test for the two settings on the left. -/
theorem read_phase {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} (D : Port O)
    {V : E ≃ₗ[ℂ] E} {x : E} {z : ℂ} (hv : preserves V)
    (hx : x ≠ 0) (hz : z = 1 ∨ z = Complex.I) :
    ∃ a ∈ O.states, D.C a = output x (z • V x) ∧ D.yes a = phase V z x := by
  have one : ‖z‖ = 1 := by rcases hz with rfl | rfl <;> simp
  obtain ⟨a,ha,h⟩ := realization D hx (show ‖z • V x‖ = ‖x‖ by
    rw [norm_smul,one,one_mul,lengths hv])
  exact ⟨a,ha,h,frequency D ha h⟩

end FieldLocality

open FieldLocality
variable {Frame Site Link E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Experiment Frame Site Link) (K : Controls Site E)

/-- A20, field experiments. A changed binary probability is a controlled
influence between the ports. This includes both phase settings for the
specified local unitaries. One link has to work in all frames. -/
def SourceNode.A20.field : Prop :=
  (∀ p q, ∀ r ∈ T.records p q, r.1 ≠ r.2 → Connects T p q) ∧
  ∀ p q, ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, ∀ x : E, x ≠ 0 →
    ∀ z : ℂ, z = 1 ∨ z = Complex.I → phase V z (U x) ≠ phase V z x → Connects T p q

namespace FieldLocality

/-- A contrast in either component of a complex expectation can be
detected using a binary frequency. The factors of the input norm cancel. -/
theorem no_signal_of_phases {U V : E ≃ₗ[ℂ] E} (hu : preserves U) (hv : preserves V)
    (same : ∀ x : E, x ≠ 0 → ∀ z : ℂ, z = 1 ∨ z = Complex.I →
      phase V z (U x) = phase V z x) : NoSignal U V.toLinearMap := by
  intro x
  by_cases h : x = 0
  · simp [h]
  have component (z : ℂ) (hz : z = 1 ∨ z = Complex.I) :
      (z * inner ℂ (U x) (V (U x))).re = (z * inner ℂ x (V x)).re := by
    have norm : ‖z‖ = 1 := by rcases hz with rfl | rfl <;> simp
    have e := same x h z hz
    rw [phase,phase,lengths hu] at e
    have hp := norm_pos_iff.mpr h
    have k := mul_left_cancel₀ (by positivity : (4 * ‖x‖^2)⁻¹ ≠ 0) e
    simp only [norm_add_sq (𝕜 := ℂ),inner_smul_right,norm_smul,norm,
      one_mul,lengths hv,lengths hu,RCLike.re_to_complex] at k
    linarith
  change inner ℂ (U x) (V (U x)) = inner ℂ x (V x)
  apply Complex.ext
  · simpa using component 1 (Or.inl rfl)
  · simpa only [Complex.I_mul_re,neg_inj] using component Complex.I (Or.inr rfl)

/-- The changed-expectation link once required by the unitary proof. -/
theorem detected (record : A20.field T K) (p q : Site)
    (U) (hu : U ∈ K.gates p) (V) (hv : V ∈ K.gates q)
    (change : ¬ NoSignal U V.toLinearMap) : Connects T p q := by
  by_contra missing
  exact change (no_signal_of_phases (K.iso _ _ hu) (K.iso _ _ hv)
    fun x hx z hz => Classical.byContradiction fun ne => missing (record.2 p q U hu V hv x hx z hz ne))

def Observables (p : Site) (A : Module.End ℂ E) : Prop :=
  generates ((fun U : E ≃ₗ[ℂ] E => U.toLinearMap) '' K.gates p) A

/-- No choice of a finite Kraus rank or a tensor decomposition of the
Hilbert space is required. The sum includes every outcome. -/
def Complete {ι : Type*} (L : ι → Module.End ℂ E) : Prop :=
  ∀ x y, HasSum (fun i => inner ℂ (L i x) (L i y)) (inner ℂ x y)

theorem unchanged {ι : Type*} (L : ι → Module.End ℂ E) (h : Complete L)
    (B : Module.End ℂ E) (comm : ∀ i, L i * B = B * L i) (x y : E) :
    HasSum (fun i => inner ℂ (L i x) (B (L i y))) (inner ℂ x (B y)) := by
  have eq (i) : L i (B y) = B (L i y) := LinearMap.congr_fun (comm i) y
  simpa only [eq] using h x (B y)

/-- Consequences for one ordered pair of regions. The adjoint in the
weak-limit argument only needs to act on the common field domain. -/
structure Local (p q : Site) : Prop where
  binary : ∀ r ∈ T.records p q, r.1 = r.2
  fringe : ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, ∀ x : E, x ≠ 0 →
    ∀ z : ℂ, z = 1 ∨ z = Complex.I → phase V z (U x) = phase V z x
  steady : ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, NoSignal U V.toLinearMap
  commute : ∀ A B C : Module.End ℂ E, Observables K p A → Observables K q B →
    (∀ u v, inner ℂ u (B v) = inner ℂ (C u) v) → A * B = B * A

/-- Unconditioned local operations preserve every remote matrix element. -/
theorem Local.marginal {T : Experiment Frame Site Link} {K : Controls Site E} {p q : Site}
    (loc : Local T K p q) {ι : Type*} (L : ι → Module.End ℂ E)
    (hl : ∀ i, Observables K p (L i)) (h : Complete L)
    (B C : Module.End ℂ E) (hb : Observables K q B)
    (adj : ∀ u v, inner ℂ u (B v) = inner ℂ (C u) v) (x y : E) :
    HasSum (fun i => inner ℂ (L i x) (B (L i y))) (inner ℂ x (B y)) :=
  unchanged L h B (fun i => loc.commute _ _ _ (hl i) hb adj) x y

theorem local_of_no_link (record : A20.field T K) {p q : Site} (none : ¬ Connects T p q) :
    Local T K p q := by
  have h : ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, NoSignal U V.toLinearMap :=
    fun U hu V hv => Classical.byContradiction fun bad => none (detected T K record p q U hu V hv bad)
  have comm (A B C : Module.End ℂ E) (ha : Observables K p A) (hb : Observables K q B)
      (adj : ∀ u v, inner ℂ u (B v) = inner ℂ (C u) v) : A * B = B * A := by
    apply LocalPairs.remote (K.gates p)
      ((fun V : E ≃ₗ[ℂ] E => V.toLinearMap) '' K.gates q) (K.iso p) _ ha hb adj
    rintro U hu _ ⟨V,hv,rfl⟩
    exact h U hu V hv
  refine ⟨fun r hr => Classical.byContradiction fun ne => none (record.1 _ _ _ hr ne),?_,h,comm⟩
  · exact fun U hu V hv x hx z hz => Classical.byContradiction fun ne => none (record.2 _ _ U hu V hv x hx z hz ne)

/-- One common speed works for all controls, tests and input vectors. -/
theorem spacelike_commutation (forward : A20 T.dt) (record : A20.field T K)
    (speed : A21 T.dt T.dist) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (T.dist i l : ℝ) ≤ c * T.dt i l) ∧
    ∀ p q, Outside T c p q → Local T K p q := by
  obtain ⟨c,hc,bound⟩ := PhysicalConsequences.forward_cone _ _ forward speed
  refine ⟨c,hc,bound,?_⟩
  rintro p q ⟨i,far⟩
  apply local_of_no_link T K record
  rintro ⟨l,hit⟩
  exact far.not_ge ((show (T.gap i p q : ℝ) ≤ T.dist i l from (hit i).2).trans
    ((bound i l).trans (mul_le_mul_of_nonneg_left (hit i).1 hc.le)))

section Algebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Site → Type*} [∀ p, CStarAlgebra (A p)]
    (ρ : ∀ p, A p →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A local algebra's unitary group acts on the same Hilbert space as
the other regions. No tensor factorization is imposed. -/
def act (p : Site) (u : unitary (A p)) : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨ρ p u, by
    have h := Unitary.mem_iff.mp u.2
    exact Unitary.mem_iff.mpr ⟨by rw [← map_star, ← map_mul, h.1, map_one],
      by rw [← map_star, ← map_mul, h.2, map_one]⟩⟩

def controls : Controls Site H where
  gates p := Set.range fun u => (act ρ p u).toLinearEquiv
  iso p U h := by
    obtain ⟨u,rfl⟩ := h
    exact (act ρ p u).inner_map_map

/-- Generation is a consequence of the complex span theorem for
unitaries, for every represented unital C*-algebra. -/
theorem generates_algebra (p : Site) (a : A p) :
    Observables (controls ρ) p (ρ p a).toLinearMap := by
  refine ⟨fun _ => (ρ p a).toLinearMap,fun _ => ?_,fun _ _ => tendsto_const_nhds⟩
  have ha : a ∈ Submodule.span ℂ (unitary (A p) : Set (A p)) := by
    rw [CStarAlgebra.span_unitary]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    exact ⟨(act ρ p ⟨x,hx⟩).toLinearEquiv,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

/-- The entire algebras commute. The same bound also controls every
complete local instrument, including ones with infinitely many outcomes. -/
theorem field_algebras (forward : A20 T.dt) (record : A20.field T (controls ρ))
    (speed : A21 T.dt T.dist) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (T.dist i l : ℝ) ≤ c * T.dt i l) ∧
    ∀ p q, Outside T c p q →
      (∀ a b, (ρ p a).toLinearMap * (ρ q b).toLinearMap =
        (ρ q b).toLinearMap * (ρ p a).toLinearMap) ∧
      ∀ {ι : Type*} (L : ι → A p), Complete (fun i => (ρ p (L i)).toLinearMap) →
        ∀ b x y, HasSum (fun i => inner ℂ (ρ p (L i) x) (ρ q b (ρ p (L i) y)))
          (inner ℂ x (ρ q b y)) := by
  obtain ⟨c,hc,bound,loc⟩ := spacelike_commutation T _ forward record speed
  refine ⟨c,hc,bound,fun p q far => ?_⟩
  have comm (a : A p) (b : A q) := (loc p q far).commute _ _
    (ContinuousLinearMap.adjoint (ρ q b)).toLinearMap (generates_algebra ρ p a)
    (generates_algebra ρ q b) (fun u v => (ContinuousLinearMap.adjoint_inner_left (ρ q b) v u).symm)
  exact ⟨comm,fun L h b => unchanged _ h _ (fun i => comm (L i) b)⟩

end Algebras

/-- Why A20 needs the experimental clause. With no registered links the
two timing constraints alone allow even a deterministic changed bit. -/
theorem timing_alone (ops : Controls Bool E) :
    ∃ S : Experiment Unit Bool Empty, A20 S.dt ∧ A21 S.dt S.dist ∧
      Outside S 1 false true ∧ ¬ A20.field S ops := by
  let S : Experiment Unit Bool Empty :=
    ⟨fun _ l => l.elim, fun _ l => l.elim, fun _ _ _ => 0, fun _ _ _ => 1,
      fun _ _ => {(0,1)}⟩
  refine ⟨S,fun _ l => l.elim,⟨1,one_pos,fun _ l => l.elim⟩,⟨(),by simp [S]⟩,?_⟩
  intro h
  obtain ⟨l,_⟩ := h.1 false true (0,1) (Set.mem_singleton _) zero_ne_one
  exact l.elim

end FieldLocality
end
end FromAxioms
