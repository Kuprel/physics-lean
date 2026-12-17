import FromAxioms.EvaporationOrder
import FromAxioms.EvaporationDynamics
import FromAxioms.EvaporationVerdict

/-!
# Incoming scattering data

Evolve a free incident state to the distant past, identify the two
descriptions there, then use the actual Hamiltonian to return to time
zero. For fixed identification and Hamiltonians this fixes the prepared
state up to an error that vanishes with removal of the cutoff. The same
error bound holds uniformly at every later time.
-/

namespace FromAxioms.EvaporationIncoming
open Filter EvaporationDynamics EvaporationOrder EvaporationReadout EvaporationGeometry
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)]

abbrev Injection (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (J : ℕ → Type) [∀ n, Fintype (J n)] :=
  ∀ n, H →ₗᵢ[ℂ] Total K (J n)

variable (D : Theory H K J) (I Q : Injection H K J)

def wave (ψ : H) (z : Sample) :=
  (D.total z.1).flow.U z.2 (I z.1 (D.incoming.flow.U (-z.2) ψ))

def distance (ψ : H) (z : Sample) := ‖Q z.1 ψ - wave D I ψ z‖

structure Incoming : Prop where
  inner : ∀ ψ t, 0 ≤ t → Cauchy (map (fun n => distance D I Q ψ (n,t)) atTop)
  limit : ∀ ψ, Tendsto (distance D I Q ψ) Procedure.cutoffFirst.tail (𝓝 0)

variable {D I Q} {P : Injection H K J}

theorem Incoming.agreement (h : Incoming D I Q) (g : Incoming D I P) (ψ : H) :
    Tendsto (fun n => ‖Q n ψ - P n ψ‖) atTop (𝓝 0) := by
  have ht := (h.limit ψ).add (g.limit ψ)
  rw [add_zero] at ht
  have hu : Tendsto (fun z : Sample => ‖Q z.1 ψ - P z.1 ψ‖)
      Procedure.cutoffFirst.tail (𝓝 0) := by
    refine tendsto_const_nhds.squeeze ht (fun _ => norm_nonneg _) (fun z => ?_)
    simpa only [distance, dist_eq_norm] using
      dist_triangle_right (Q z.1 ψ) (P z.1 ψ) (wave D I ψ z)
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε he
  have hg := hu ε he
  rw [Procedure.tail, eventually_map, eventually_curry_iff] at hg
  exact hg.exists.choose_spec

/-- The future time can grow arbitrarily fast with the resolution. -/
theorem Incoming.history (h : Incoming D I D.prepare) (g : Incoming D I Q) (ψ : H)
    (p : Procedure) :
    Tendsto (fun z : Sample =>
      ‖D.history z.1 z.2 ψ - (D.total z.1).flow.U z.2 (Q z.1 ψ)‖) p.tail (𝓝 0) := by
  refine ((h.agreement g ψ).comp p.resolution).congr' (.of_forall fun z => ?_)
  change _ = ‖(D.total z.1).flow.U z.2 (D.prepare z.1 ψ) -
    (D.total z.1).flow.U z.2 (Q z.1 ψ)‖
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  rfl

/-- Total integrated incident energy. The advanced cut follows the
pulse. This is measured using the stress tensor in the same chart as
the outgoing Bondi mass. -/
def Incident (T : Tensor) (mass : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Iic 0 ∧
    (∫ v : ℝ, f v) = mass ∧ ∀ v d,
      Tendsto (fun r => 4 * Real.pi * r ^ 2 * (T 0 0).val (Chart.incoming v r d))
        atTop (𝓝 (f v))

theorem Incident.nonempty {T : Tensor} {m : ℝ} (h : Incident T m) (hm : 0 < m) :
    ∃ v : ℝ, v ≤ 0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ d,
      Tendsto (fun r => 4 * Real.pi * r ^ 2 * (T 0 0).val (Chart.incoming v r d))
        atTop (𝓝 a) := by
  obtain ⟨f,_,_,hs,he,hf⟩ := h
  have hp : ∃ v, 0 < f v := by
    by_contra! hz
    exact hm.not_ge (he ▸ MeasureTheory.integral_nonpos hz)
  obtain ⟨v,hv⟩ := hp
  exact ⟨v,hs (subset_tsupport f hv.ne'), f v, hv, hf v⟩

/-- Translating the observation time by a fixed amount preserves the
order that removes the cutoff first. This does not exchange the limits. -/
theorem shift_tail (t : ℝ) :
    Tendsto (fun z : Sample => (z.1,t + z.2)) Procedure.cutoffFirst.tail
      Procedure.cutoffFirst.tail := by
  refine tendsto_def.mpr fun s hs => ?_
  change ∀ᶠ z in Procedure.cutoffFirst.tail, z ∈ s at hs
  change ∀ᶠ z in Procedure.cutoffFirst.tail, (z.1,t + z.2) ∈ s
  rw [Procedure.tail, eventually_map, eventually_curry_iff] at hs ⊢
  exact (tendsto_atTop_add_const_left atTop t tendsto_id).eventually hs

/-- The incoming comparison ties together experiments which differ
only by the origin of time. Neither an outgoing limit nor a candidate
scattering map is used. -/
theorem Incoming.intertwines (h : Incoming D I D.prepare) (ψ : H) (t : ℝ) :
    Tendsto (fun n => ‖D.prepare n (D.incoming.flow.U t ψ) - D.history n t ψ‖)
      atTop (𝓝 0) := by
  have ht := ((h.limit (D.incoming.flow.U t ψ)).comp (shift_tail t)).add (h.limit ψ)
  rw [add_zero] at ht
  have hu : Tendsto (fun z : Sample =>
      ‖D.prepare z.1 (D.incoming.flow.U t ψ) - D.history z.1 t ψ‖)
      Procedure.cutoffFirst.tail (𝓝 0) := by
    refine tendsto_const_nhds.squeeze ht (fun _ => norm_nonneg _) ?_
    rintro ⟨n,s⟩
    have hw : wave D I (D.incoming.flow.U t ψ) (n,t+s) =
        (D.total n).flow.U t (wave D I ψ (n,s)) := by
      change (D.total n).flow.U (t+s)
        (I n (D.incoming.flow.U (-(t+s)) (D.incoming.flow.U t ψ))) = _
      rw [← D.incoming.flow.add, show -(t+s)+t = -s by ring, (D.total n).flow.add]
      rfl
    have hd := dist_triangle_right (D.prepare n (D.incoming.flow.U t ψ))
      ((D.total n).flow.U t (D.prepare n ψ)) (wave D I (D.incoming.flow.U t ψ) (n,t+s))
    rw [hw, LinearIsometryEquiv.dist_map, ← hw] at hd
    simp only [dist_eq_norm] at hd
    exact hd
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε he
  have hg := hu ε he
  rw [Procedure.tail, eventually_map, eventually_curry_iff] at hg
  exact hg.exists.choose_spec

end
end FromAxioms.EvaporationIncoming

/-!
## An infinitesimal test for the energy carried by the output

The test only uses the proposed Hamiltonians, regulated radiation
amplitudes and vectors in the generator domains. No operator on the
unknown limiting radiation state needs to be differentiated.
-/

namespace FromAxioms.EvaporationEnergy
open Filter Stone EvaporationDynamics EvaporationEndpoint EvaporationOrder
open EvaporationRecords EvaporationScattering EvaporationTests EvaporationVerdict
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem slope (F : Flow H) (G : Flow K) (V : H →ₗᵢ[ℂ] K)
    (ψ : (generator F).domain) (x : (generator G).domain) (s : ℝ) :
    HasDerivAt (fun t => ⟪G.U t x.val, V (F.U t ψ.val)⟫_ℂ)
      (Complex.I * (⟪G.U s (generator G x), V (F.U s ψ.val)⟫_ℂ -
       ⟪G.U s x.val, V (F.U s (generator F ψ))⟫_ℂ)) s := by
  let T := V.toContinuousLinearMap.restrictScalars ℝ
  have ht := T.hasFDerivAt.comp_hasDerivAt s (Stone.schrodinger F ψ s)
  change HasDerivAt (fun t => V (F.U t ψ.val)) (V (-Complex.I • F.U s (generator F ψ))) s at ht
  rw [map_smul] at ht
  apply ((Stone.schrodinger G x s).inner ℂ ht).congr_deriv
  rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg]
  ring

variable [CompleteSpace H] [CompleteSpace K]

private theorem weak_transport (F : Flow H) (G : Flow K) (V : H →ₗᵢ[ℂ] K) :
    (∀ t ψ, V (F.U t ψ) = G.U t (V ψ)) ↔
    ∀ (ψ : (generator F).domain) (x : (generator G).domain),
      ⟪generator G x, V ψ.val⟫_ℂ = ⟪x.val, V (generator F ψ)⟫_ℂ := by
  constructor
  · intro h ψ x
    have hd := slope F G V ψ x 0
    have hz : HasDerivAt (fun t => ⟪G.U t x.val, V (F.U t ψ.val)⟫_ℂ) 0 0 := by
      simp only [h, LinearIsometryEquiv.inner_map_map]
      exact hasDerivAt_const _ _
    have he := hd.unique hz
    rw [G.zero, F.zero, G.zero, F.zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)
  · intro h t ψ
    have eq (u : (generator F).domain) (x : (generator G).domain) :
        ⟪G.U t x.val, V (F.U t u.val)⟫_ℂ = ⟪x.val, V u.val⟫_ℂ := by
      have hd (s : ℝ) : HasDerivAt (fun r => ⟪G.U r x.val, V (F.U r u.val)⟫_ℂ) 0 s := by
        have hh := h ⟨_, invariant F u s⟩ ⟨_, invariant G x s⟩
        rw [commute, commute] at hh
        have hx := slope F G V u x s
        rw [hh, sub_self, mul_zero] at hx
        exact hx
      simpa only [F.zero, G.zero] using
        is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
          (fun s => (hd s).deriv) t 0
    refine (Stone.dense F).induction (P := fun z => V (F.U t z) = G.U t (V z)) ?_
      (isClosed_eq (V.continuous.comp (F.U t).continuous) ((G.U t).continuous.comp V.continuous)) ψ
    intro u hu
    apply ext_inner_left ℂ
    intro y
    obtain ⟨v, rfl⟩ := (G.U t).surjective y
    rw [LinearIsometryEquiv.inner_map_map]
    refine (Stone.dense G).induction
      (P := fun z => ⟪G.U t z, V (F.U t u)⟫_ℂ = ⟪z, V u⟫_ℂ) ?_
      (isClosed_eq ((G.U t).continuous.inner continuous_const)
        (continuous_id.inner continuous_const)) v
    exact fun z hz => eq ⟨u,hu⟩ ⟨z,hz⟩

variable (A : Hamiltonian H) (B : Hamiltonian K)

theorem intertwines (V : H →ₗᵢ[ℂ] K) :
    (∀ t ψ, V (A.flow.U t ψ) = B.flow.U t (V ψ)) ↔
    ∀ (ψ : A.frequency.domain) (x : B.frequency.domain),
      ⟪B.frequency x, V ψ.val⟫_ℂ = ⟪x.val, V (A.frequency ψ)⟫_ℂ := by
  rw [← A.generator_eq, ← B.generator_eq]
  exact weak_transport A.flow B.flow V

variable {α ι : Type} {J : α → Type} [∀ n, Fintype (J n)]
    (L : Filter α) (S : ∀ n, Emission H K (J n))

/-- Only the ket and one output test vector must have finite generator
action. The bra and the other output test vector are arbitrary. -/
def GeneratorTest : Prop :=
  ∀ (ψ : A.frequency.domain) (x : B.frequency.domain) χ y, Tendsto (fun n =>
    (S n).radiation ψ.val χ (B.frequency x) y -
    (S n).radiation (A.frequency ψ) χ x.val y) L (𝓝 0)

variable {L S} [L.NeBot] {b : HilbertBasis ι ℂ K} [Nontrivial H]

theorem test_on_factor (h : Tracked b L S) (V : H →ₗᵢ[ℂ] K)
    (hv : ∀ ψ χ x y, kernel L S ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ,y⟫_ℂ) :
    GeneratorTest A B L S ↔ ∀ t ψ, V (A.flow.U t ψ) = B.flow.U t (V ψ) := by
  rw [intertwines A B V]
  have hf := matrix S h.matrix_cauchy
  constructor
  · intro hg ψ x
    obtain ⟨a, ha⟩ := exists_ne (0 : H)
    have hne : ⟪V a,V a⟫_ℂ ≠ 0 := by simp [ha]
    have he := tendsto_nhds_unique
      ((hf ψ.val a (B.frequency x) (V a)).sub (hf (A.frequency ψ) a x.val (V a)))
      (hg ψ x a (V a))
    rw [hv, hv] at he
    exact mul_right_cancel₀ hne (sub_eq_zero.mp he)
  · intro hg ψ x χ y
    have ht := (hf ψ.val χ (B.frequency x) y).sub (hf (A.frequency ψ) χ x.val y)
    rw [hv, hv, hg ψ x, sub_self] at ht
    exact ht

theorem generator_criterion (h : Tracked b L S) (a : H) (ha : a ≠ 0) :
    Returns L S A.flow.U B.flow.U ↔
      NoRemnant L S ∧ QubitWindows L S b a ∧ GeneratorTest A B L S := by
  have hf := matrix S h.matrix_cauchy
  have hs := endpoint A.flow.U B.flow.U h
  constructor
  · intro hr
    obtain ⟨hn, hp, _⟩ := (tests A.flow.U B.flow.U h a ha).mp hr
    obtain ⟨_, V, ht, hv⟩ := hs.mp hr
    exact ⟨hn, hp, (test_on_factor A B h V hv).mpr ht⟩
  · rintro ⟨hn,hp,hg⟩
    have hc := channel_of_limit _ hf (.of_forall fun n => (S n).radiation_channel)
      (fun ψ χ y => ⟨‖ψ‖ * (‖χ‖ * ‖y‖), .of_forall fun n x => (S n).radiation_bound ψ χ x y⟩)
    have hm := minors_of_common hf (Purity.common b hf ha ((qubit_iff b hf a).mp hp))
    obtain ⟨V, hv⟩ := factor b (kernel L S) hc h.trace hm
    exact hs.mpr ⟨fun ψ hψ => tendsto_nhds_unique (h.remnant_limit ψ hψ) (hn ψ hψ),
      V, (test_on_factor A B h V hv).mp hg, hv⟩

end
end FromAxioms.EvaporationEnergy

/-!
## What the incoming wave operator implies about the clock

The two-sided covariance of the limiting channel follows from the
incoming comparison. It is weaker than intertwining the physical
generators. When the minors vanish, one nonzero matrix element fixes
the remaining energy offset via its first derivative at the origin.
-/

namespace FromAxioms.EvaporationIncoming
open Filter EvaporationDynamics EvaporationReadout EvaporationOrder EvaporationRecords
open EvaporationEndpoint EvaporationTests EvaporationVerdict
open scoped Topology InnerProductSpace
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The bound uses only the normalization of a joint evolution. It
has no factor growing with the number of inaccessible records. -/
private theorem variation {ι : Type} [Fintype ι] (T : Emission H K ι)
    (u v u' v' : H) (x y : K) :
    ‖T.radiation u v x y - T.radiation u' v' x y‖ ≤
      (‖u - u'‖ * (‖v‖ * ‖y‖) * ‖x‖ + ‖u'‖ * (‖v - v'‖ * ‖y‖) * ‖x‖) := by
  have he : T.radiation u v x y - T.radiation u' v' x y =
      T.radiation (u - u') v x y + T.radiation u' (v - v') x y := by
    have hd (a b : H) (z : K) : T.slice (a-b) z = T.slice a z - T.slice b z := by
      ext i
      simp [Emission.slice_apply, inner_sub_right]
    simp only [← T.gram, hd, inner_sub_right, inner_sub_left]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (T.radiation_bound _ _ _ _)
    (T.radiation_bound _ _ _ _))

variable [CompleteSpace H] [CompleteSpace K] {J : ℕ → Type} [∀ n, Fintype (J n)]
    {D : Theory H K J} {I : Injection H K J}

private def readTotal (D : Theory H K J) (n : ℕ) (s : ℝ) :
    Emission (Total K (J n)) K (J n) :=
  EvaporationReadout.read (D.detector n) LinearIsometry.id (D.outgoing.flow.U (-s))

private theorem lift_reading (D : Theory H K J) (n : ℕ) (s t : ℝ) (ψ χ : H) (x y : K) :
    (D.emission (n,s)).radiation ψ χ (D.outgoing.flow.U t x) (D.outgoing.flow.U t y) =
      (readTotal D n (t+s)).radiation (D.history n s ψ) (D.history n s χ) x y := by
  have hs (p : H) (a : K) : (D.emission (n,s)).slice p (D.outgoing.flow.U t a) =
      (readTotal D n (t+s)).slice (D.history n s p) a := by
    ext i
    simp only [Emission.slice_apply, Theory.emission, readTotal, EvaporationReadout.op, LinearIsometry.id_apply]
    rw [show -s = t + -(t + s) by ring, D.outgoing.flow.add,
      LinearIsometryEquiv.inner_map_map]
  rw [← Emission.gram, ← Emission.gram, hs, hs]

private theorem at_cut (D : Theory H K J) (n : ℕ) (s : ℝ) (ψ χ : H) (x y : K) :
    (D.emission (n,s)).radiation ψ χ x y =
      (readTotal D n s).radiation (D.history n s ψ) (D.history n s χ) x y := by
  simpa only [D.outgoing.flow.zero, zero_add] using lift_reading D n s 0 ψ χ x y

/-- A finite shift in the incoming clock moves the time of the
experiment by the same amount. The outgoing comparison is shifted on
both sides of the density matrix. -/
theorem Incoming.translate (h : Incoming D I D.prepare) (s t : ℝ) (ψ χ : H) (x y : K) :
    Tendsto (fun n =>
      (D.emission (n,s)).radiation (D.incoming.flow.U t ψ) (D.incoming.flow.U t χ)
        (D.outgoing.flow.U t x) (D.outgoing.flow.U t y) -
      (D.emission (n,t+s)).radiation ψ χ x y) atTop (𝓝 0) := by
  let f (n : ℕ) (p : H) := D.history n s (D.incoming.flow.U t p)
  let g (n : ℕ) (p : H) := D.history n (t+s) p
  have he (p : H) : Tendsto (fun n => ‖f n p - g n p‖) atTop (𝓝 0) := by
    refine (h.intertwines p t).congr' (.of_forall fun n => ?_)
    change _ = ‖(D.total n).flow.U s (D.prepare n (D.incoming.flow.U t p)) -
      (D.total n).flow.U (t+s) (D.prepare n p)‖
    rw [add_comm t s, (D.total n).flow.add, ← map_sub, LinearIsometryEquiv.norm_map]
    rfl
  have ht := (((he ψ).mul_const (‖χ‖ * ‖y‖)).mul_const ‖x‖).add
    ((((he χ).mul_const ‖y‖).const_mul ‖ψ‖).mul_const ‖x‖)
  simp only [zero_mul, mul_zero, add_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_const_nhds.squeeze ht (fun _ => norm_nonneg _) (fun n => ?_))
  rw [lift_reading, at_cut]
  simpa only [f, g, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map] using!
    variation (readTotal D n (t+s)) (f n ψ) (f n χ) (g n ψ) (g n χ) x y

abbrev late (D : Theory H K J) := kernel Procedure.cutoffFirst.tail D.emission

theorem Incoming.covariance (h : Incoming D I D.prepare)
    (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission) (t : ℝ) (ψ χ : H) (x y : K) :
    late D (D.incoming.flow.U t ψ) (D.incoming.flow.U t χ)
      (D.outgoing.flow.U t x) (D.outgoing.flow.U t y) = late D ψ χ x y := by
  have hf := matrix D.emission hc
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique
    ((hf (D.incoming.flow.U t ψ) (D.incoming.flow.U t χ)
      (D.outgoing.flow.U t x) (D.outgoing.flow.U t y)).sub ((hf ψ χ x y).comp (shift_tail t))) ?_
  exact (cutoff_then_time (g := fun _ => 0) (fun s _ => h.translate s t ψ χ x y)).mpr
    tendsto_const_nhds

set_option maxHeartbeats 450000 in
/-- A vacuum on a whole time-translation orbit is preserved for that
input at every finite time, and hence in the iterated limit. -/
theorem Incoming.frozen (h : Incoming D I D.prepare)
    (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission) (ψ : H) (x : K)
    (hx : ∀ t, D.outgoing.flow.U t x = x)
    (h0 : ∀ t, Tendsto (fun n => D.outgoingReading n 0 (D.incoming.flow.U t ψ)
      (InnerProductSpace.rankOne ℂ x x)) atTop (𝓝 ((‖ψ‖ : ℂ) ^ 2))) :
    late D ψ ψ x x = (‖ψ‖ : ℂ) ^ 2 := by
  refine tendsto_nhds_unique (matrix D.emission hc ψ ψ x x)
    ((cutoff_then_time (f := fun z => (D.emission z).radiation ψ ψ x x)
      (g := fun _ => (‖ψ‖ : ℂ) ^ 2) ?_).mpr tendsto_const_nhds)
  intro t _
  have ht := h.translate 0 t ψ ψ x x
  rw [hx t, add_zero] at ht
  have hd := h0 t
  simp only [Theory.outgoing_rank_one] at hd
  simpa only [sub_zero, sub_sub_cancel] using hd.sub ht

/-- The readout is fixed before shifting the incoming arm. The
derivative is taken after the two physical limits and only at zero.
A shift proportional to the identity would change this measurement. -/
def Clock (D : Theory H K J) (a : H) (x : K) : Prop :=
  late D a a x x ≠ 0 ∧ HasDerivAt (fun t : ℝ =>
    late D (D.incoming.flow.U t a) a (D.outgoing.flow.U t x) x) 0 0

set_option maxHeartbeats 650000 in
theorem Incoming.energy (h : Incoming D I D.prepare)
    (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission) (hm : Minors (late D))
    {a : H} {x : K} (hk : Clock D a x) :
    Energy D.incoming.flow.U D.outgoing.flow.U (late D) := by
  let U := D.incoming.flow.U
  let W := D.outgoing.flow.U
  let c := fun t : ℝ => late D (U t a) a (W t x) x
  let q := late D a a x x
  have hq : q ≠ 0 := hk.1
  have hm' (t s : ℝ) : c (t+s) * q = c s * c t := by
    have he := hm (U (t+s) a) a (W (t+s) x) x (U t a) (W t x)
    have hc₁ : late D (U t a) (U t a) (W t x) (W t x) = q :=
      h.covariance hc t a a x x
    have hc₂ : late D (U (t+s) a) (U t a) (W (t+s) x) (W t x) = c s := by
      dsimp only [U, W]
      rw [D.incoming.flow.add, D.outgoing.flow.add]
      exact h.covariance hc t (U s a) a (W s x) x
    rw [hc₁, hc₂] at he
    exact he
  have hd (s : ℝ) : HasDerivAt c 0 s := by
    have hd0 : HasDerivAt c 0 (s - s) := by rw [sub_self]; exact hk.2
    have hg := ((hd0.comp_sub_const s s).mul_const (c s)).div_const q
    have hf : (fun t : ℝ => c (t-s) * c s / q) = c := by
      funext t
      rw [div_eq_iff hq, ← hm' s (t-s), show s + (t-s) = t by ring]
    rw [hf, zero_mul, zero_div] at hg
    exact hg
  have he (t : ℝ) : c t = q := by
    have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa only [c, U, W, D.incoming.flow.zero, D.outgoing.flow.zero] using hh
  intro t ψ χ y z
  have hp : late D (U t ψ) a (W t y) x = late D ψ a y x := by
    have hr := hm (U t ψ) a (W t y) x (U t a) (W t x)
    have htx : late D (U t a) a (W t x) x = q := he t
    have h₁ : late D (U t a) (U t a) (W t x) (W t x) = q := h.covariance hc t a a x x
    have h₂ : late D (U t ψ) (U t a) (W t y) (W t x) = late D ψ a y x :=
      h.covariance hc t ψ a y x
    rw [htx, h₁, h₂] at hr
    exact mul_right_cancel₀ hq hr
  apply mul_right_cancel₀ hq
  change late D (U t ψ) χ (W t y) z * late D a a x x = late D ψ χ y z * late D a a x x
  rw [hm _ χ _ z a x, hp, hm ψ χ y z a x]

/-- One input and one detector, instead of a universal family of
energy checks, suffice in the presence of the wave comparison. -/
theorem Incoming.single_clock [Nontrivial H] (h : Incoming D I D.prepare)
    {ι : Type} {b : HilbertBasis ι ℂ K}
    (ht : Tracked b Procedure.cutoffFirst.tail D.emission) {a : H} (ha : a ≠ 0) :
    Returns Procedure.cutoffFirst.tail D.emission D.incoming.flow.U D.outgoing.flow.U ↔
      NoRemnant Procedure.cutoffFirst.tail D.emission ∧
      QubitWindows Procedure.cutoffFirst.tail D.emission b a ∧ ∃ x, Clock D a x := by
  have hv := tests D.incoming.flow.U D.outgoing.flow.U ht a ha
  have hf := matrix D.emission ht.matrix_cauchy
  constructor
  · intro hu
    obtain ⟨hn,hp,hg⟩ := hv.mp hu
    obtain ⟨_,V,_,hV⟩ := (endpoint _ _ ht).mp hu
    have he := (phase_iff _ _ hf).mp hg
    refine ⟨hn,hp,V a,?_,?_⟩
    · unfold late
      rw [hV]
      simp [ha]
    · have he' (t : ℝ) : late D (D.incoming.flow.U t a) a (D.outgoing.flow.U t (V a)) (V a) =
          late D a a (V a) (V a) := he t a a (V a) (V a)
      simp_rw [he']
      exact hasDerivAt_const _ _
  · rintro ⟨hn,hp,x,hk⟩
    have hm := minors_of_common hf (Purity.common b hf ha ((qubit_iff b hf a).mp hp))
    exact hv.mpr ⟨hn,hp,(phase_iff _ _ hf).mpr (h.energy ht.matrix_cauchy hm hk)⟩

end
end FromAxioms.EvaporationIncoming
