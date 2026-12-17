import FromAxioms.EvaporationDynamics
import FromAxioms.EvaporationIncoming

/-!
# A conserved two-state system

For the question about the strength of the assumptions, take two
orthogonal copies of a Hilbert space. The dynamics act identically in
each. The additional degree of freedom contributes no energy. This
construction also works with unbounded generators.
-/

namespace FromAxioms.EvaporationCopies
open EvaporationOperators EvaporationDynamics
open scoped InnerProductSpace
noncomputable section

abbrev Both (E : Type) [NormedAddCommGroup E] := Joint Bool E

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def put (b : Bool) : E →ₗᵢ[ℂ] Both E where
  toFun := fun x => (PiLp.single 2 b x : Both E)
  map_add' := by
    intro x y
    exact PiLp.single_add (β := fun _ : Bool => E) 2 b
  map_smul' := by
    intro c x
    ext j
    by_cases h : j = b <;> simp [h]
  norm_map' := fun x => by
    change ‖(PiLp.single 2 b x : Both E)‖ = _
    simp

theorem put_eq (b : Bool) (x : E) : put b x b = x := by
  change (PiLp.single 2 b x : Both E) b = _
  simp

theorem put_ne {i b : Bool} (h : i ≠ b) (x : E) : put b x i = 0 := by
  change (PiLp.single 2 b x : Both E) i = _
  simp [h]

theorem inner_put (b : Bool) (x y : E) :
    ⟪put b x, put b y⟫_ℂ = ⟪x,y⟫_ℂ := (put b).inner_map_map x y

theorem orthogonal (x y : E) : ⟪put false x, put true y⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, Fintype.sum_bool, put_eq, put_ne (by decide : false ≠ true),
    put_ne (by decide : true ≠ false), inner_zero_left, inner_zero_right, add_zero]

theorem rebuild (x : Both E) : put true (x true) + put false (x false) = x := by
  ext i
  cases i <;> simp [put_eq, put_ne]

variable (Q : F ≃ₗᵢ[ℂ] Both E)

/-- Transport an observable through the choice of record coordinates. -/
def duplicate (M : E →L[ℂ] E) : F →L[ℂ] F :=
  Q.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    amplify Bool M ∘L Q.toContinuousLinearEquiv.toContinuousLinearMap

theorem duplicate_apply (M : E →L[ℂ] E) (x : F) (b : Bool) :
    Q (duplicate Q M x) b = M (Q x b) := by
  change Q (Q.symm (amplify Bool M (Q x))) b = _
  rw [Q.apply_symm_apply]
  rfl

def select (b : Bool) : E →ₗᵢ[ℂ] F :=
  Q.symm.toLinearIsometry.comp (put b)

theorem select_apply (b : Bool) (x : E) : Q (select Q b x) = put b x :=
  Q.apply_symm_apply _

theorem duplicate_select (M : E →L[ℂ] E) (b : Bool) (x : E) :
    duplicate Q M (select Q b x) = select Q b (M x) := by
  apply Q.injective
  ext i
  rw [duplicate_apply, select_apply, select_apply]
  by_cases h : i = b <;> simp [h, put_eq, put_ne]

def action (W : E ≃ₗᵢ[ℂ] E) : F ≃ₗᵢ[ℂ] F :=
  (Q.trans (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Bool => W))).trans Q.symm

theorem action_apply (W : E ≃ₗᵢ[ℂ] E) (x : F) (b : Bool) :
    Q (action Q W x) b = W (Q x b) := by
  change Q (Q.symm (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Bool => W) (Q x))) b = _
  rw [Q.apply_symm_apply]
  rfl

theorem action_select (W : E ≃ₗᵢ[ℂ] E) (b : Bool) (x : E) :
    action Q W (select Q b x) = select Q b (W x) := by
  apply Q.injective
  ext i
  rw [action_apply, select_apply, select_apply]
  by_cases h : i = b <;> simp [h, put_eq, put_ne]

theorem decompose (x : F) : select Q true (Q x true) + select Q false (Q x false) = x := by
  apply Q.injective
  rw [map_add, select_apply, select_apply, rebuild]

def copyFlow (U : Stone.Flow E) : Stone.Flow F where
  U t := action Q (U.U t)
  zero := by
    intro x
    apply Q.injective
    ext b
    rw [action_apply, U.zero]
  add := by
    intro t s x
    apply Q.injective
    ext b
    rw [action_apply, action_apply, action_apply, U.add]
  strong := by
    intro x
    have he (t : ℝ) : action Q (U.U t) x =
        select Q true (U.U t (Q x true)) + select Q false (U.U t (Q x false)) := by
      simpa only [action_apply] using (decompose Q (action Q (U.U t) x)).symm
    simp_rw [he]
    exact ((select Q true).continuous.comp (U.strong _)).add
      ((select Q false).continuous.comp (U.strong _))

private theorem deriv_map {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (M : X →L[ℂ] Y) {f : ℝ → X} {x : X} (h : HasDerivAt f (-Complex.I • x) 0) :
    HasDerivAt (fun t => M (f t)) (-Complex.I • M x) 0 := by
  have ht := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => M (f t)) (M (-Complex.I • x)) 0 at ht
  rwa [map_smul] at ht

private theorem project_derivative {U : Stone.Flow E} {x y : F}
    (h : HasDerivAt (fun t => (copyFlow Q U).U t x) (-Complex.I • y) 0) (b : Bool) :
    HasDerivAt (fun t => U.U t (Q x b)) (-Complex.I • Q y b) 0 := by
  let P : F →L[ℂ] E :=
    (PiLp.proj 2 (fun _ : Bool => E) b) ∘L Q.toContinuousLinearEquiv.toContinuousLinearMap
  have ht := deriv_map P h
  change HasDerivAt (fun t => Q (action Q (U.U t) x) b) (-Complex.I • Q y b) 0 at ht
  simpa only [action_apply] using ht

variable [CompleteSpace E] [CompleteSpace F]

theorem duplicate_adjoint (M : E →L[ℂ] E) :
    (duplicate Q M).adjoint = duplicate Q M.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, ← Q.inner_map_map, ← Q.inner_map_map y
    (duplicate Q M.adjoint x), PiLp.inner_apply, PiLp.inner_apply]
  simp only [duplicate_apply, ContinuousLinearMap.adjoint_inner_right]

theorem duplicate_real {M : E →L[ℂ] E} (h : IsSelfAdjoint M) : IsSelfAdjoint (duplicate Q M) := by
  change M.adjoint = M at h
  change (duplicate Q M).adjoint = _
  rw [duplicate_adjoint, h]

variable (A : Hamiltonian E)

def twice : Hamiltonian F where
  frequency := Stone.generator (copyFlow Q A.flow)
  selfAdjoint := Stone.self_adjoint _
  positive := by
    intro x
    rw [← Q.inner_map_map, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun b _ => ?_
    have hd := project_derivative Q (Stone.at_zero (copyFlow Q A.flow) x) b
    obtain ⟨hx, hy⟩ := (A.acts_iff _ _).mpr hd
    rw [← hy]
    exact A.positive ⟨_,hx⟩

theorem twice_flow : (twice Q A).flow = copyFlow Q A.flow :=
  StoneConverse.flow_unique _ _ (twice Q A).generator_eq

theorem evolve (t : ℝ) (x : F) (b : Bool) :
    Q ((twice Q A).flow.U t x) b = A.flow.U t (Q x b) := by
  rw [twice_flow]
  exact action_apply Q _ _ _

theorem evolve_select (t : ℝ) (b : Bool) (x : E) :
    (twice Q A).flow.U t (select Q b x) = select Q b (A.flow.U t x) := by
  rw [twice_flow]
  exact action_select Q _ _ _

theorem acts {x y : F} :
    (twice Q A).Acts x y ↔ ∀ b, A.Acts (Q x b) (Q y b) := by
  rw [Hamiltonian.acts_iff, twice_flow]
  constructor
  · intro h b
    exact (A.acts_iff _ _).mpr (project_derivative Q h b)
  · intro h
    have hd (b : Bool) := deriv_map (select Q b).toContinuousLinearMap
      ((A.acts_iff _ _).mp (h b))
    have ht := (hd true).add (hd false)
    simp only [LinearIsometry.coe_toContinuousLinearMap, ← smul_add, decompose] at ht
    have he (t : ℝ) : (copyFlow Q A.flow).U t x =
        select Q true (A.flow.U t (Q x true)) + select Q false (A.flow.U t (Q x false)) := by
      change action Q (A.flow.U t) x = _
      simpa only [action_apply] using (decompose Q (action Q (A.flow.U t) x)).symm
    simpa only [he] using! ht

theorem domain (x : F) :
    x ∈ (twice Q A).frequency.domain ↔ ∀ b, Q x b ∈ A.frequency.domain := by
  constructor
  · intro hx b
    have h : (twice Q A).Acts x ((twice Q A).frequency ⟨x,hx⟩) := ⟨hx,rfl⟩
    exact ((acts Q A).mp h b).choose
  · intro hx
    let y : Both E := WithLp.toLp 2 fun b => A.frequency ⟨Q x b,hx b⟩
    have h : (twice Q A).Acts x (Q.symm y) := by
      rw [acts, Q.apply_symm_apply]
      exact fun b => ⟨hx b,rfl⟩
    exact h.choose

theorem energy (ℏ : ℝ) {x : F} (hx : ∀ b, Q x b ∈ A.frequency.domain) :
    (twice Q A).energy ℏ x = ∑ b, A.energy ℏ (Q x b) := by
  have h : (twice Q A).Acts x ((twice Q A).frequency ⟨x,(domain Q A x).mpr hx⟩) :=
    ⟨(domain Q A x).mpr hx,rfl⟩
  rw [Hamiltonian.energy_eq _ _ h, ← Q.inner_map_map, PiLp.inner_apply, Complex.re_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => (A.energy_eq _ ((acts Q A).mp h b)).symm

end
end FromAxioms.EvaporationCopies

/-!
## Keeping a two-state system in the inaccessible records

Double the incoming and total spaces, leaving the radiation and its
clock unchanged. Both versions of the empty old record have zero cost
and neither triggers the localized-object flag. Tracing over the extra
degree of freedom discards the off-diagonal blocks exactly at every
cutoff and at every time.
-/

namespace FromAxioms.EvaporationTag
open Filter EvaporationCopies EvaporationOperators EvaporationDynamics
open EvaporationReadout EvaporationRecords EvaporationOrder EvaporationTests
open EvaporationEndpoint EvaporationIncoming
open scoped Topology InnerProductSpace
noncomputable section

abbrev Label (I : Type) := I ⊕ Option I
abbrev Labels (J : ℕ → Type) (n : ℕ) := Label (J n)

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {I : Type} [Fintype I]

/-- An empty record means that both the original and the tag are empty. -/
def index (I : Type) : (Σ _ : Bool, Option I) ≃ Option (Label I) where
  toFun
    | ⟨false, none⟩ => none
    | ⟨false, some j⟩ => some (.inl j)
    | ⟨true, i⟩ => some (.inr i)
  invFun
    | none => ⟨false,none⟩
    | some (.inl j) => ⟨false,some j⟩
    | some (.inr i) => ⟨true,i⟩
  left_inv := by rintro ⟨(_ | _),(_ | _)⟩ <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

def view (K I : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype I] :
    Total K (Label I) ≃ₗᵢ[ℂ] Both (Total K I) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ K (index I).symm).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ : Bool => fun _ : Option I => K))

theorem view_apply (x : Total K (Label I)) (b : Bool) (i : Option I) :
    view K I x b i = x (index I ⟨b,i⟩) := rfl

def includeIn (K I : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype I] (b : Bool) :
    Total K I →ₗᵢ[ℂ] Total K (Label I) :=
  select (E := Total K I) (F := Total K (Label I)) (view K I) b

def copyMap (P : H →ₗᵢ[ℂ] Total K I) : Both H →ₗᵢ[ℂ] Total K (Label I) :=
  (view K I).symm.toLinearIsometry.comp
    { toLinearMap := (amplify Bool P.toContinuousLinearMap).toLinearMap
      norm_map' := amplify_norm P }

theorem copyMap_apply (P : H →ₗᵢ[ℂ] Total K I) (x : Both H) (b : Bool) :
    view K I (copyMap P x) b = P (x b) := by
  change view K I ((view K I).symm (amplify Bool P.toContinuousLinearMap x)) b = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem copyMap_put (P : H →ₗᵢ[ℂ] Total K I) (x : H) (b : Bool) :
    copyMap P (put b x) = includeIn K I b (P x) := by
  apply (view K I).injective
  apply PiLp.ext
  intro i
  rw [copyMap_apply, includeIn, select_apply]
  by_cases hi : i = b <;> simp [hi, put_eq, put_ne]

def occupied (I : Type) : I ↪ Option I := ⟨some, Option.some_injective I⟩

def detector (d : Detector I) : Detector (Label I) where
  cost
    | .inl j => d.cost j
    | .inr none => 0
    | .inr (some j) => d.cost j
  nonneg := by rintro (j | (_ | j)) <;> first | exact d.nonneg j | exact le_rfl
  localized := d.localized.disjSum (d.localized.map (occupied I))

variable [CompleteSpace H] [CompleteSpace K] {J : ℕ → Type} [∀ n, Fintype (J n)]

def input (A : Hamiltonian H) : Hamiltonian (Both H) :=
  twice (.refl ℂ (Both H)) A

theorem input_flow (A : Hamiltonian H) (t : ℝ) (ψ : Both H) (b : Bool) :
    (input A).flow.U t ψ b = A.flow.U t (ψ b) :=
  evolve (.refl ℂ (Both H)) A t ψ b

theorem input_put (A : Hamiltonian H) (t : ℝ) (b : Bool) (ψ : H) :
    (input A).flow.U t (put b ψ) = put b (A.flow.U t ψ) :=
  evolve_select (.refl ℂ (Both H)) A t b ψ

theorem input_domain (A : Hamiltonian H) (ψ : Both H) :
    ψ ∈ (input A).frequency.domain ↔ ∀ b, ψ b ∈ A.frequency.domain :=
  domain (.refl ℂ (Both H)) A ψ

theorem input_energy (A : Hamiltonian H) (ℏ : ℝ) (ψ : Both H)
    (h : ∀ b, ψ b ∈ A.frequency.domain) :
    (input A).energy ℏ ψ = ∑ b, A.energy ℏ (ψ b) :=
  energy (.refl ℂ (Both H)) A _ h

theorem energy_zero (A : Hamiltonian H) (ℏ : ℝ) : A.energy ℏ 0 = 0 := by
  simp [Hamiltonian.energy]

theorem input_energy_put (A : Hamiltonian H) (ℏ : ℝ) (b : Bool) (ψ : H)
    (h : ψ ∈ A.frequency.domain) : (input A).energy ℏ (put b ψ) = A.energy ℏ ψ := by
  rw [input_energy, Finset.sum_eq_single b, put_eq]
  · intro i _ hi
    rw [put_ne hi, energy_zero]
  · simp
  · intro i
    by_cases hi : i = b
    · rwa [hi, put_eq]
    · rw [put_ne hi]
      exact A.frequency.domain.zero_mem

variable (D : Theory H K J)

def theory : Theory (Both H) K (Labels J) where
  incoming := input D.incoming
  outgoing := D.outgoing
  total n := twice (view K (J n)) (D.total n)
  prepare n := copyMap (D.prepare n)
  detector n := detector (D.detector n)

theorem history (n : ℕ) (t : ℝ) (ψ : Both H) (b : Bool) :
    view K (J n) ((theory D).history n t ψ) b = D.history n t (ψ b) := by
  change view K (J n) ((twice (view K (J n)) (D.total n)).flow.U t (copyMap (D.prepare n) ψ)) b = _
  rw [evolve, copyMap_apply]
  rfl

theorem component (n : ℕ) (t : ℝ) (ψ : Both H) (b : Bool) (i : Option (J n)) :
    (theory D).history n t ψ (index (J n) ⟨b,i⟩) = D.history n t (ψ b) i := by
  rw [← view_apply, history]

theorem history_put (n : ℕ) (t : ℝ) (ψ : H) (b : Bool) :
    (theory D).history n t (put b ψ) = includeIn K (J n) b (D.history n t ψ) := by
  change (twice (view K (J n)) (D.total n)).flow.U t (copyMap (D.prepare n) (put b ψ)) = _
  rw [copyMap_put, includeIn, evolve_select]
  rfl

theorem remnant_sum (n : ℕ) (t : ℝ) (ψ : Both H) :
    ((theory D).emission (n,t)).remnant ψ =
      ∑ b, (D.emission (n,t)).remnant (ψ b) := by
  simp only [Theory.emission, EvaporationReadout.remnant, Fintype.sum_bool]
  change (∑ i ∈ (detector (D.detector n)).localized, ‖(theory D).history n t ψ (some i)‖ ^ 2) = _
  simp only [detector, Finset.sum_disjSum, Finset.sum_map]
  rw [add_comm]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => congrArg (fun x => ‖x‖ ^ 2) (component D n t ψ true (some i)))
    (Finset.sum_congr rfl fun i _ => congrArg (fun x => ‖x‖ ^ 2) (component D n t ψ false (some i)))

theorem residual_sum (n : ℕ) (t : ℝ) (ψ : Both H) :
    ((theory D).emission (n,t)).residual ψ =
      ∑ b, (D.emission (n,t)).residual (ψ b) := by
  simp only [Theory.emission, EvaporationReadout.residual, Fintype.sum_bool]
  change (∑ i, (detector (D.detector n)).cost i * ‖(theory D).history n t ψ (some i)‖ ^ 2) = _
  rw [Fintype.sum_sum_type, Fintype.sum_option, add_comm]
  change (0 : ℝ) * _ + _ + _ = _
  rw [zero_mul, zero_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => congrArg (fun x => (D.detector n).cost i * ‖x‖ ^ 2)
      (component D n t ψ true (some i)))
    (Finset.sum_congr rfl fun i _ => congrArg (fun x => (D.detector n).cost i * ‖x‖ ^ 2)
      (component D n t ψ false (some i)))

private theorem element (n : ℕ) (t : ℝ) (ψ χ : H) (x y : K) :
    (D.emission (n,t)).radiation ψ χ x y =
      ∑ i, ⟪x,D.outgoing.flow.U (-t) (D.history n t ψ i)⟫_ℂ *
        ⟪D.outgoing.flow.U (-t) (D.history n t χ i),y⟫_ℂ := by
  rw [Fintype.sum_option]
  rfl

theorem sum_records {Z : Type} [AddCommMonoid Z] (f : Option (Label I) → Z) :
    ∑ j, f j = ∑ b : Bool, ∑ i, f (index I ⟨b,i⟩) := by
  rw [← Equiv.sum_comp (index I) f, Fintype.sum_sigma]

theorem radiation_sum (z : Sample) (ψ χ : Both H) (x y : K) :
    ((theory D).emission z).radiation ψ χ x y =
      ∑ b, (D.emission z).radiation (ψ b) (χ b) x y := by
  obtain ⟨n,t⟩ := z
  simp only [element]
  rw [sum_records]
  simp only [component]
  rfl

/-- The cross term vanishes before taking either physical limit. -/
theorem off_diagonal (z : Sample) (ψ χ : H) (x y : K) :
    ((theory D).emission z).radiation (put false ψ) (put true χ) x y = 0 := by
  rw [radiation_sum, Fintype.sum_bool, put_ne (by decide : true ≠ false),
    put_ne (by decide : false ≠ true)]
  simp [Emission.radiation, Emission.clean]

theorem diagonal (z : Sample) (b : Bool) (ψ χ : H) (x y : K) :
    ((theory D).emission z).radiation (put b ψ) (put b χ) x y =
      (D.emission z).radiation ψ χ x y := by
  rw [radiation_sum, Finset.sum_eq_single b, put_eq, put_eq]
  · intro i _ hi
    rw [put_ne hi]
    simp [Emission.radiation, Emission.clean]
  · simp


variable {D} {α ι : Type} {B : HilbertBasis ι ℂ K} {L : Filter α} [L.NeBot]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem scaled {I : α → Type} [∀ n, Fintype (I n)]
    {S : ∀ n, Emission H K (I n)} (h : Tracked B L S) (ψ : H) :
    ∃ r, Tendsto (fun n => (S n).remnant ψ) L (𝓝 r) := by
  by_cases hz : ψ = 0
  · exact ⟨0, by simp [hz,Emission.remnant]⟩
  let v := (‖ψ‖ : ℂ)⁻¹ • ψ
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hz]
  have he : (‖ψ‖ : ℂ) • v = ψ := smul_inv_smul₀ (by simp [hz]) _
  refine ⟨_, ((h.remnant_limit v hv).const_mul (‖ψ‖ ^ 2)).congr' (.of_forall fun n => ?_)⟩
  conv_rhs => rw [← he]
  simp [Emission.remnant, Finset.mul_sum, norm_smul, mul_pow]

/-- This applies both at a fixed time and on the complete physical tail.
No choice of a subsequence or of a limiting channel is required. -/
theorem tracked (z : α → Sample) (h : Tracked B L (fun n => D.emission (z n))) :
    Tracked B L (fun n => (theory D).emission (z n)) := by
  let f := kernel L (fun n => D.emission (z n))
  let g := fun (ψ χ : Both H) (x y : K) => ∑ b, f (ψ b) (χ b) x y
  have hf := matrix _ h.matrix_cauchy
  have hg : MatrixLimit L (fun n => ((theory D).emission (z n)).radiation) g := by
    intro ψ χ x y
    simp only [radiation_sum]
    exact tendsto_finsetSum _ fun b _ => hf (ψ b) (χ b) x y
  refine ⟨fun ψ χ x y => (hg ψ χ x y).cauchy_map, ?_, (trace_windows B hg).mp ?_⟩
  · intro ψ _
    obtain ⟨_,ht⟩ := scaled h (ψ true)
    obtain ⟨_,hs⟩ := scaled h (ψ false)
    have he (n) : ((theory D).emission (z n)).remnant ψ =
        (D.emission (z n)).remnant (ψ true) + (D.emission (z n)).remnant (ψ false) := by
      simpa only [Fintype.sum_bool] using remnant_sum D (z n).1 (z n).2 ψ
    simp_rw [he]
    exact (ht.add hs).cauchy_map
  · intro ψ χ
    simp only [g, PiLp.inner_apply, Fintype.sum_bool]
    exact (h.trace (ψ true) (χ true)).add (h.trace (ψ false) (χ false))

/-- Trace preservation in the old experiment gives a detector with
nonzero signal. Both copies have that signal and zero cross term, so
one fixed two-by-two minor stays away from zero. -/
theorem witness (z : α → Sample) (h : Tracked B L (fun n => D.emission (z n))) (ψ : H)
    (hψ : ψ ≠ 0) :
    ∃ i, EvaporationVerdict.Apart L
      (fun n => ((theory D).emission (z n)).radiation (put false ψ) (put false ψ) (B i) (B i) *
        ((theory D).emission (z n)).radiation (put true ψ) (put true ψ) (B i) (B i))
      (fun n => ((theory D).emission (z n)).radiation (put false ψ) (put true ψ) (B i) (B i) *
        ((theory D).emission (z n)).radiation (put true ψ) (put false ψ) (B i) (B i)) := by
  have hex : ∃ i, kernel L (fun n => D.emission (z n)) ψ ψ (B i) (B i) ≠ 0 := by
    by_contra! he
    have ht := (h.trace ψ ψ).tsum_eq.symm
    simp [he,hψ] at ht
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_⟩
  simp only [diagonal, off_diagonal, zero_mul]
  have hf := matrix _ h.matrix_cauchy ψ ψ (B i) (B i)
  exact (EvaporationVerdict.apart_iff (hf.mul hf) tendsto_const_nhds).mpr (mul_ne_zero hi hi)

/-- Identify the old incoming state in each component. -/
def incidentMap (P : Injection H K J) : Injection (Both H) K (Labels J) :=
  fun n => copyMap (P n)

theorem distance_eq (D : Theory H K J) (P : Injection H K J) (ψ : Both H) (z : Sample) :
    distance (theory D) (incidentMap P) (theory D).prepare ψ z =
      Real.sqrt (distance D P D.prepare (ψ true) z ^ 2 +
        distance D P D.prepare (ψ false) z ^ 2) := by
  let Q := view K (J z.1)
  have he (b : Bool) : Q (wave (theory D) (incidentMap P) ψ z) b = wave D P (ψ b) z := by
    unfold Q wave
    change view K (J z.1) ((twice (view K (J z.1)) (D.total z.1)).flow.U z.2
      (copyMap (P z.1) ((input D.incoming).flow.U (-z.2) ψ))) b = _
    rw [evolve,copyMap_apply,input_flow]
  have hp (b : Bool) : Q ((theory D).prepare z.1 ψ) b = D.prepare z.1 (ψ b) :=
    copyMap_apply _ _ _
  unfold distance
  rw [← Real.sqrt_sq (norm_nonneg _), ← Q.norm_map, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
  simp only [map_sub, PiLp.sub_apply, he, hp]

theorem incoming {P : Injection H K J} (h : Incoming D P D.prepare) :
    Incoming (theory D) (incidentMap P) (theory D).prepare where
  inner ψ t ht := by
    obtain ⟨_,hp⟩ := cauchy_map_iff_exists_tendsto.mp (h.inner (ψ true) t ht)
    obtain ⟨_,hq⟩ := cauchy_map_iff_exists_tendsto.mp (h.inner (ψ false) t ht)
    simp only [distance_eq]
    exact ((Real.continuous_sqrt.tendsto _).comp ((hp.pow 2).add (hq.pow 2))).cauchy_map
  limit ψ := by
    have ht := (Real.continuous_sqrt.tendsto _).comp
      (((h.limit (ψ true)).pow 2).add ((h.limit (ψ false)).pow 2))
    rw [funext (distance_eq D P ψ)]
    simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      Real.sqrt_zero] using ht

end
end FromAxioms.EvaporationTag
