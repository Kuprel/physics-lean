import CheckWilson
import FromAxioms.WilsonTime

/-!
# A real-time test for the mass gap of a Wilson reconstruction

The common time bound in `UniformChange` is equivalent to a positive gap.
The proved bound in `local_change` depends on the localization radius.
The last theorem applies to decompositions with arbitrary spatial and
temporal separation.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open FromAxioms MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
attribute [local instance] InnerProductSpace.complexToReal

/-- Finite real linear combinations of spacetime translates of a single vector. -/
def translates (T : Hierarchy C) (x : T.H.carrier) :=
  Submodule.span ℝ (range fun z => T.theory.translations.operator z x)

variable {T : Hierarchy C}

theorem unitary_inner (T : Hierarchy C) (z : Spacetime) (x y : T.H.carrier) :
    ⟪T.theory.translations.operator z x,T.theory.translations.operator z y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let U : T.H.carrier →ₗᵢ[ℂ] T.H.carrier :=
    ⟨(T.theory.translations.operator z).toLinearMap, T.theory.translations.unitary z⟩
  exact U.inner_map_map x y

theorem real_symmetry (T : Hierarchy C) (z : Spacetime) (x y : T.H.carrier) :
    ⟪x,T.theory.translations.operator z y⟫_ℝ =
      ⟪y,T.theory.translations.operator (-z) x⟫_ℝ := by
  rw [real_inner_comm _ y,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
    ← unitary_inner T z (T.theory.translations.operator (-z) x) y]
  have e : T.theory.translations.operator z (T.theory.translations.operator (-z) x) = x := by
    rw [← ContinuousLinearMap.comp_apply,T.theory.translations.add,add_neg_cancel,
      T.theory.translations.identity,ContinuousLinearMap.id_apply]
  rw [e]

theorem positive_or_zero (h : T.Reconstructed) (x : T.H.carrier) :
    ∀ᵐ p ∂(T.theory.energyMomentum.diagonal x), 0 < WilsonTime.energy p ∨ p = 0 := by
  filter_upwards [cone_ae h x] with p hp
  exact (lt_or_ge 0 (time p)).imp_right (cone_zero hp)

/-- The positive-energy part of a vector can be selected using real
coefficients on its translates. Arbitrarily long translations are allowed. -/
theorem filter_real (h : T.Reconstructed) (x : T.H.carrier) (u : ℝ) :
    (spectrum T).cut u x ∈ (translates T x).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro y hy
  have orth (z : Spacetime) : ⟪y,T.theory.translations.operator z x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hy _ (Submodule.subset_span ⟨z,rfl⟩)
  have q (z : Spacetime) : ⟪x,T.theory.translations.operator z y⟫_ℝ = 0 :=
    (real_symmetry T z x y).trans (orth _)
  have d : T.theory.energyMomentum.diagonal (y+x) = T.theory.energyMomentum.diagonal (y-x) := by
    apply WilsonTime.cosine_unique (positive_or_zero h _) (positive_or_zero h _)
    intro z
    rw [h.axioms.w0.spectralRepresentation,h.axioms.w0.spectralRepresentation]
    rw [← RCLike.re_to_complex,← RCLike.re_to_complex]
    rw [← real_inner_eq_re_inner,← real_inner_eq_re_inner,map_add,map_sub,
      inner_add_left, inner_sub_left, inner_add_right, inner_add_right,
      inner_sub_right, inner_sub_right, orth z, q z]
    ring
  let P := spectrum T
  have l (w : T.H.carrier) :
      (T.theory.energyMomentum.diagonal w).real (P.low u) = ⟪w,P.cut u w⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex,
      show ⟪w,P.cut u w⟫_ℂ = _ from (P.eval (P.measurable_low u) w).symm, Complex.ofReal_re]
    rfl
  have e := (l (y+x)).symm.trans ((congrArg (fun m : Measure Spacetime => m.real (P.low u)) d).trans
    (l (y-x)))
  have s : ⟪x,P.cut u y⟫_ℝ = ⟪y,P.cut u x⟫_ℝ := by
    have a := (P.cut u).adjoint_inner_right x y
    rw [show (P.cut u).adjoint = P.cut u from P.adj (P.measurable_low u)] at a
    rw [real_inner_comm _ y, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, a]
  rw [map_add,map_sub, inner_add_left, inner_sub_left, inner_add_right,inner_add_right,
    inner_sub_right,inner_sub_right,s] at e
  change ⟪y,P.cut u x⟫_ℝ = 0
  linarith only [e]

end

section
variable {T : Hierarchy C} {x : T.H.carrier}

/-- Centering removes all nonpositive spectral weight. -/
theorem above_zero (h : T.Reconstructed) (a : ⟪T.theory.fields.vacuum.val,x⟫_ℂ = 0) :
    ∀ᵐ p ∂(T.theory.energyMomentum.diagonal x), 0 < time p := by
  let P := T.theory.energyMomentum
  let S := time ⁻¹' Ioi 0
  have ms : MeasurableSet S := measurableSet_Ioi.preimage (by unfold time; fun_prop)
  let y := P.projection Sᶜ x
  have k : P.projection S y = 0 := by
    change (P.projection S).comp (P.projection Sᶜ) x = 0
    rw [P.intersection ms ms.compl,inter_compl_self,P.empty,zero_apply]
  have z : P.diagonal y S = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    apply Complex.ofReal_injective
    rw [P.diagonalIdentity ms,k,inner_zero_right,Complex.ofReal_zero]
  obtain ⟨c,e⟩ := vacuum_only T h y z
  rw [ae_iff]
  change P.diagonal x Sᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  rw [P.diagonalIdentity ms.compl,Complex.ofReal_zero]
  change ⟪x,y⟫_ℂ = 0
  rw [← e,inner_smul_right,← inner_conj_symm,a,map_zero,mul_zero]

theorem low_support {u : ℝ} (e : (spectrum T).cut u x = x) :
    ∀ᵐ p ∂(T.theory.energyMomentum.diagonal x), time p ∈ Ioc 0 u := by
  let P := T.theory.energyMomentum
  let S := (spectrum T).low u
  have ms : MeasurableSet S := (spectrum T).measurable_low u
  have k : P.projection Sᶜ x = 0 := by
    calc
      _ = P.projection Sᶜ (P.projection S x) := by exact congrArg _ e.symm
      _ = 0 := by
        rw [← ContinuousLinearMap.comp_apply,P.intersection ms.compl ms,compl_inter_self,P.empty,zero_apply]
  rw [ae_iff]
  change P.diagonal x Sᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  rw [P.diagonalIdentity ms.compl,k,inner_zero_right,Complex.ofReal_zero]

theorem high_mass (h : T.Reconstructed) (a : ⟪T.theory.fields.vacuum.val,x⟫_ℂ = 0)
    (u : ℝ) :
    (T.theory.energyMomentum.diagonal x).real (time ⁻¹' Ioi u) =
      ‖x‖^2 - ‖(spectrum T).cut u x‖^2 := by
  let μ := T.theory.energyMomentum.diagonal x
  let S := (spectrum T).low u
  have d : time ⁻¹' Ioi u =ᵐ[μ] univ \ S := by
    filter_upwards [above_zero h a] with p hp
    change (u < time p) = (p ∈ univ \ (time ⁻¹' Ioc 0 u))
    simp [hp]
  calc
    _ = μ.real (univ \ S) := measureReal_congr d
    _ = μ.real univ - μ.real S := measureReal_sdiff (subset_univ S) ((spectrum T).measurable_low u)
    _ = _ := congrArg₂ (· - ·) (total T x) ((spectrum T).diagonal u x)

end

section
def Changes (T : Hierarchy C) (τ : ℝ) (x : T.H.carrier) : Prop :=
  ∃ t ∈ Ioc (0:ℝ) τ, ‖x‖/2 < ‖x - T.theory.translations.operator (WilsonTime.along t) x‖

variable {T : Hierarchy C} {x : T.H.carrier} {τ u : ℝ}

theorem motion (h : T.Reconstructed) (x : T.H.carrier) (t : ℝ) :
    ‖x - T.theory.translations.operator (WilsonTime.along t) x‖^2 =
      2 * WilsonTime.loss (T.theory.energyMomentum.diagonal x) t := by
  rw [norm_sub_sq (𝕜 := ℂ),WilsonTime.loss,total,h.axioms.w0.spectralRepresentation,
    T.theory.translations.unitary,RCLike.re_to_complex]
  ring

theorem change_of_small_cut (h : T.Reconstructed) (a : ⟪T.theory.fields.vacuum.val,x⟫_ℂ = 0)
    (hx : x ≠ 0) (ht : 0 < τ) (hu : 2 ≤ u*τ)
    (b : ‖(spectrum T).cut u x‖^2 ≤ ‖x‖^2 / 2) : Changes T τ x := by
  let μ := T.theory.energyMomentum.diagonal x
  have hp : 0 < μ.real univ := by rw [total]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have m : μ.real univ/2 ≤ μ.real (WilsonTime.energy ⁻¹' Ioi u) := by
    change μ.real univ/2 ≤ μ.real (time ⁻¹' Ioi u)
    rw [high_mass h a,total]
    linarith only [b]
  obtain ⟨t,b,d⟩ := WilsonTime.fast hp ht hu m
  refine ⟨t,b,?_⟩
  apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [motion h]
  rw [total] at d
  unfold μ at d
  linarith only [d]

/-- Every centered self-adjoint local excitation changes on the scale
of its localization radius, with a universal numerical constant. -/
theorem local_change (h : T.Reconstructed) {R : ℝ} (hr : 0 < R)
    (pair : (x,x) ∈ localPairs T R) (a : ⟪T.theory.fields.vacuum.val,x⟫_ℂ = 0)
    (hx : x ≠ 0) : Changes T (360*R) x := by
  let u := 1/(180*R)
  apply change_of_small_cut (u := u) h a hx (by positivity) (by unfold u; field_simp; norm_num)
  have l : R*u = 1/180 := by unfold u; field_simp
  have e := selfadjoint_bound h hr pair (by unfold u; positivity : 0 < u)
  rw [l] at e
  linarith only [e, sq_nonneg ‖x‖]

end

section
variable {T : Hierarchy C} {u τ : ℝ}

theorem slow_motion (h : T.Reconstructed) {x : T.H.carrier} (ev : (spectrum T).cut u x = x)
    (hu : 0 < u) (b : u*τ ≤ 1/4) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) τ) :
    ‖x - T.theory.translations.operator (WilsonTime.along t) x‖ ≤ ‖x‖/4 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [motion h]
  have e := WilsonTime.slow (μ := T.theory.energyMomentum.diagonal x) (u := u)
    (low_support ev) ht.1.le ((mul_le_mul_of_nonneg_left ht.2 hu.le).trans b)
  rw [total] at e
  linarith only [e]

/-- Slow motion of a strictly band-limited state can be witnessed by
a finite sum of translates, with no spectral projections in the witness. -/
theorem slow_probe (h : T.Reconstructed) (x : T.H.carrier)
    (hu : 0 < u) (b : u*τ ≤ 1/4) (nz : (spectrum T).cut u x ≠ 0) :
    ∃ y ∈ translates T x, y ≠ 0 ∧ ¬ Changes T τ y := by
  let v := (spectrum T).cut u x
  have p : 0 < ‖v‖ := norm_pos_iff.mpr nz
  have mem : v ∈ closure (translates T x : Set T.H.carrier) := filter_real h x u
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp mem (‖v‖/16) (by positivity)
  rw [dist_eq_norm] at d
  have a := norm_sub_norm_le v y
  have q : 0 < ‖y‖ := by linarith only [p,a,d]
  refine ⟨y,hy,norm_pos_iff.mp q,?_⟩
  rintro ⟨t,ht,fast⟩
  let U := T.theory.translations.operator (WilsonTime.along t)
  have e : (spectrum T).cut u v = v := (spectrum T).nested le_rfl _
  have w : ‖v - U v‖ ≤ ‖v‖/4 := slow_motion h e hu b ht
  have f : ‖y - U y‖ ≤ ‖v-y‖ + ‖v - U v‖ + ‖v-y‖ := by
    calc
      _ = ‖(y - v) + (v - U v) + U (v-y)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖y-v‖ + ‖v - U v‖ + ‖U (v-y)‖ :=
        (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
      _ = _ := by rw [norm_sub_rev y v, T.theory.translations.unitary]
  change ‖y‖/2 < ‖y - U y‖ at fast
  linarith only [a,d,w,f,fast,p]

end

abbrev Word (T : Hierarchy C) := List (T.labels.carrier × YangMills.TestFunction)

def product (T : Hierarchy C) : Word T → Op T
  | [] => 1
  | (a,f)::w => T.theory.fields.field a f * product T w

def reversed (T : Hierarchy C) : Word T → Op T
  | [] => 1
  | (a,f)::w => reversed T w *
      T.theory.fields.field (T.theory.adjointLabel a) (conjugateTest f)

theorem product_vector (T : Hierarchy C) (w : Word T) :
    create T (product T w) = (T.theory.fields.vector w).val := by
  have e : product T w T.theory.fields.vacuum = T.theory.fields.vector w := by
    induction w with
    | nil => rfl
    | cons p w ih =>
      obtain ⟨a,f⟩ := p
      rw [product,Module.End.mul_apply,ih,FieldSystem.vector]
  exact congrArg Subtype.val e

theorem product_pair {T : Hierarchy C} (h : T.Reconstructed) (w : Word T) :
    Paired T (product T w) (reversed T w) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons p w ih =>
    obtain ⟨a,f⟩ := p
    intro v y
    rw [product, reversed, Module.End.mul_apply, h.axioms.w1.adjoint, ih, Module.End.mul_apply]

/-- Real and imaginary Hermitian parts use c=1 and c=i, up to a real factor. -/
def observable (T : Hierarchy C) (w : Word T) (c : ℂ) : Op T :=
  c • product T w + (starRingEnd ℂ c) • reversed T w

theorem hermitian {T : Hierarchy C} (h : T.Reconstructed) (w : Word T) (c : ℂ) :
    Paired T (observable T w c) (observable T w c) := by
  intro v y
  simp only [observable,LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul, inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    starRingEnd_self_apply,(product_pair h w) v y,(product_pair h w).symm v y]
  ring

def centered (T : Hierarchy C) (x : T.H.carrier) :=
  x - ⟪T.theory.fields.vacuum.val,x⟫_ℂ • T.theory.fields.vacuum.val

def signal (T : Hierarchy C) (w : Word T) (c : ℂ) :=
  centered T (create T (observable T w c))

theorem centered_orth {T : Hierarchy C} (h : T.Reconstructed) (x : T.H.carrier) :
    ⟪T.theory.fields.vacuum.val,centered T x⟫_ℂ = 0 := by
  rw [centered,inner_sub_right,inner_smul_right, inner_self_eq_norm_sq_to_K,
    h.axioms.w1.domain.normalizedVacuum]
  simp

theorem translates_orth {T : Hierarchy C} (h : T.Reconstructed) (w : Word T) (c : ℂ)
    {y : T.H.carrier} (hy : y ∈ translates T (signal T w c)) :
    ⟪T.theory.fields.vacuum.val,y⟫_ℂ = 0 := by
  let Ω := T.theory.fields.vacuum.val
  have k : translates T (signal T w c) ≤ (LinearMap.ker (innerₛₗ ℂ Ω)).restrictScalars ℝ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change ⟪Ω,T.theory.translations.operator z (signal T w c)⟫_ℂ = 0
    have v : T.theory.translations.operator z Ω = Ω := by
      rw [← T.theory.translationCompatibility]
      exact h.axioms.w2.vacuumInvariant _
    have eq := unitary_inner T z Ω (signal T w c)
    rw [v] at eq
    exact eq.trans (centered_orth h _)
  exact k hy

section
/-- The exact support condition on each factor of a word. -/
def Inside (T : Hierarchy C) (R : ℝ) (w : Word T) : Prop :=
  ∀ a ∈ w, tsupport a.2 ⊆ region R

variable {T : Hierarchy C} {R : ℝ} {w : Word T}

theorem inside_product (i : Inside T R w) :
    LocalOp T R (product T w) ∧ LocalOp T R (reversed T w) := by
  induction w with
  | nil => exact ⟨.one,.one⟩
  | cons p w ih =>
    obtain ⟨a,f⟩ := p
    obtain ⟨a₁,a₂⟩ := ih (fun _ l => i _ (List.mem_cons_of_mem _ l))
    have s : tsupport f ⊆ region R := i (a,f) List.mem_cons_self
    have cs : tsupport (conjugateTest f) ⊆ tsupport f :=
      tsupport_comp_subset (g := starRingEnd ℂ) (map_zero _) f
    rw [product,reversed]
    exact ⟨.mul (.field _ _ s) a₁, .mul a₂ (.field _ _ (cs.trans s))⟩

theorem centered_local {A : Op T} (a : LocalOp T R A) (pair : Paired T A A) :
    (centered T (create T A),centered T (create T A)) ∈ localPairs T R := by
  let Ω := T.theory.fields.vacuum
  let c := ⟪Ω.val,create T A⟫_ℂ
  have real : starRingEnd ℂ c = c := by
    unfold c create
    rw [inner_conj_symm]
    exact pair Ω Ω
  let B := A + (-c) • (1 : Op T)
  have l : LocalOp T R B := a.add (.smul _ .one)
  have p : Paired T B B := by
    intro v y
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_add, Submodule.coe_smul, inner_add_left, inner_add_right,inner_smul_left,
      inner_smul_right,pair v y,map_neg,real]
  have q : centered T (create T A) = create T B := by
    change create T A - c • Ω.val = _
    simp only [B,create,LinearMap.add_apply,LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_add,Submodule.coe_neg,Submodule.coe_smul,neg_smul,sub_eq_add_neg,Ω]
  exact subset_closure ⟨B,B,l,l,p,by rw [q]⟩

theorem signal_local (h : T.Reconstructed) (i : Inside T R w) (c : ℂ) :
    (signal T w c, signal T w c) ∈ localPairs T R := by
  obtain ⟨l,r⟩ := inside_product i
  exact centered_local (.add (.smul _ l) (.smul _ r)) (hermitian h w c)

end

section
variable {T : Hierarchy C}

theorem vacuum_cut (h : T.Reconstructed) (u : ℝ) :
    (spectrum T).cut u T.theory.fields.vacuum.val = 0 := by
  let Ω := T.theory.fields.vacuum.val
  have d : T.theory.energyMomentum.diagonal Ω = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext z
    rw [h.axioms.w0.spectralRepresentation, ← T.theory.translationCompatibility,
      h.axioms.w2.vacuumInvariant,inner_self_eq_norm_sq_to_K, h.axioms.w1.domain.normalizedVacuum,
      charFun_dirac]
    simp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← (spectrum T).diagonal]
  change (T.theory.energyMomentum.diagonal Ω).real (time ⁻¹' Ioc 0 u) = 0
  rw [d,measureReal_def,Measure.dirac_apply]
  simp [time]

theorem cut_signal (h : T.Reconstructed) (u : ℝ) (w : Word T) (c : ℂ) :
    (spectrum T).cut u (signal T w c) =
      c • (spectrum T).cut u (create T (product T w)) +
      starRingEnd ℂ c • (spectrum T).cut u (create T (reversed T w)) := by
  rw [signal,centered,map_sub,map_smul,vacuum_cut h,smul_zero,sub_zero]
  simp only [create,observable,LinearMap.add_apply, LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul,map_add,map_smul]

/-- Every nonzero positive-energy window is detected by one Hermitian
part of one field word. Schwartz smearing is unrestricted. -/
theorem detect_word (h : T.Reconstructed) {u : ℝ} (nz : (spectrum T).cut u ≠ 0) :
    ∃ w : Word T, ∃ c : ℂ, (c = 1 ∨ c = Complex.I) ∧ (spectrum T).cut u (signal T w c) ≠ 0 := by
  by_contra! invisible
  let P := (spectrum T).cut u
  have k : T.theory.fields.domain ≤ LinearMap.ker P.toLinearMap := by
    rw [h.axioms.w1.domain.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change P (T.theory.fields.vector w).val = 0
    rw [← product_vector T]
    have a := invisible w 1 (Or.inl rfl)
    have b := invisible w Complex.I (Or.inr rfl)
    rw [cut_signal h, map_one, one_smul,one_smul] at a
    rw [cut_signal h,Complex.conj_I, neg_smul,← sub_eq_add_neg,← smul_sub] at b
    have e := sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_left Complex.I_ne_zero)
    rw [← e,← two_smul ℂ] at a
    exact (smul_eq_zero.mp a).resolve_left two_ne_zero
  apply nz
  apply ContinuousLinearMap.ext
  intro v
  have cl : IsClosed (LinearMap.ker P.toLinearMap : Set T.H.carrier) :=
    isClosed_eq P.continuous continuous_const
  exact closure_minimal k cl (h.axioms.w1.domain.denseDomain v)

end

section
/-- A real-time statement with no spectral projections. The time bound
is shared across words, test functions, and translation coefficients. -/
def UniformChange (T : Hierarchy C) (τ : ℝ) : Prop :=
  ∀ w : Word T, ∀ c : ℂ, c = 1 ∨ c = Complex.I →
    ∀ y ∈ translates T (signal T w c), y ≠ 0 → Changes T τ y

variable {T : Hierarchy C}

theorem gap_of_change (h : T.Reconstructed) {τ : ℝ} (ht : 0 < τ) (b : UniformChange T τ) :
    (spectrum T).cut (1/(4*τ)) = 0 := by
  by_contra nz
  obtain ⟨w,c,hc,d⟩ := detect_word h nz
  have a : 1/(4*τ)*τ ≤ 1/4 := le_of_eq (by field_simp)
  obtain ⟨y,m,n,k⟩ := slow_probe h _ (by positivity) a d
  exact k (b w c hc y m n)

/-- A gap of width u gives one common time bound 2/u. Conversely
a common time bound τ excludes all positive energies through 1/(4τ). -/
theorem change_criterion (h : T.Reconstructed) :
    (spectrum T).Gap ↔ ∃ τ : ℝ, 0 < τ ∧ UniformChange T τ := by
  constructor
  · rintro ⟨u,hu,e⟩
    refine ⟨2/u,by positivity,fun w c _ y hy n => ?_⟩
    apply change_of_small_cut (u := u) h (translates_orth h w c hy) n (by positivity)
    · exact le_of_eq (by field_simp)
    rw [e,zero_apply,norm_zero,zero_pow (by decide)]
    positivity
  rintro ⟨τ,ht,b⟩
  exact ⟨_,by positivity,gap_of_change h ht b⟩

theorem gapless_signals (h : T.Reconstructed) (no : ¬ (spectrum T).Gap) {τ : ℝ} (ht : 0 < τ) :
    ∃ w : Word T, ∃ c : ℂ, (c = 1 ∨ c = Complex.I) ∧
      ∃ y ∈ translates T (signal T w c), y ≠ 0 ∧ ¬ Changes T τ y ∧
        ∀ R : ℝ, 0 < R → (y,y) ∈ localPairs T R → τ < 360*R := by
  have bad : ¬ UniformChange T τ := fun b => no ((change_criterion h).mpr ⟨τ,ht,b⟩)
  unfold UniformChange at bad
  push Not at bad
  obtain ⟨w,c,hc,y,hy,n,k⟩ := bad
  refine ⟨w,c,hc,y,hy,n,k,fun R hr pair => ?_⟩
  obtain ⟨t,a,l⟩ := local_change h hr pair (translates_orth h w c hy) n
  exact lt_of_not_ge (fun e => k ⟨t,⟨a.1,a.2.trans e⟩,l⟩)

end

section
variable {T : Hierarchy C}

theorem translated_norm (h : T.Reconstructed) (u : ℝ) (z : Spacetime) (x : T.H.carrier) :
    ‖(spectrum T).cut u (T.theory.translations.operator z x)‖ =
      ‖(spectrum T).cut u x‖ := by
  let U := T.theory.translations
  have d : T.theory.energyMomentum.diagonal (U.operator z x) =
      T.theory.energyMomentum.diagonal x := by
    apply Measure.ext_of_charFun
    funext w
    rw [h.axioms.w0.spectralRepresentation, h.axioms.w0.spectralRepresentation]
    have e : U.operator w (U.operator z x) = U.operator z (U.operator w x) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        U.add, U.add, add_comm w z]
    change ⟪U.operator z x,U.operator w (U.operator z x)⟫_ℂ = _
    rw [e,unitary_inner T]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (spectrum T).diagonal,← (spectrum T).diagonal]
  exact congrArg (fun m : Measure Spacetime => m.real ((spectrum T).low u)) d

/-- The bound for a finite sum is independent of the distances between
the pieces. Scalar coefficients can be included in the vectors. -/
theorem pieces (h : T.Reconstructed) {ι : Type} (s : Finset ι)
    (x : ι → T.H.carrier) (z : ι → Spacetime) (R : ι → ℝ)
    (a : ∀ i ∈ s, 0 < R i ∧ (x i,x i) ∈ localPairs T (R i)) {u : ℝ} (hu : 0 < u) :
    ‖(spectrum T).cut u (∑ i ∈ s, T.theory.translations.operator (z i) (x i))‖ ≤
      125 * u * ∑ i ∈ s, R i * ‖x i‖ := by
  rw [map_sum,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  obtain ⟨hr,m⟩ := a i hi
  rw [translated_norm h]
  apply le_of_sq_le_sq _ (by positivity)
  apply (selfadjoint_bound h hr m hu).trans
  nlinarith only [sq_nonneg (R i * u * ‖x i‖)]

end

/-- A long-lived signal forces a large sum of radius times norm in
every localized approximation, even with arbitrary spacetime centers. -/
theorem long_lived {T : Hierarchy C} (h : T.Reconstructed) {τ : ℝ} (ht : 0 < τ)
    {y : T.H.carrier} (hy : ⟪T.theory.fields.vacuum.val,y⟫_ℂ = 0)
    (n : y ≠ 0) (k : ¬ Changes T τ y)
    {ι : Type} (s : Finset ι) (x : ι → T.H.carrier) (z : ι → Spacetime) (R : ι → ℝ)
    (a : ∀ i ∈ s, 0 < R i ∧ (x i,x i) ∈ localPairs T (R i))
    (near : ‖y - ∑ i ∈ s, T.theory.translations.operator (z i) (x i)‖ ≤ ‖y‖/4) :
    τ * ‖y‖ < 600 * ∑ i ∈ s, R i * ‖x i‖ := by
  let u := 2/τ
  let P := (spectrum T).cut u
  let v := ∑ i ∈ s, T.theory.translations.operator (z i) (x i)
  let B := ∑ i ∈ s, R i * ‖x i‖
  have d : ‖y‖^2/2 < ‖P y‖^2 := by
    by_contra! m
    exact k (change_of_small_cut (u := u) h hy n ht (le_of_eq (by unfold u; field_simp)) m)
  have l : 2/3 * ‖y‖ < ‖P y‖ := by
    apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
    linarith only [d, sq_nonneg ‖y‖]
  have q : ‖P y‖ - ‖P v‖ ≤ ‖y‖/4 := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact ((spectrum T).contract u _).trans near
  have r : ‖P v‖ ≤ 125 * u * B := pieces h s x z R a (by unfold u; positivity)
  have e : τ * u = 2 := by unfold u; field_simp
  have b : 5/12 * ‖y‖ < 125 * u * B := by linarith only [l,q,r]
  change τ * ‖y‖ < 600 * B
  linarith only [mul_lt_mul_of_pos_left b ht,congrArg (fun w => w*B) e]

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.local_change
#print axioms WilsonPublicCheck.filter_real
#print axioms WilsonPublicCheck.signal_local
#print axioms WilsonPublicCheck.change_criterion
#print axioms WilsonPublicCheck.gapless_signals
#print axioms WilsonPublicCheck.long_lived
