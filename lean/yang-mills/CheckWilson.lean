import ChallengeSpec
import FromAxioms.WilsonClustering
import FromAxioms.WilsonLocalization
import FromAxioms.WilsonSpectrum

/-!
# Checks against the public Wilson challenge

Checked against https://github.com/yang-mills-group/OpenAI-YM-20261028
Revision 3456e5e75cf8d4cd558955a5c7638fba2d68f464.

The proofs use the three public interface files and apply to every matching
reconstruction. The upstream construction proof is independent of this check.
The lattice estimate is for bounded continuous real observables and counts
separation along axis zero. The spectral test uses the public time coordinate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open FromAxioms MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

def spectrum (T : Hierarchy C) : WilsonSpectrum.Resolution Spacetime T.H.carrier where
  energy := time
  measurable := by unfold time; fun_prop
  proj := T.theory.energyMomentum.projection
  mul := T.theory.energyMomentum.intersection
  adj := T.theory.energyMomentum.selfAdjoint
  diag := T.theory.energyMomentum.diagonal
  eval := T.theory.energyMomentum.diagonalIdentity

/-- A common low-energy constant on just one ball of approximable field
vectors is equivalent to a gap in the selected phase. -/
theorem test (T : Hierarchy C) (h : T.Reconstructed) :
    (∃ d : ℝ, 0 < d ∧ T.theory.energyMomentum.projection (time ⁻¹' Ioc 0 d) = 0) ↔
    ∃ M : ℝ, 0 ≤ M ∧ (interior (closure ((T.theory.fields.domain : Set T.H.carrier) ∩
      {x | ∀ u ∈ Ioc (0:ℝ) 1,
        (T.theory.energyMomentum.diagonal x).real (time ⁻¹' Ioc 0 u) ≤ M * u^2}))).Nonempty :=
  (spectrum T).dense_criterion h.axioms.w1.domain.denseDomain

theorem alternative (T : Hierarchy C) (h : ¬ (spectrum T).Gap) :
    ∃ y : T.H.carrier, T.theory.energyMomentum.projection (time ⁻¹' Ioc 0 1) y = y ∧
      ∀ M ε : ℝ, 0 < ε → ∃ u ∈ Ioc (0:ℝ) 1, u < ε ∧ M*u^2 <
        (T.theory.energyMomentum.diagonal y).real (time ⁻¹' Ioc 0 u) :=
  (spectrum T).obstruction h

theorem running (h : WilsonRegularity C) :
    WilsonLocal.Running (fun n => (C.denominator n).val) C.beta := by
  simpa only [WilsonLocal.Running,WilsonFamily.mesh,inv_inv] using h.running

theorem scaling (h : WilsonRegularity C) (p : ℕ → ℕ) :
    (∀ᶠ n : ℕ in atTop, ∀ k, 1/1152 < C.beta n k) ∧
    Tendsto (fun n => -((C.denominator n).val : ℝ) * Real.log
      (1 - Real.exp (-2 * C.beta n (p n) *
        (3 * ((C.period (p n)).val * (C.denominator n).val)^3 : ℕ)))) atTop (𝓝 0) :=
  (running h).limit C.denominatorStrict (fun k => (C.period k).val) p (fun k => (C.period k).pos)

theorem cone_zero {p : Spacetime} (hc : p ∈ forwardCone) (ht : time p ≤ 0) : p = 0 := by
  have b : ‖spatial p‖ ≤ time p := hc
  have s : spatial p = 0 := norm_le_zero_iff.mp (b.trans ht)
  have t : time p = 0 := le_antisymm ht ((norm_nonneg _).trans b)
  apply PiLp.ext
  intro i
  induction i using Fin.lastCases with
  | last => exact t
  | cast j => exact congrArg (fun v : YangMills.Space => v j) s

theorem cone_ae {T : Hierarchy C} (h : T.Reconstructed) (v : T.H.carrier) :
    ∀ᵐ p ∂(T.theory.energyMomentum.diagonal v), p ∈ forwardCone := by
  have c : IsClosed forwardCone := by
    apply isClosed_le
    · apply Continuous.norm
      unfold spatial
      fun_prop
    unfold time
    fun_prop
  rw [ae_iff]
  change T.theory.energyMomentum.diagonal v forwardConeᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, T.theory.energyMomentum.diagonalIdentity c.measurableSet.compl,
    h.axioms.w0.positiveEnergy, zero_apply, inner_zero_right]

/-- The spectral complement of positive energies acts only on the vacuum.
This concerns arbitrary states of the selected theory. -/
theorem vacuum_only (T : Hierarchy C) (h : T.Reconstructed) (v : T.H.carrier)
    (zero : (T.theory.energyMomentum.diagonal v) (time ⁻¹' Ioi 0) = 0) :
    ∃ c : ℂ, c • T.theory.fields.vacuum.val = v := by
  let P := T.theory.energyMomentum
  let μ := P.diagonal v
  have s : ∀ᵐ p ∂μ, p ∈ forwardCone := cone_ae h v
  have q : ∀ᵐ p ∂μ, time p ≤ 0 := by
    rw [ae_iff]
    simp only [not_le]
    exact zero
  have a : ∀ᵐ p ∂μ, p = 0 := by
    filter_upwards [s,q] with p hp zp
    exact cone_zero hp zp
  apply h.axioms.w0.uniqueVacuum
  intro t
  have e : charFun μ t = charFun μ 0 := by
    unfold charFun
    apply integral_congr_ae
    filter_upwards [a] with p hp
    simp [hp]
  let U := T.theory.translations
  have m : ⟪v,U.operator t v⟫_ℂ = ⟪v,v⟫_ℂ := by
    have e' := (h.axioms.w0.spectralRepresentation v t).symm.trans
      (e.trans (h.axioms.w0.spectralRepresentation v 0))
    rw [T.theory.translations.identity,ContinuousLinearMap.id_apply] at e'
    exact e'
  have b : ‖v - U.operator t v‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),m,U.unitary,inner_self_eq_norm_sq_to_K]
    change ‖v‖^2 - 2 * ((‖v‖ : ℂ)^2).re + ‖v‖^2 = 0
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b))).symm

theorem positive_weight (T : Hierarchy C) (h : T.Reconstructed) (v : T.H.carrier)
    (hv : v ≠ 0) (ho : ⟪T.theory.fields.vacuum.val,v⟫_ℂ = 0) :
    0 < (T.theory.energyMomentum.diagonal v) (time ⁻¹' Ioi 0) := by
  by_contra! a
  obtain ⟨c,hc⟩ := vacuum_only T h v (nonpos_iff_eq_zero.mp a)
  rw [← hc,inner_smul_right,inner_self_eq_norm_sq_to_K,h.axioms.w1.domain.normalizedVacuum] at ho
  simp at ho
  rw [ho,zero_smul] at hc
  exact hv hc.symm

def energyLaw (T : Hierarchy C) (v : T.H.carrier) : Measure ℝ :=
  (T.theory.energyMomentum.diagonal v).map time

theorem positive_energy (T : Hierarchy C) (h : T.Reconstructed) (v : T.H.carrier)
    (hv : v ≠ 0) (ho : ⟪T.theory.fields.vacuum.val,v⟫_ℂ = 0) :
    ∃ E : ℝ, 0 < E ∧ E ∈ (energyLaw T v).support := by
  have a : 0 < energyLaw T v (Ioi 0) := by
    rw [energyLaw,Measure.map_apply (show Measurable time by unfold time; fun_prop) measurableSet_Ioi]
    exact positive_weight T h v hv ho
  exact Measure.nonempty_inter_support_of_pos a

theorem mass_criterion (T : Hierarchy C) :
    (∃ d : ℝ, 0 < d ∧ ∀ (v : T.H.carrier) E, E ∈ Ioo 0 d → E ∉ (energyLaw T v).support) ↔
      ¬ IsMeagre {v : T.H.carrier | ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioc (0:ℝ) 1,
        (T.theory.energyMomentum.diagonal v).real (time ⁻¹' Ioc 0 u) ≤ M*u^2} := by
  let P := spectrum T
  have eq (v : T.H.carrier) (u : ℝ) : energyLaw T v (Ioc 0 u) = 0 ↔ P.cut u v = 0 := by
    rw [energyLaw,Measure.map_apply (show Measurable time by unfold time; fun_prop) measurableSet_Ioc,
      ← measureReal_eq_zero_iff (by finiteness)]
    change (P.diag v).real (P.low u) = 0 ↔ _
    rw [P.diagonal,sq_eq_zero_iff,norm_eq_zero]
  change _ ↔ ¬ IsMeagre P.controlled
  rw [← P.criterion]
  constructor
  · rintro ⟨d,hd,b⟩
    refine ⟨d/2,by positivity,?_⟩
    ext v
    apply (eq v _).mp
    by_contra k
    obtain ⟨E,a,m⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr k)
    exact b v E ⟨a.1,a.2.trans_lt (by linarith only [hd])⟩ m
  rintro ⟨d,hd,k⟩
  refine ⟨d,hd,fun v E a h => ?_⟩
  have z := (eq v d).mpr (by rw [k]; rfl)
  have p := (Measure.mem_support_iff_forall E).mp h _ (Ioo_mem_nhds a.1 a.2)
  exact p.not_ge ((measure_mono Ioo_subset_Ioc_self).trans_eq z)

/-- A gapless phase would have unit vectors at arbitrarily low energy
whose overlaps are simultaneously small against every state satisfying
the quadratic estimate, at the rate given by that state's own constant. -/
theorem low_vectors (T : Hierarchy C) (h : ¬ (spectrum T).Gap)
    (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ v : T.H.carrier, ‖v‖ = 1 ∧ (spectrum T).cut u v = v ∧
      ∀ (M : ℝ) (x : T.H.carrier), x ∈ (spectrum T).level M → ‖⟪v,x⟫_ℂ‖^2 ≤ M * u^2 := by
  let P := spectrum T
  have e : ∃ z, P.cut u z ≠ 0 := by
    by_contra! a
    exact h ⟨u,hu.1,ContinuousLinearMap.ext a⟩
  obtain ⟨z,hz⟩ := e
  let v := (‖P.cut u z‖⁻¹ : ℂ) • P.cut u z
  have n : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have q : P.cut u v = v := by
    unfold v
    rw [map_smul,P.nested le_rfl]
  refine ⟨v,n,q,fun M x hx => ?_⟩
  have a := (P.cut u).adjoint_inner_left x v
  rw [show (P.cut u).adjoint = P.cut u from P.adj (P.measurable_low u),q] at a
  have b := norm_inner_le_norm (𝕜 := ℂ) v (P.cut u x)
  rw [← a,n,one_mul] at b
  have c := hx u hu
  rw [P.diagonal] at c
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans c

/-- Fixed accuracy suffices. No rate of convergence to individual vectors
in the field domain is required. -/
theorem overlap_gap (T : Hierarchy C) (M c : ℝ) (hc : 0 < c)
    (detect : ∀ v : T.H.carrier, ‖v‖ = 1 → (spectrum T).cut 1 v = v →
      ∃ x : T.theory.fields.domain, x.val ∈ (spectrum T).level M ∧ c ≤ ‖⟪v,x.val⟫_ℂ‖^2) :
    (spectrum T).Gap := by
  by_contra a
  let u := min 1 (c / (|M| + 1))
  have p : 0 < u := by unfold u; positivity
  have b : u ≤ 1 := min_le_left _ _
  obtain ⟨v,hv,hv',k⟩ := low_vectors T a u ⟨p,b⟩
  have e : (spectrum T).cut 1 v = v := by
    let P := spectrum T
    have l : P.low u ⊆ P.low 1 := fun _ t => ⟨t.1,t.2.trans b⟩
    have w : (P.cut 1).comp (P.cut u) = P.cut u := by
      unfold WilsonSpectrum.Resolution.cut
      rw [P.mul (P.measurable_low 1) (P.measurable_low u),inter_eq_self_of_subset_right l]
    have j := DFunLike.congr_fun w v
    rw [ContinuousLinearMap.comp_apply,show P.cut u v = v from hv'] at j
    exact j
  obtain ⟨x,hx,d⟩ := detect v hv e
  have t := d.trans (k M x.val hx)
  have r : u * (|M|+1) ≤ c := (le_div_iff₀ (by positivity : 0 < |M|+1)).mp (min_le_right _ _)
  have w := mul_le_mul_of_nonneg_left (pow_le_of_le_one p.le b (by decide : (2:ℕ) ≠ 0))
    (abs_nonneg M)
  linarith only [t,r,p,w,mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg u)]

/-! ## Localization of field polynomials -/

section
/-- A bounded region adapted to the three coordinate directions. -/
def region (R : ℝ) : Set Spacetime :=
  {x | ∀ d : Fin 3, |time x| + |x d.castSucc| < R}

abbrev Op (T : Hierarchy C) := Module.End ℂ T.theory.fields.domain

/-- Finite polynomials in fields smeared inside one region. -/
inductive LocalOp (T : Hierarchy C) (R : ℝ) : Op T → Prop where
  | one : LocalOp T R 1
  | field (a : T.labels.carrier) (f : YangMills.TestFunction) (s : tsupport f ⊆ region R) :
      LocalOp T R (T.theory.fields.field a f)
  | add {A B} : LocalOp T R A → LocalOp T R B → LocalOp T R (A+B)
  | mul {A B} : LocalOp T R A → LocalOp T R B → LocalOp T R (A*B)
  | smul (c : ℂ) {A} : LocalOp T R A → LocalOp T R (c • A)

def Paired (T : Hierarchy C) (A B : Op T) : Prop :=
  ∀ v w : T.theory.fields.domain, ⟪(A v).val,w.val⟫_ℂ = ⟪v.val,(B w).val⟫_ℂ

def create (T : Hierarchy C) (A : Op T) := (A T.theory.fields.vacuum).val

variable {T : Hierarchy C} {A B : Op T} {R : ℝ}

theorem Paired.symm (h : Paired T A B) : Paired T B A := by
  intro v w
  rw [← inner_conj_symm, ← h w v, inner_conj_symm]

theorem LocalOp.adjoint (a : LocalOp T R A) (h : T.Reconstructed) :
    ∃ B, LocalOp T R B ∧ Paired T A B := by
  induction a with
  | one => exact ⟨1,.one,fun _ _ => rfl⟩
  | field a f s =>
    have cs : tsupport (conjugateTest f) ⊆ tsupport f :=
      tsupport_comp_subset (g := starRingEnd ℂ) (map_zero _) f
    exact ⟨_, .field (T.theory.adjointLabel a) (conjugateTest f) (cs.trans s), h.axioms.w1.adjoint a f⟩
  | add _ _ l r =>
    obtain ⟨X,hx,x⟩ := l
    obtain ⟨Y,hy,y⟩ := r
    refine ⟨X+Y,.add hx hy,fun v w => ?_⟩
    simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right, x v w, y v w]
  | mul _ _ l r =>
    obtain ⟨X,hx,x⟩ := l
    obtain ⟨Y,hy,y⟩ := r
    refine ⟨Y*X,.mul hy hx,fun v w => ?_⟩
    rw [Module.End.mul_apply, x, y, Module.End.mul_apply]
  | smul c _ ih =>
    obtain ⟨X,hx,x⟩ := ih
    refine ⟨_,.smul (starRingEnd ℂ c) hx,fun v w => ?_⟩
    simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_left, inner_smul_right, x v w]

end

theorem shifted_support (T : Hierarchy C) (z : Spacetime) (f : YangMills.TestFunction)
    {y : Spacetime} (hy : y ∈ tsupport
      (T.theory.poincare.onTests (T.theory.poincare.pureTranslation z) f)) :
    y-z ∈ tsupport f := by
  let P := T.theory.poincare
  have e : ⇑(P.onTests (P.pureTranslation z) f) = f ∘ Homeomorph.subRight z := by
    funext x
    rw [P.pullback, (P.translationCoordinates z).1, (P.translationCoordinates z).2, inv_one]
    rfl
  rw [e, tsupport_comp_eq_preimage] at hy
  exact hy

theorem separated {R : ℝ} {x y z : Spacetime} (hx : x ∈ region R) (hy : y-z ∈ region R)
    (ht : |time z| ≤ R) (hd : ∃ d : Fin 3, 3*R ≤ |z d.castSucc|) : x-y ∈ spacelike := by
  obtain ⟨d,h⟩ := hd
  let i := d.castSucc
  have a : |time x| + |x i| < R := hx d
  have b : |time y - time z| + |y i - z i| < R := hy d
  have c : |z i| ≤ |x i| + |x i - y i| + |y i - z i| := by
    linarith only [abs_sub_le (x i) (y i) (z i), abs_sub (x i) (x i - z i),
      show |x i - (x i - z i)| = |z i| by rw [sub_sub_cancel]]
  have t : |time (x-y)| ≤ |time x| + |time y - time z| + |time z| := by
    change |time x - time y| ≤ _
    linarith only [abs_sub (time x) (time y), abs_add_le (time y - time z) (time z),
      show |time y - time z + time z| = |time y| by rw [sub_add_cancel]]
  have q : |x i - y i| ≤ ‖spatial (x-y)‖ := PiLp.norm_apply_le (spatial (x-y)) d
  have lt : |time (x-y)| < ‖spatial (x-y)‖ := by
    change 3*R ≤ |z i| at h
    linarith only [a,b,c,t,q,ht,h]
  change time (x-y)^2 - ‖spatial (x-y)‖^2 < 0
  apply sub_neg.mpr
  exact sq_lt_sq.mpr (lt.trans_le (le_abs_self _))

theorem local_shift_commute {T : Hierarchy C} (h : T.Reconstructed) {R : ℝ}
    {A : Op T} (ha : LocalOp T R A) (z : Spacetime)
    (ht : |time z| ≤ R) (hd : ∃ d : Fin 3, 3*R ≤ |z d.castSucc|)
    (b : T.labels.carrier) (f : YangMills.TestFunction) (hf : tsupport f ⊆ region R) :
    Commute A (T.theory.fields.field b
      (T.theory.poincare.onTests (T.theory.poincare.pureTranslation z) f)) := by
  induction ha with
  | one => exact Commute.one_left _
  | field a g hg =>
    apply LinearMap.ext
    exact h.axioms.w3.locality _ _ _ _ fun _ hx _ hy =>
      separated (hg hx) (hf (shifted_support T z f hy)) ht hd
  | add _ _ l r => exact l.add_left r
  | mul _ _ l r => exact l.mul_left r
  | smul c _ ih => exact ih.smul_left c

section
variable {T : Hierarchy C}

def move (h : T.Reconstructed) (z : Spacetime) : Op T where
  toFun v := ⟨T.theory.translations.operator z v.val, by
    rw [← T.theory.translationCompatibility]
    exact h.axioms.w2.domainInvariant _ v.property⟩
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' c v := Subtype.ext (map_smul _ _ _)

theorem move_vacuum (h : T.Reconstructed) (z : Spacetime) :
    move h z T.theory.fields.vacuum = T.theory.fields.vacuum := by
  apply Subtype.ext
  change T.theory.translations.operator z _ = _
  rw [← T.theory.translationCompatibility, h.axioms.w2.vacuumInvariant]

theorem move_inverse (h : T.Reconstructed) (z : Spacetime) : move h z * move h (-z) = 1 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change ((T.theory.translations.operator z).comp (T.theory.translations.operator (-z))) v.val = v.val
  rw [T.theory.translations.add, add_neg_cancel, T.theory.translations.identity]
  rfl

theorem move_inner (h : T.Reconstructed) (z : Spacetime) (v w : T.theory.fields.domain) :
    ⟪(move h z v).val,(move h z w).val⟫_ℂ = ⟪v.val,w.val⟫_ℂ := by
  let U : T.H.carrier →ₗᵢ[ℂ] T.H.carrier :=
    ⟨(T.theory.translations.operator z).toLinearMap, T.theory.translations.unitary z⟩
  exact U.inner_map_map v.val w.val

theorem move_field (h : T.Reconstructed) (z : Spacetime)
    (a : T.labels.carrier) (f : YangMills.TestFunction) :
    move h z * T.theory.fields.field a f * move h (-z) =
      T.theory.fields.field (T.theory.poincare.onLabels (T.theory.poincare.pureTranslation z) a)
        (T.theory.poincare.onTests (T.theory.poincare.pureTranslation z) f) := by
  let P := T.theory.poincare
  have eq : move h z * T.theory.fields.field a f =
      T.theory.fields.field (P.onLabels (P.pureTranslation z) a)
        (P.onTests (P.pureTranslation z) f) * move h z := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp only [Module.End.mul_apply, move, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_mk,
      ← T.theory.translationCompatibility]
    exact h.axioms.w2.fieldCovariance _ a f v
  rw [eq, mul_assoc, move_inverse, mul_one]

end

section
variable {T : Hierarchy C} {R : ℝ} {A B : Op T}

theorem exchange (h : T.Reconstructed) (ha : LocalOp T R A) (hb : LocalOp T R B) (z : Spacetime)
    (ht : |time z| ≤ R) (hd : ∃ d : Fin 3, 3*R ≤ |z d.castSucc|) :
    Commute B (move h z * A * move h (-z)) := by
  induction ha with
  | one => rw [mul_one, move_inverse]; exact Commute.one_right _
  | field a f hf =>
    rw [move_field]
    exact local_shift_commute h hb z ht hd _ f hf
  | add _ _ l r =>
    rw [mul_add, add_mul]
    exact l.add_right r
  | @mul X Y _ _ l r =>
    have e : move h (-z) * move h z = 1 := by simpa only [neg_neg] using move_inverse h (-z)
    have eq : move h z * (X*Y) * move h (-z) =
        (move h z * X * move h (-z)) * (move h z * Y * move h (-z)) := by
      simp only [← mul_assoc]
      rw [mul_assoc (move h z * X) (move h (-z)) (move h z), e, mul_one]
    rw [eq]
    exact l.mul_right r
  | smul c _ ih =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ih.smul_right c

theorem local_commutator (h : T.Reconstructed) (ha : LocalOp T R A) (hb : LocalOp T R B)
    (pair : Paired T A B) (z : Spacetime)
    (ht : |time z| ≤ R) (hd : ∃ d : Fin 3, 3*R ≤ |z d.castSucc|) :
    charFun (T.theory.energyMomentum.diagonal (create T A)) z =
      charFun (T.theory.energyMomentum.diagonal (create T B)) (-z) := by
  let Ω := T.theory.fields.vacuum
  have comm := DFunLike.congr_fun (exchange h ha hb z ht hd).eq Ω
  simp only [Module.End.mul_apply, show move h (-z) Ω = Ω from move_vacuum h _] at comm
  have inv (w : T.theory.fields.domain) : ⟪Ω.val,(move h z w).val⟫_ℂ = ⟪Ω.val,w.val⟫_ℂ := by
    have q := move_inner h z Ω w
    rw [show move h z Ω = Ω from move_vacuum h _] at q
    exact q
  rw [h.axioms.w0.spectralRepresentation, h.axioms.w0.spectralRepresentation]
  change ⟪(A Ω).val,(move h z (A Ω)).val⟫_ℂ = ⟪(B Ω).val,(move h (-z) (B Ω)).val⟫_ℂ
  rw [pair, comm, inv, pair.symm Ω]

end

section
variable {T : Hierarchy C} {A B : Op T} {R : ℝ}

theorem total (T : Hierarchy C) (x : T.H.carrier) :
    (T.theory.energyMomentum.diagonal x).real univ = ‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [T.theory.energyMomentum.diagonalIdentity MeasurableSet.univ, T.theory.energyMomentum.univ,
    ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- The same constant works for all local polynomials, all positive
radii and all cutoffs. Both vectors enter with their actual norms. -/
theorem local_bound (h : T.Reconstructed) (hr : 0 < R)
    (ha : LocalOp T R A) (hb : LocalOp T R B) (pair : Paired T A B) {u : ℝ} (hu : 0 < u) :
    ‖(spectrum T).cut u (create T A)‖^2 + ‖(spectrum T).cut u (create T B)‖^2 ≤
      15552 * (‖create T A‖^2 + ‖create T B‖^2) * (R*u)^2 := by
  let μ := T.theory.energyMomentum.diagonal (create T A)
  let ν := T.theory.energyMomentum.diagonal (create T B)
  have hc : ∀ᵐ p ∂(μ+ν), p ∈ forwardCone :=
    ae_add_measure_iff.mpr ⟨cone_ae h _, cone_ae h _⟩
  have b := WilsonLocalization.local_weight (μ := μ) (ν := ν) hr
    (hc.mono fun p hp d => (PiLp.norm_apply_le (spatial p) d).trans hp)
    (local_commutator h ha hb pair) hu
  rw [measureReal_add_apply] at b
  unfold μ ν at b
  rw [total,total] at b
  rw [← (spectrum T).diagonal, ← (spectrum T).diagonal]
  exact b

end

section
/-- The closure is in the product Hilbert norm. It allows simultaneous
limits of the created vector and the adjoint vector. -/
def localPairs (T : Hierarchy C) (R : ℝ) : Set (T.H.carrier × T.H.carrier) :=
  closure {p | ∃ A B, LocalOp T R A ∧ LocalOp T R B ∧ Paired T A B ∧
    p = (create T A, create T B)}

variable {T : Hierarchy C} {R : ℝ} {x y : T.H.carrier}

theorem closed_bound (h : T.Reconstructed) (hr : 0 < R) (pair : (x,y) ∈ localPairs T R)
    {u : ℝ} (hu : 0 < u) :
    ‖(spectrum T).cut u x‖^2 + ‖(spectrum T).cut u y‖^2 ≤
      15552 * (‖x‖^2 + ‖y‖^2) * (R*u)^2 := by
  let S : Set (T.H.carrier × T.H.carrier) := {p |
    ‖(spectrum T).cut u p.1‖^2 + ‖(spectrum T).cut u p.2‖^2 ≤
      15552 * (‖p.1‖^2 + ‖p.2‖^2) * (R*u)^2}
  have closed : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  suffices l : localPairs T R ⊆ S from l pair
  apply closure_minimal _ closed
  rintro _ ⟨A,B,ha,hb,pr,rfl⟩
  exact local_bound h hr ha hb pr hu

theorem selfadjoint_bound (h : T.Reconstructed) (hr : 0 < R) (pair : (x,x) ∈ localPairs T R)
    {u : ℝ} (hu : 0 < u) :
    ‖(spectrum T).cut u x‖^2 ≤ 15552 * ‖x‖^2 * (R*u)^2 := by
  linarith only [closed_bound h hr pair hu]

theorem local_level (h : T.Reconstructed) (hr : 0 < R) (pair : (x,y) ∈ localPairs T R) :
    x ∈ (spectrum T).level (15552 * (‖x‖^2 + ‖y‖^2) * R^2) := by
  intro u hu
  rw [(spectrum T).diagonal]
  have e := closed_bound h hr pair hu.1
  rw [mul_pow, ← mul_assoc] at e
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans e

end

section
variable {T : Hierarchy C} {R u : ℝ} {v x y : T.H.carrier}

theorem approximation (hv : ‖v‖ = 1) (ev : (spectrum T).cut u v = v)
    (near : ‖v-x‖ ≤ 1/2) : 1/2 ≤ ‖(spectrum T).cut u x‖ := by
  have b := (spectrum T).contract u (v-x)
  rw [map_sub, ev] at b
  have a := norm_sub_norm_le v ((spectrum T).cut u x)
  rw [hv] at a
  linarith only [a,b,near]

/-- Fixed-accuracy approximation of a low-energy state by a local
polynomial forces growth of the adjoint vector at a fixed radius. -/
theorem adjoint_cost (h : T.Reconstructed) (hr : 0 < R) (hu : 0 < u)
    (hv : ‖v‖ = 1) (ev : (spectrum T).cut u v = v)
    (pair : (x,y) ∈ localPairs T R) (near : ‖v-x‖ ≤ 1/2) :
    1 / (62208 * (R*u)^2) - 9/4 ≤ ‖y‖^2 := by
  have b := closed_bound h hr pair hu
  have a := pow_le_pow_left₀ (by norm_num) (approximation hv ev near) 2
  have c := norm_sub_norm_le x v
  rw [hv,norm_sub_rev] at c
  have d := pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ 3/2 by linarith only [c,near]) 2
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith only [a,b,sq_nonneg (‖(spectrum T).cut u y‖),mul_le_mul_of_nonneg_right d (sq_nonneg (R*u))]

theorem gapless_cost (h : T.Reconstructed) (no : ¬ (spectrum T).Gap) (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ v : T.H.carrier, ‖v‖ = 1 ∧ (spectrum T).cut u v = v ∧
      ∀ R : ℝ, 0 < R → ∀ x y, (x,y) ∈ localPairs T R → ‖v-x‖ ≤ 1/2 →
        1 / (62208 * (R*u)^2) - 9/4 ≤ ‖y‖^2 := by
  obtain ⟨w,n,e,_⟩ := low_vectors T no u hu
  exact ⟨w,n,e,fun _ hr _ _ pair near => adjoint_cost h hr hu.1 n e pair near⟩

end

/-! ## Lattice comparison -/

open Matrix TopologicalSpace
open scoped Matrix.Norms.Frobenius

def colour (g : GaugeGroup) : WilsonTransfer.Colour g.image (Fin (g.n+1)) where
  ρ := { toFun := fun x => x.val.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  cont := continuous_subtype_val.comp continuous_subtype_val
  unitary x := Matrix.UnitaryGroup.inv_val x.val

theorem compact (g : GaugeGroup) : CompactSpace g.image := by
  let n := Fin (g.n+1)
  let r := (Fintype.card n : ℝ) ^ (1/2 : ℝ)
  have c : IsCompact (unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    apply (isCompact_closedBall (0 : Matrix n n ℂ) r).of_isClosed_subset isClosed_unitary
    intro A h
    have k := Matrix.mem_unitaryGroup_iff.mp h
    have w (i : n) : ∑ j, ‖A i j‖^2 = 1 := by
      have b := congrArg (fun M => (M i i).re) k
      simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Complex.re_sum,Complex.mul_conj,
        ← Complex.ofReal_pow,Complex.normSq_eq_norm_sq] using b
    rw [Metric.mem_closedBall,dist_zero_right,Matrix.frobenius_norm_def]
    have eq : ∑ i, ∑ j, ‖A i j‖^(2 : ℝ) = (Fintype.card n : ℝ) := by
      simp only [Real.rpow_two,w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact le_of_eq (congrArg (fun x : ℝ => x ^ (1/2 : ℝ)) eq)
  have : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.mp c
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

theorem countable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    secondCountableTopology_induced _ (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)
      (fun x : UnitaryRepresentation g.n => x.val)
  exact secondCountableTopology_induced _ (UnitaryRepresentation g.n) (fun x : g.image => x.val)

theorem same_law (g : GaugeGroup) (l : ℕ+) (β : ℝ) (ν : Measure g.image) :
    WilsonLocal.law (colour g) ν l.val β = wilsonLaw g l β ν := by
  have e (x : Configuration g l) :
      (WilsonLocal.grid (WilsonLocal.side l.val)).density (colour g) β x =
        Real.exp (-β * wilsonEnergy x) := by
    simp only [WilsonLocal.Sides.density,WilsonTransfer.Colour.trace,Fintype.card_fin]
    rfl
  unfold WilsonLocal.law wilsonLaw
  simp only [e]

open TopologicalSpace
open WilsonLocal (layer Apart)

theorem cluster (l : ℕ+) (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
    (F f : C(Configuration g l,ℝ)) {M B : ℝ} (hm : 0 ≤ M) (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ M) (hf : ∀ x, |f x| ≤ B)
    (left : ∀ i, layer i ≠ 0 → ∀ x y, Apart i x y → F x = F y)
    (s : Finset (Site l × Axis)) (right : ∀ i ∉ s, ∀ x y, Apart i x y → f x = f y)
    (r : ℕ) (far : ∀ i ∈ s, r ≤ layer i) :
    |(∫ x, F x * f x ∂wilsonLaw g l β ν) -
      (∫ x, F x ∂wilsonLaw g l β ν) * (∫ x, f x ∂wilsonLaw g l β ν)| ≤
      8 * M * B * s.card * (1/2 : ℝ)^r := by
  have := compact g
  have := countable g
  rw [← same_law]
  exact WilsonLocal.clustering (colour g) ν (L := l.val) hb hs F f hm hB hF hf left s right r far

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.overlap_gap
#print axioms WilsonPublicCheck.positive_energy
#print axioms WilsonPublicCheck.mass_criterion
#print axioms WilsonPublicCheck.cluster
#print axioms WilsonPublicCheck.test
#print axioms WilsonPublicCheck.alternative
#print axioms WilsonPublicCheck.scaling
#print axioms WilsonPublicCheck.local_bound
#print axioms WilsonPublicCheck.selfadjoint_bound
#print axioms WilsonPublicCheck.gapless_cost
