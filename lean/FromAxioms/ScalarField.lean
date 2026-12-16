import FromAxioms.FieldPolynomials
import FromAxioms.PremiseLinks
import FromAxioms.VacuumModes

/-!
# Vacuum matrix elements of a free charged scalar

Use a massless scalar and its antiparticle in 3+1 dimensions, with c = ℏ = 1.
For each pair of events choose the spatial axis along their separation.
The transverse azimuth then drops out of the shell integral. Splitting the
imaginary time displacement equally gives two honest L² vectors. Their
overlap is the regulated two-point function, up to the shell normalization.
-/

namespace FromAxioms.ScalarField
noncomputable section
open MeasureTheory Filter Topology VacuumModes SpinStatistics PremiseLinks
open scoped ComplexConjugate InnerProductSpace

abbrev H := Lp ℂ 2 quadrant

def profile (ε t r : ℝ) := wave ((t : ℂ) - (ε : ℂ) / 2 * Complex.I) r

theorem overlap (ε s l t r : ℝ) (v : ℝ × ℝ) :
    conj (profile ε s l v) * profile ε t r v =
      wave (((t - s : ℝ) : ℂ) - ε * Complex.I) (r - l) v := by
  simp only [profile, wave, map_mul, ← Complex.exp_conj, map_sub, map_div₀, map_ofNat,
    map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem square_integrable {ε : ℝ} (he : 0 < ε) (t r : ℝ) :
    MemLp (profile ε t r) 2 quadrant := by
  have hm : Continuous (profile ε t r) := by unfold profile wave; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (two_point (z := 0 - ε * Complex.I) (by simpa using he) 0).1.norm.congr ?_
  filter_upwards with v
  have hh := congrArg norm (overlap ε t r t r v)
  simpa only [sub_self, Complex.ofReal_zero, norm_mul, Complex.norm_conj, sq] using hh.symm

def packet {ε : ℝ} (he : 0 < ε) (t r : ℝ) : H :=
  (square_integrable he t r).toLp _

theorem packet_inner {ε : ℝ} (he : 0 < ε) (s l t r : ℝ) :
    ⟪packet he s l, packet he t r⟫_ℂ / (4 * (Real.pi : ℂ)^2) =
      modes (((t - s : ℝ) : ℂ) - ε * Complex.I) (r - l) := by
  rw [L2.inner_def, modes]
  congr 1
  apply integral_congr_ae
  filter_upwards [(square_integrable he s l).coeFn_toLp,
    (square_integrable he t r).coeFn_toLp] with v h₁ h₂
  rw [packet, packet, h₁, h₂, RCLike.inner_apply', overlap]

/-- A pair of wave functions, one for each sign of the charge. -/
abbrev Pair := H × H
abbrev State := FieldPolynomials.Poly Pair

def particle (κ : ℂ) (f : H) : Pair →ₗ[ℂ] ℂ :=
  κ • ((innerₛₗ ℂ f).comp (LinearMap.fst ℂ H H))
def anti (κ : ℂ) (f : H) : Pair →ₗ[ℂ] ℂ :=
  κ • ((innerₛₗ ℂ f).comp (LinearMap.snd ℂ H H))

def phi (κ lam : ℂ) (f : H) : Module.End ℂ State :=
  FieldPolynomials.field (particle κ f) (0, lam • f)
def phiStar (κ lam : ℂ) (f : H) : Module.End ℂ State :=
  FieldPolynomials.field (anti (conj lam) f) (conj κ • f, 0)

def chargeOp (q : ℝ) : Module.End ℂ Pair :=
  ((q : ℂ) • LinearMap.fst ℂ H H).prod ((-(q : ℂ)) • LinearMap.snd ℂ H H)

def Q (q : ℝ) := FieldPolynomials.total (chargeOp q)

theorem charges (q : ℝ) (κ lam : ℂ) (f : H) (p : State) :
    Q q (phi κ lam f p) - phi κ lam f (Q q p) = (-(q : ℂ)) • phi κ lam f p ∧
    Q q (phiStar κ lam f p) - phiStar κ lam f (Q q p) = (q : ℂ) • phiStar κ lam f p := by
  constructor
  · apply FieldPolynomials.charge
    · intro z
      change κ * ⟪f, (q : ℂ) • z.1⟫_ℂ = -(-(q : ℂ)) * (κ * ⟪f, z.1⟫_ℂ)
      rw [inner_smul_right]; ring
    · change ((q : ℂ) • (0 : H), -(q : ℂ) • lam • f) =
        ((-(q : ℂ)) • (0 : H), -(q : ℂ) • lam • f)
      rw [smul_zero, smul_zero]
  · apply FieldPolynomials.charge
    · intro z
      change conj lam * ⟪f, (-(q : ℂ)) • z.2⟫_ℂ = -(q : ℂ) * (conj lam * ⟪f, z.2⟫_ℂ)
      rw [inner_smul_right]; ring
    · change ((q : ℂ) • conj κ • f, -(q : ℂ) • (0 : H)) =
        ((q : ℂ) • conj κ • f, (q : ℂ) • (0 : H))
      rw [smul_zero, smul_zero]

theorem contractions (κ lam : ℂ) (f g : H) :
    particle κ f (conj κ • g, 0) = ((‖κ‖ ^ 2 : ℝ) : ℂ) * ⟪f, g⟫_ℂ ∧
    anti (conj lam) g (0, lam • f) = ((‖lam‖ ^ 2 : ℝ) : ℂ) * ⟪g, f⟫_ℂ := by
  change κ * ⟪f, conj κ • g⟫_ℂ = _ ∧ conj lam * ⟪g, lam • f⟫_ℂ = _
  rw [inner_smul_right, inner_smul_right, ← mul_assoc, Complex.mul_conj,
      ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
  exact ⟨rfl, rfl⟩

theorem commutator (κ lam : ℂ) (f g : H) (p : State) :
    phi κ lam f (phiStar κ lam g p) - phiStar κ lam g (phi κ lam f p) =
      (((‖κ‖ ^ 2 : ℝ) : ℂ) * ⟪f, g⟫_ℂ - ((‖lam‖ ^ 2 : ℝ) : ℂ) * ⟪g, f⟫_ℂ) • p := by
  rw [phi, phiStar, FieldPolynomials.commutator, (contractions κ lam f g).1,
    (contractions κ lam f g).2]

theorem same_field (κ lam : ℂ) (f g : H) (p : State) :
    phi κ lam f (phi κ lam g p) = phi κ lam g (phi κ lam f p) := by
  rw [← sub_eq_zero, phi, phi, FieldPolynomials.commutator]
  simp [particle]

/-- Vacuum expectation for either exchange sign, with the shell measure factor. -/
def value (κ lam : ℂ) (ζ : ℝ) (f g : H) :=
  (FieldPolynomials.vacuum (phi κ lam f (phiStar κ lam g 1)) +
    ζ * FieldPolynomials.vacuum (phiStar κ lam g (phi κ lam f 1))) / (4 * (Real.pi : ℂ)^2)

theorem value_eq (κ lam : ℂ) (ζ : ℝ) (f g : H) :
    value κ lam ζ f g =
      ((‖κ‖ ^ 2 : ℝ) : ℂ) * (⟪f, g⟫_ℂ / (4 * (Real.pi : ℂ)^2)) +
      ((ζ * ‖lam‖ ^ 2 : ℝ) : ℂ) * (⟪g, f⟫_ℂ / (4 * (Real.pi : ℂ)^2)) := by
  rw [value, phi, phiStar, FieldPolynomials.two_point, FieldPolynomials.two_point,
    (contractions κ lam f g).1, (contractions κ lam f g).2, Complex.ofReal_mul]
  ring

abbrev Event := Fin 4 → ℝ
def radius (x : Event) := Real.sqrt ((x 1)^2 + (x 2)^2 + (x 3)^2)

theorem distance (x : Event) : radius x ^ 2 - (x 0)^2 = interval x := by
  rw [radius, Real.sq_sqrt (by positivity), interval]
  ring

/-- The pointwise kernel is used off the cone. The total function has
zero as a placeholder on it, with no pointwise limit claimed there. -/
def D (x : Event) : ℂ := ((1 / (4 * Real.pi ^ 2 * interval x) : ℝ) : ℂ)

theorem nonzero {x : Event} (hx : 0 < interval x) : D x ≠ 0 := by
  rw [D, Complex.ofReal_ne_zero]
  positivity

theorem invariant (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ) (x : Event) :
    D (Λ.mulVec x) = D x := by simp only [D, frame_change_keeps_interval Λ hΛ]

def regulated (κ lam : ℂ) (ζ : ℝ) (x : Event) (ε : ℝ) : ℂ :=
  if he : 0 < ε then value κ lam ζ (packet he 0 0) (packet he (x 0) (radius x)) else 0

theorem limit (κ lam : ℂ) (ζ : ℝ) {x : Event} (hx : interval x ≠ 0) :
    Tendsto (regulated κ lam ζ x) (𝓝[>] 0)
      (𝓝 (((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x))) := by
  have h₁ := boundary (x 0) (radius x) (by rwa [distance])
  have h₂ := boundary (-(x 0)) (-radius x) (by rwa [neg_sq, neg_sq, distance])
  rw [distance] at h₁
  rw [neg_sq, neg_sq, distance] at h₂
  unfold D
  rw [interval_neg]
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [regulated, dif_pos (show 0 < ε from he), value_eq, packet_inner, packet_inner,
    sub_zero, sub_zero, zero_sub, zero_sub]

def C (κ lam : ℂ) (ζ : ℝ) (x : Event) :=
  if interval x = 0 then 0 else limUnder (𝓝[>] (0 : ℝ)) (regulated κ lam ζ x)

/-- Supply the existing free-field premise for the spin-zero model. -/
theorem given_field (κ lam : ℂ) (hw : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ) :
    GivenField (C κ lam ζ) D κ lam 1 ζ := by
  refine ⟨hw, fun x => ?_, ?_⟩
  · by_cases hx : interval x = 0
    · simp [C, D, interval_neg, hx]
    · rw [C, if_neg hx, (limit κ lam ζ hx).limUnder_eq, mul_one]
  · have h : 0 < interval ![0, 1, 0, 0] := by simp [interval]
    exact ⟨_, h, nonzero h⟩

theorem locality_iff (κ lam : ℂ) (hw : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ)
    (hs : ζ = 1 ∨ ζ = -1) :
    Microcausal (C κ lam ζ) ↔ ζ = -1 ∧ ‖κ‖ = ‖lam‖ := by
  have hf := given_field κ lam hw ζ
  constructor
  · intro h
    simpa only [mul_one] using statistics_from_microcausality _ _ _ _ _ _ h hf
      (fun Λ hΛ _ _ => invariant Λ hΛ) (Or.inl rfl) hs
  · rintro ⟨rfl, he⟩ x _
    rw [hf.form, he]
    simp [D, interval_neg]

end
end FromAxioms.ScalarField
