import FromAxioms.PhotonField
import FromAxioms.PremiseLinks

/-!
# A nonzero spacelike vacuum test of the Maxwell field

Take the middle spinor component relative to the spatial separation
axis. Both helicities contribute. We compute both operator orderings at
arbitrary real time and radius, before taking the boundary off the cone.
As for ScalarField, the pointwise representative assigns zero on the
singular cone. No value of the distribution on the cone is inferred.
-/
namespace FromAxioms.PhotonVacuum
noncomputable section
open Matrix PhotonField FieldPolynomials MaxwellPackets PhotonMoments SpinStatistics
  PremiseLinks MeasureTheory VacuumModes Filter Topology
open scoped ComplexConjugate InnerProductSpace

def wavefunction (ε t r : ℝ) (b : Bool) (x : Point) :=
  coeff b 1 x * ScalarField.profile ε t r x.1

theorem square {ε : ℝ} (he : 0 < ε) (t r : ℝ) (b : Bool) :
    MemLp (wavefunction ε t r b) 2 μ := by
  have h : Continuous (wavefunction ε t r b) := by
    unfold wavefunction coeff ScalarField.profile wave PhotonMoments.harmonic
    have eq : ∀ x : Point, radial 1 x.1 = 2*Real.sqrt x.1.1*Real.sqrt x.1.2 := fun _ => rfl
    simp only [eq]
    fun_prop
  apply (square_integrable he r b 1).of_le h.aestronglyMeasurable
  filter_upwards with x
  have eq (s : ℝ) : ‖ScalarField.profile ε s r x.1‖^2 =
      ‖wave (0 - (ε : ℂ)*Complex.I) 0 x.1‖ := by
    simpa only [norm_mul, Complex.norm_conj, sq, sub_self, Complex.ofReal_zero] using
      congrArg norm (ScalarField.overlap ε s r s r x.1)
  have hn : ‖ScalarField.profile ε t r x.1‖ = ‖ScalarField.profile ε 0 r x.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((eq t).trans (eq 0).symm)
  simp only [wavefunction,profile,norm_mul,hn,le_refl]

def vector {ε : ℝ} (he : 0 < ε) (t r : ℝ) (b : Bool) : H :=
  (square he t r b).toLp _

theorem equal_time {ε : ℝ} (he : 0 < ε) (r : ℝ) (b : Bool) :
    vector he 0 r b = packet he r b 1 := rfl

def rate (ε t : ℝ) : ℂ := ε + Complex.I * t
def part (ε t r : ℝ) : ℂ := 4 / (rate ε (t-r) * rate ε (t+r))^2

theorem factor (ε t r : ℝ) :
    -Complex.I * (((t:ℂ) - ε * Complex.I) - r) = -rate ε (t-r) := by
  unfold rate
  push_cast
  linear_combination (ε:ℂ) * Complex.I_sq

theorem product (ε s l t r : ℝ) (b : Bool) {x : Point} (hx : x.1 ∈ MassiveModes.region 0) :
    conj (wavefunction ε s l b x) * wavefunction ε t r b x =
      4 * (term 1 (rate ε (t-s-(r-l))) x.1.1 * term 1 (rate ε (t-s+(r-l))) x.1.2) := by
  have h : conj (coeff b 1 x) * coeff b 1 x =
      4 * ((x.1.1 : ℂ) * x.1.2) := by
    rw [coeff, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, pair, sub_self, ← sq,
      ← Complex.ofReal_pow, radial_sq hx]
    norm_num [PhotonMoments.harmonic]
  rw [wavefunction,wavefunction,map_mul,mul_mul_mul_comm,h, ScalarField.overlap,
    wave, factor ε (t-s) (r-l),show -Complex.I * (((t-s:ℝ):ℂ)-ε * Complex.I + ↑(r-l)) =
      -rate ε (t-s+(r-l)) by simpa only [Complex.ofReal_neg,sub_neg_eq_add] using factor ε (t-s) (-(r-l))]
  unfold term
  ring

theorem overlap {ε : ℝ} (he : 0 < ε) (s l t r : ℝ) (b : Bool) :
    ⟪vector he s l b, vector he t r b⟫_ℂ = part ε (t-s) (r-l) := by
  let _ : SFinite quadrant := by unfold quadrant; infer_instance
  let a := rate ε (t-s-(r-l))
  let d := rate ε (t-s+(r-l))
  have ha : 0 < a.re := by simpa [a,rate] using he
  have hd : 0 < d.re := by simpa [d,rate] using he
  let g := fun p : ℝ × ℝ => 4 * (term 1 a p.1 * term 1 d p.2)
  rw [L2.inner_def]
  trans ∫ x : Point, g x.1 * (1:ℂ) ∂μ
  · apply integral_congr_ae
    filter_upwards [(square he s l b).coeFn_toLp,(square he t r b).coeFn_toLp,
      supported] with x h₁ h₂ hx
    rw [vector,vector,h₁,h₂,RCLike.inner_apply',product _ _ _ _ _ b hx,mul_one]
  · rw [integral_prod_mul g (fun _ => (1:ℂ))]
    have e : (∫ _ : ℝ, (1:ℂ) ∂angleMeasure) = 1 := by
      simp [angleMeasure,SpinorPackets.angleMeasure,Measure.real]
    rw [e,mul_one]
    unfold g quadrant
    rw [integral_const_mul,integral_prod_mul (term 1 a) (term 1 d),
      integral_term ha, integral_term hd]
    change _ = 4 / (a * d)^2
    norm_num [mul_pow,div_eq_mul_inv]
    ring


abbrev Event := Fin 4 → ℝ
def D (x : Event) : ℂ := 4 / (interval x : ℂ)^2

theorem invariant (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ) (x : Event) :
    D (Λ *ᵥ x) = D x := by simp only [D,frame_change_keeps_interval Λ hΛ]

theorem boundary (t r : ℝ) (hn : r^2 - t^2 ≠ 0) :
    Tendsto (fun ε => part ε t r) (𝓝[>] 0) (𝓝 (4 / ((↑(r^2-t^2):ℂ)^2))) := by
  have eq : rate 0 (t-r) * rate 0 (t+r) = ((r^2-t^2:ℝ):ℂ) := by
    unfold rate
    push_cast
    linear_combination (((t:ℂ)-r) * (t+r)) * Complex.I_sq
  have h : ContinuousAt (fun ε => part ε t r) 0 := by
    apply ContinuousAt.div continuousAt_const
    · unfold rate; fun_prop
    · exact pow_ne_zero _ (eq.symm ▸ (by exact_mod_cast hn : (↑(r^2-t^2):ℂ) ≠ 0))
  simpa only [part,eq] using (h.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))

def reading (ζ : ℝ) (x : Event) (ε : ℝ) :=
  if he : 0 < ε then
    let F := chiral true (vector he 0 0)
    let G := chiral false (vector he (x 0) (ScalarField.radius x))
    vacuum (F (G 1)) + (ζ:ℂ) * vacuum (G (F 1))
  else 0

theorem limit (ζ : ℝ) (x : Event) (hx : interval x ≠ 0) :
    Tendsto (reading ζ x) (𝓝[>] 0) (𝓝 (D x + ζ * D (-x))) := by
  have h₁ := boundary (x 0) (ScalarField.radius x) (by rwa [ScalarField.distance])
  have h₂ := boundary (-(x 0)) (-ScalarField.radius x)
    (by rwa [neg_sq,neg_sq,ScalarField.distance])
  rw [ScalarField.distance] at h₁
  rw [neg_sq,neg_sq,ScalarField.distance] at h₂
  rw [D,D,interval_neg]
  refine (h₁.add (h₂.const_mul (ζ:ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  simp only [reading,dif_pos (show 0 < ε from he),contraction, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, overlap, sub_zero, zero_sub]

def C (ζ : ℝ) (x : Event) :=
  if interval x = 0 then 0 else limUnder (𝓝[>] (0 : ℝ)) (reading ζ x)

theorem given_field (ζ : ℝ) : GivenField (C ζ) D 1 1 1 ζ := by
  refine ⟨Or.inl one_ne_zero, fun x => ?_, ?_⟩
  · by_cases hx : interval x = 0
    · simp [C,D,interval_neg,hx]
    · rw [C,if_neg hx,(limit ζ x hx).limUnder_eq]
      simp
  · have h : 0 < interval ![0,1,0,0] := by simp [interval]
    exact ⟨_, h, div_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast h.ne'))⟩

theorem locality_iff (ζ : ℝ) : Microcausal (C ζ) ↔ ζ = -1 := by
  constructor
  · intro hc
    obtain ⟨x,hx,hn⟩ := (given_field ζ).nonzero
    have e := (given_field ζ).form x
    rw [hc x hx] at e
    have hs : D (-x) = D x := by rw [D,D,interval_neg]
    rw [hs] at e
    simp only [norm_one,one_pow,Complex.ofReal_one,one_mul,mul_one] at e
    have h : ((ζ:ℂ) + 1) * D x = 0 := by linear_combination -e
    exact_mod_cast (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right hn))
  · rintro rfl x hx
    rw [(given_field (-1)).form]
    simp [D,interval_neg]

end
end FromAxioms.PhotonVacuum
