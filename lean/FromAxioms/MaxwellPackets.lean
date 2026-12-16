import FromAxioms.MaxwellModes
import FromAxioms.PhotonMoments

/-!
# Two photon polarizations on the future light cone

Use half the two light-cone momenta u,v and the azimuth divided by
2π. The one-particle measure is du dv dθ up to an overall normalization.
A packet carries one of the three independent components of the symmetric
field strength. Its azimuthal harmonic has the opposite sign for the
conjugate helicity. The heat regulator is split between the two packets.
-/
namespace FromAxioms.MaxwellPackets
noncomputable section
open MeasureTheory Set Matrix PhotonMoments VacuumModes SpinFrame
open scoped ComplexConjugate InnerProductSpace

abbrev Point := (ℝ × ℝ) × ℝ
abbrev angleMeasure := SpinorPackets.angleMeasure
abbrev μ := quadrant.prod angleMeasure
abbrev H := Lp ℂ 2 μ

theorem supported : ∀ᵐ x ∂μ, x.1 ∈ MassiveModes.region 0 := by
  apply Measure.quasiMeasurePreserving_fst.ae
  unfold quadrant
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  obtain ⟨hu,hv⟩ := hp
  change 0 < p.1 at hu
  change 0 < p.2 at hv
  exact ⟨hu,hv, by rw [zero_pow (by decide)]; positivity⟩

/-- The independent entries 00, 01, 11 in that order. -/
def radial (i : Fin 3) (p : ℝ × ℝ) : ℝ :=
  ![2*p.1,2*Real.sqrt p.1*Real.sqrt p.2,2*p.2] i

def order (b : Bool) (i : Fin 3) : ℤ := if b then i.val else -(i.val:ℤ)

def coeff (b : Bool) (i : Fin 3) (x : Point) :=
  (radial i x.1 : ℂ) * harmonic (order b i) x.2

def profile (ε r : ℝ) (b : Bool) (i : Fin 3) (x : Point) :=
  coeff b i x * ScalarField.profile ε 0 r x.1

def parameter (ε r : ℝ) : ℂ := ε - Complex.I * r

def weight (i : Fin 3) (ε r : ℝ) (p : ℝ × ℝ) :=
  4 * (term (2-i.val) (parameter ε r) p.1 * term i.val (parameter ε (-r)) p.2)

theorem parameter_re (ε r : ℝ) : (parameter ε r).re = ε := by simp [parameter]

theorem radial_sq {p : ℝ × ℝ} (hp : p ∈ MassiveModes.region 0) (i : Fin 3) :
    radial i p ^ 2 = 4 * (p.1^(2-i.val) * p.2^i.val) := by
  fin_cases i <;> norm_num [radial,mul_pow,Real.sq_sqrt hp.1.le,Real.sq_sqrt hp.2.1.le]
  ring

theorem product (ε l r : ℝ) (b : Bool) (i j : Fin 3) (x : Point) :
    conj (profile ε l b i x) * profile ε r b j x =
    ((radial i x.1 : ℂ) * radial j x.1 *
      wave (-(ε:ℂ) * Complex.I) (r-l) x.1) *
        harmonic (order b j - order b i) x.2 := by
  have h := ScalarField.overlap ε 0 l 0 r x.1
  rw [sub_self, Complex.ofReal_zero, zero_sub, ← neg_mul] at h
  rw [profile,profile,map_mul,coeff,coeff,map_mul,Complex.conj_ofReal, ← pair, ← h]
  ring

theorem diagonal (ε l r : ℝ) (b : Bool) (i : Fin 3) {x : Point}
    (hx : x.1 ∈ MassiveModes.region 0) :
    conj (profile ε l b i x) * profile ε r b i x = weight i ε (r-l) x.1 := by
  rw [product, sub_self, ← sq, ← Complex.ofReal_pow, radial_sq hx]
  have ha (r : ℝ) : -Complex.I * (-(ε:ℂ) * Complex.I - r) = -parameter ε r := by
    unfold parameter
    linear_combination (ε:ℂ) * Complex.I_sq
  simp only [PhotonMoments.harmonic, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, wave, ha,
    show -Complex.I * (-(ε:ℂ) * Complex.I + (↑(r-l) : ℂ)) = -parameter ε (-(r-l)) by
      simpa [sub_eq_add_neg] using ha (-(r-l)), weight, term]
  push_cast
  ring

theorem integrable_weight {ε : ℝ} (he : 0 < ε) (r : ℝ) (i : Fin 3) :
    Integrable (weight i ε r) quadrant := by
  have h (t : ℝ) : 0 < (parameter ε t).re := by rwa [parameter_re]
  exact ((finite (h r) (2-i.val)).mul_prod (finite (h (-r)) i.val)).const_mul 4

theorem square_integrable {ε : ℝ} (he : 0 < ε) (r : ℝ) (b : Bool) (i : Fin 3) :
    MemLp (profile ε r b i) 2 μ := by
  have hc : Continuous (profile ε r b i) := by
    unfold profile coeff
    fin_cases i <;> simp only [radial,PhotonMoments.harmonic,ScalarField.profile,wave]
      <;> fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine ((integrable_weight he 0 i).norm.comp_fst angleMeasure).congr ?_
  filter_upwards [supported] with x hx
  have h := congrArg norm (diagonal ε r r b i hx)
  simpa only [sub_self, norm_mul, Complex.norm_conj, sq] using h.symm


def packet {ε : ℝ} (he : 0 < ε) (r : ℝ) (b : Bool) (i : Fin 3) : H :=
  (square_integrable he r b i).toLp _

def kernel (i : Fin 3) (ε r : ℝ) : ℂ :=
  4 * (((2-i.val).factorial : ℂ) / parameter ε r ^ (2-i.val+1) *
    ((i.val.factorial : ℂ) / parameter ε (-r) ^ (i.val+1)))

theorem evaluate {ε : ℝ} (he : 0 < ε) (i : Fin 3) (r : ℝ) :
    (∫ p, weight i ε r p ∂quadrant) = kernel i ε r := by
  have h (t : ℝ) : 0 < (parameter ε t).re := by rwa [parameter_re]
  unfold weight quadrant
  rw [integral_const_mul, integral_prod_mul (term (2-i.val) (parameter ε r))
    (term i.val (parameter ε (-r))), integral_term (h r), integral_term (h (-r))]
  rfl

theorem overlap {ε : ℝ} (he : 0 < ε) (l r : ℝ) (b : Bool) (i j : Fin 3) :
    ⟪packet he l b i, packet he r b j⟫_ℂ =
      if i = j then kernel i ε (r-l) else 0 := by
  let _ : SFinite quadrant := by unfold quadrant; infer_instance
  have h : ⟪packet he l b i, packet he r b j⟫_ℂ =
      ∫ x, conj (profile ε l b i x) * profile ε r b j x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(square_integrable he l b i).coeFn_toLp,
      (square_integrable he r b j).coeFn_toLp] with x hi hj
    rw [packet,packet,hi,hj,RCLike.inner_apply']
  rw [h]
  split
  next hij =>
    subst j
    rw [← evaluate he]
    have e : (fun x : Point => conj (profile ε l b i x) * profile ε r b i x) =ᵐ[μ]
        (fun x => weight i ε (r-l) x.1 * (1:ℂ)) := by
      filter_upwards [supported] with x hx
      rw [diagonal ε l r b i hx, mul_one]
    rw [integral_congr_ae e, integral_prod_mul (weight i ε (r-l)) (fun _ => (1:ℂ))]
    simp [angleMeasure, SpinorPackets.angleMeasure,Measure.real]
  next hij =>
    have hn : order b j - order b i ≠ 0 := by
      cases b <;> simp only [order, Bool.false_eq_true, ↓reduceIte] <;> omega
    simp_rw [product ε l r b i j]
    rw [integral_prod_mul (fun p : ℝ × ℝ => (radial i p : ℂ) * radial j p *
      wave (-(ε:ℂ) * Complex.I) (r-l) p) (PhotonMoments.harmonic (order b j - order b i)),
      angular, if_neg hn, mul_zero]

open Filter Topology

theorem limit (i : Fin 3) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun ε => kernel i ε r) (𝓝[>] 0) (𝓝 (kernel i 0 r)) := by
  have h : ContinuousAt (fun ε => kernel i ε r) 0 := by
    have hn (t : ℝ) (ht : t ≠ 0) : parameter 0 t ≠ 0 := by simp [parameter,ht]
    have hc (t : ℝ) : ContinuousAt (fun ε => parameter ε t) 0 := by unfold parameter; fun_prop
    unfold kernel
    exact continuousAt_const.mul
      ((continuousAt_const.div ((hc r).pow _) (pow_ne_zero _ (hn r hr))).mul
       (continuousAt_const.div ((hc (-r)).pow _) (pow_ne_zero _ (hn _ (neg_ne_zero.mpr hr)))))
  exact h.tendsto.mono_left nhdsWithin_le_nhds

theorem reflection (i : Fin 3) (r : ℝ) : kernel i 0 (-r) = kernel i 0 r := by
  have h : parameter 0 (-r) = -parameter 0 r := by simp [parameter]
  unfold kernel
  rw [neg_neg,h]
  fin_cases i <;> norm_num <;> ring

theorem nonzero (i : Fin 3) {r : ℝ} (hr : r ≠ 0) : kernel i 0 r ≠ 0 := by
  have h (t : ℝ) (ht : t ≠ 0) : parameter 0 t ≠ 0 := by simp [parameter,ht]
  unfold kernel
  exact mul_ne_zero (by norm_num) (mul_ne_zero
    (div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (pow_ne_zero _ (h r hr)))
    (div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (pow_ne_zero _ (h _ (neg_ne_zero.mpr hr)))))


end
end FromAxioms.MaxwellPackets
