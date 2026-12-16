import FromAxioms.ThermalInterval

/-!
# Static BTZ interval on the line

Set k = 2π/β. In the upper half-plane, q = X/Z = sinh ρ and
u = log √(X²+Z²) = k x. The common cutoff q = 1/(k ε) differs from
the asymptotic radial coordinate only by subleading terms. The two
ends of the interval are u = ±a, a = k ℓ/2. In the proofs x is the
horizontal coordinate translated by the centre of the semicircle.
-/
namespace FromAxioms.ThermalInterval
open Real Holography MeasureTheory Set Filter Topology
noncomputable section

theorem metric (X Z dX dZ : ℝ) (hz : 0 < Z) :
    ((dX*Z-X*dZ)/Z^2)^2 / (1+(X/Z)^2) +
      (1+(X/Z)^2) * ((X*dX+Z*dZ)/(X^2+Z^2))^2 = (dX^2+dZ^2)/Z^2 := by
  have h : 0 < X^2 + Z^2 := by positivity
  field_simp
  ring

theorem endpoints (a : ℝ) : cosh a - sinh a = exp (-a) ∧ cosh a + sinh a = exp a := by
  rw [cosh_add_sinh,cosh_eq,sinh_eq]
  constructor <;> ring

def x (R s : ℝ) := R*sinh s/cosh s
def z (R s : ℝ) := R/cosh s
def dx (R s : ℝ) := R/cosh s^2
def dz (R s : ℝ) := -(R*sinh s)/cosh s^2

theorem arc (R s : ℝ) (hr : 0 < R) :
    HasDerivAt (x R) (dx R s) s ∧ HasDerivAt (z R) (dz R s) s ∧
    √(dx R s ^ 2 + dz R s ^ 2) / z R s = 1 ∧ calib (x R s) (z R s) = -s := by
  have hc := cosh_pos s
  have he : R * cosh s * cosh s - R * sinh s * sinh s = R := by
    linear_combination R * (cosh_sq_sub_sinh_sq s)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [x,dx,he] using! ((hasDerivAt_sinh s).const_mul R).div
      (hasDerivAt_cosh s) hc.ne'
  · simpa [dz,z] using! (hasDerivAt_const s R).div (hasDerivAt_cosh s) hc.ne'
  · have e : dx R s ^ 2 + dz R s ^ 2 = z R s ^ 2 := by
      unfold dx dz z
      field_simp
      nlinarith [cosh_sq_sub_sinh_sq s]
    have hz : 0 < z R s := div_pos hr hc
    rw [e, sqrt_sq hz.le, div_self hz.ne']
  · have e : x R s ^ 2 + z R s ^ 2 = R ^ 2 := by
      unfold x z
      field_simp
      nlinarith [cosh_sq_sub_sinh_sq s]
    have hp : 0 < cosh s + sinh s := by rw [cosh_add_sinh]; positivity
    have eq : z R s / (R + x R s) = (cosh s + sinh s)⁻¹ := by
      unfold z x
      field_simp
    rw [calib,e,sqrt_sq hr.le,eq,cosh_add_sinh,Real.log_inv,log_exp]

theorem shortest (R a b : ℝ) (hr : 0 < R) (hab : a ≤ b)
    (X Z dX dZ : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hxc : ContinuousOn X (Icc u v)) (hzc : ContinuousOn Z (Icc u v))
    (hxd : ∀ t ∈ Ioo u v, HasDerivAt X (dX t) t)
    (hzd : ∀ t ∈ Ioo u v, HasDerivAt Z (dZ t) t)
    (hpos : ∀ t ∈ Icc u v, 0 < Z t)
    (hint : IntegrableOn (fun t => √(dX t ^ 2 + dZ t ^ 2) / Z t) (Icc u v))
    (ha : X u = x R a ∧ Z u = z R a) (hb : X v = x R b ∧ Z v = z R b) :
    b - a ≤ ∫ t in u..v, √(dX t ^ 2 + dZ t ^ 2) / Z t := by
  have h := calib_sub_le_length X Z dX dZ u v huv hxc hzc hxd hzd hpos hint
  rwa [ha.1,ha.2,hb.1,hb.2,(arc R b hr).2.2.2,(arc R a hr).2.2.2,
    neg_sub_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)] at h

theorem radial (a s : ℝ) (ha : 0 < a) :
    (cosh a + x (sinh a) s) / z (sinh a) s = cosh (s+a) / sinh a := by
  have hr := sinh_pos_iff.mpr ha
  have hc := cosh_pos s
  rw [x,z,cosh_add]
  field_simp

def half (β ℓ ε : ℝ) := arcosh (span β ℓ / (2*ε))
def arcLength (L β ℓ ε : ℝ) :=
  let a := π*ℓ/β
  let R := sinh a
  let d := half β ℓ ε
  L * ∫ t in (-d-a)..(d-a), √(dx R t ^ 2 + dz R t ^ 2) / z R t

theorem regulator {β ℓ ε : ℝ} (hb : 0 < β) (hl : 0 < ℓ) (he : 0 < ε)
    (h : 2*ε < span β ℓ) (s : ℝ) (hs : |s + π*ℓ/β| = half β ℓ ε) :
    (cosh (π*ℓ/β) + x (sinh (π*ℓ/β)) s) / z (sinh (π*ℓ/β)) s = β / (2*π*ε) := by
  have ha : 0 < π*ℓ/β := by positivity
  have hp := sinh_pos_iff.mpr ha
  have hπ := pi_pos
  rw [radial _ _ ha, ← Real.cosh_abs, hs, half, Real.cosh_arcosh
    ((one_le_div (by positivity)).mpr h.le), span]
  field_simp

theorem length {β ℓ ε : ℝ} (hb : 0 < β) (hl : 0 < ℓ) (he : 0 < ε)
    (h : 2*ε < span β ℓ) (L : ℝ) :
    arcLength L β ℓ ε = surfaceLength L (span β ℓ) ε := by
  have hr := sinh_pos_iff.mpr (show 0 < π*ℓ/β by positivity)
  have e : √((span β ℓ/(2*ε))^2-1) = √(span β ℓ ^ 2 - 4*ε^2)/(2*ε) := by
    rw [show (span β ℓ/(2*ε))^2-1 = (span β ℓ ^ 2 - 4*ε^2)/(2*ε)^2 by
      field_simp; ring, sqrt_div' _ (sq_nonneg _), sqrt_sq (by positivity)]
  unfold arcLength
  simp only [(arc _ _ hr).2.2.1,intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [surfaceLength_eq _ _ _ he h, half, Real.arcosh,e,← add_div]
  ring

theorem btz (L G : ℝ) {β ℓ : ℝ} (hg : G ≠ 0) (hb : 0 < β) (hl : 0 < ℓ) :
    Tendsto (fun ε => arcLength L β ℓ ε / (4*G) - entropy (brownHenneaux L G) β ℓ ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hs : 0 < span β ℓ := mul_pos (by positivity) (sinh_pos_iff.mpr (by positivity))
  refine (ads L G _ hg hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < span β ℓ/2 by positivity))] with ε hε ht
  rw [form,length hb hl hε (by change ε < _ at ht; linarith)]
end
end FromAxioms.ThermalInterval
