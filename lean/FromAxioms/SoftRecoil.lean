import FromAxioms.Soft

/-!
# Radiation from a massive scalar charge scattered by an external source

The hard process transfers momentum to a particle initially at rest,
leaving it on shell with spatial momentum (0,0,p). We work at leading
soft order. The two external-line graphs are evaluated for both
transverse photon polarizations, including the azimuthal integration.
-/
namespace FromAxioms.SoftRadiation
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace
open Forces

abbrev Four := Fin 4 → ℝ

def energy (m p : ℝ) := √(m^2+p^2)
def initial (m : ℝ) : Four := ![m,0,0,0]
def recoil (m p : ℝ) : Four := ![energy m p,0,0,p]
def photon (u φ w : ℝ) : Four := ![w,w*√(1-u^2)*cos φ,w*√(1-u^2)*sin φ,w*u]
def polar (u φ : ℝ) : Four := ![0,u*cos φ,u*sin φ,-√(1-u^2)]
def azimuth (φ : ℝ) : Four := ![0,-sin φ,cos φ,0]

theorem shell (m p : ℝ) : minkowski (recoil m p) (recoil m p) = -m^2 := by
  rw [recoil,minkowski_vec,energy,← sq,Real.sq_sqrt (by positivity)]
  ring

theorem timelike {m : ℝ} (hm : 0 < m) (p : ℝ) : |p| < energy m p := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  exact lt_add_of_pos_left _ (sq_pos_of_pos hm)

theorem kinematics {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (φ w : ℝ) :
    let k := photon u φ w
    let a := polar u φ
    let b := azimuth φ
    minkowski k k = 0 ∧ minkowski k a = 0 ∧ minkowski k b = 0 ∧
    minkowski a a = 1 ∧ minkowski b b = 1 ∧ minkowski a b = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-u^2 by nlinarith [hu.1,hu.2])
  have hc := Real.sin_sq_add_cos_sq φ
  simp only [photon,polar,azimuth,minkowski_vec]
  refine ⟨?_,?_,by ring,?_,?_,by ring⟩
  · linear_combination w^2*(√(1-u^2))^2*hc + w^2*hs
  · linear_combination w*u*√(1-u^2)*hc
  · linear_combination u^2*hc + hs
  · linear_combination hc

def graphs (m p e : ℝ) (k a : Four) :=
  let q := recoil m p
  let r := initial m
  e * minkowski (q+(q+k)) a / (minkowski (q+k) (q+k)+m^2) +
    e * minkowski (r+(r-k)) a / (minkowski (r-k) (r-k)+m^2)

theorem current (m p e : ℝ) {k a : Four} (hk : minkowski k k = 0)
    (ha : minkowski k a = 0) :
    graphs m p e k a = e * (minkowski (recoil m p) a / minkowski (recoil m p) k) -
      e * (minkowski (initial m) a / minkowski (initial m) k) := by
  have hi : minkowski (initial m) (initial m) = -m^2 := by rw [initial,minkowski_vec]; ring
  dsimp only [graphs]
  rw [Soft.scalar_soft_factor_outgoing _ minkowski_symm _ _ _ _ _ (shell m p) hk ha,
    Soft.scalar_soft_factor_incoming _ minkowski_symm _ _ _ _ _ hi hk ha,sub_eq_add_neg]

def emission (m p e u w : ℝ) := e*p*√(1-u^2) / (w*(energy m p-p*u))

theorem amplitudes (m p e : ℝ) {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (φ w : ℝ) :
    graphs m p e (photon u φ w) (polar u φ) = emission m p e u w ∧
    graphs m p e (photon u φ w) (azimuth φ) = 0 := by
  obtain ⟨hk,ha,hb,_⟩ := kinematics hu φ w
  rw [current _ _ _ hk ha,current _ _ _ hk hb]
  simp [recoil,initial,photon,polar,azimuth,minkowski_vec,emission]
  rw [show -(energy m p * w) + p * (w*u) = -(w*(energy m p-p*u)) by ring,div_neg]
  ring


def angular (m p e u : ℝ) := (e*p*√(1-u^2)/(energy m p-p*u))^2 / (8*π^2)

theorem denominator {m : ℝ} (hm : 0 < m) (p : ℝ) {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    0 < energy m p - p*u := by
  have he : p*u ≤ |p| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hu))
  exact sub_pos.mpr (he.trans_lt (timelike hm p))

theorem real_density (m p e : ℝ) {u w : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (hw : 0 < w) :
    (∫ φ in (0:ℝ)..(2*π), w / (2*(2*π)^3) *
      ((graphs m p e (photon u φ w) (polar u φ))^2 +
       (graphs m p e (photon u φ w) (azimuth φ))^2)) =
      angular m p e u * w⁻¹ := by
  simp_rw [(amplitudes m p e hu _ w).1,(amplitudes m p e hu _ w).2]
  rw [intervalIntegral.integral_const,smul_eq_mul]
  unfold angular emission
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
  ring


end
end FromAxioms.SoftRadiation
