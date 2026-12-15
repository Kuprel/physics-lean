import FromAxioms.DiracHelicity

/-!
# A spinor collision with nonzero photon and graviton poles

Two incoming and two outgoing massive particles, a right-angle deflection
in the center-of-momentum frame and a contact readout of their first spinor
components. The direct field response is nonzero. The soft coefficients
are computed without supplying a propagator or a radiation amplitude.
-/
namespace FromAxioms.SoftShell.Dirac.Collision
noncomputable section
open Forces QEDScattering TreePoles Emission Filter Topology
open HigherSpin (soft mink pol)

abbrev I := Fin 4

def p : I → Four := ![![5,3,0,0], ![5,-3,0,0], ![5,0,3,0], ![5,0,-3,0]]

theorem balance : p 0 + p 1 = p 2 + p 3 := by
  funext i
  fin_cases i <;> norm_num [p, vec4_2, vec4_3]

theorem mass (i : I) : minkowski (p i) (p i) = -(4:ℝ)^2 := by
  fin_cases i <;> norm_num [p, minkowski_apply, vec4_2, vec4_3]

def state (a : Four) : Spinor :=
  (Complex.I * 4)⁻¹ • symbol.A a (Complex.I * 4) ![1,0,0,0]

theorem on_shell (i : I) : Matrix.mulVec (dirac 4 (p i)) (state (p i)) = 0 := by
  rw [← kinetic, state, map_smul, show (↑(4:ℝ):ℂ) = 4 by norm_num, ← mul_apply_eq_comp]
  rw [symbol.factor, mass, mul_pow, Complex.I_sq]
  norm_num

theorem normalized (a : Four) : state a 0 = 1 := by
  have h : symbol.L a ![1,0,0,0] 0 = 0 := by
    change gamma (vec a) ![1,0,0,0] 0 = _
    rw [gamma_real]
    simp [Soft.slash, Soft.gam, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      vec4_2, vec4_3, Soft.g0, Soft.g1, Soft.g2, Soft.g3, Complex.real_smul]
  rw [state, Symbol.A, add_apply, smul_apply, one_apply_eq_self]
  rw [Pi.smul_apply, Pi.add_apply, h, zero_add, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change (Complex.I * 4)⁻¹ * (Complex.I * 4 * 1) = 1
  rw [mul_one, inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero (by norm_num))]

def data (g : I → ℂ) : Data I where
  p := p
  q := Gauge.q
  m _ := 4
  s := ![-1,-1,1,1]
  g := g
  u i := state (p i)
  shell := mass
  state := on_shell
  sign i := by fin_cases i <;> simp [vec4_2, vec4_3]
  away i := by fin_cases i <;> norm_num [p, Gauge.q, minkowski_apply, vec4_2, vec4_3]

def amplitude : ContinuousMultilinearMap ℂ (fun _ : I => Spinor) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ I ℂ).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.proj 0)

def contact (g : I → ℂ) : Hard (data g).u where
  H := amplitude
  read _ z := amplitude z.2 + z.1
  base := by filter_upwards with x; simp
  smooth := by
    change ContDiffAt ℝ 2 (fun z : ℝ × ℝ × (I → Spinor) => amplitude z.2.2 + z.2.1) _
    have ha : ContDiff ℝ 2 amplitude := amplitude.contDiff.restrict_scalars ℝ
    exact ((ha.comp (contDiff_snd.comp contDiff_snd)).add
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))).contDiffAt

theorem hard (g : I → ℂ) : (contact g).H (data g).u = 1 := by
  change ∏ i : I, state (p i) 0 = 1
  simp [normalized]

def charge : I → ℂ := ![1,0,1,0]
def axis : Four := ![0,1,0,0]

theorem maxwell : candidate1 1 (-1) Gauge.q axis = 0 := by
  funext i
  norm_num [candidate1, ksq_eq, kdot, Gauge.q, axis, sgn, Fin.sum_univ_four, vec4_2, vec4_3]

theorem photon :
    (data charge).Forced (contact charge)
      (fun _ i => charge i • Matrix.mulVec (Soft.slash Soft.gam axis) (state (p i))) (3/5) := by
  have h := ((data charge).photon (contact charge) axis standard.nonzero maxwell
    (by rintro ⟨r,hr⟩; simpa [data, Gauge.q, axis] using congrFun hr 1)).2
  rw [hard, mul_one] at h
  have he : soft 1 (data charge).weights (vec ∘ (data charge).p)
      (vec (data charge).q) (vec axis) = 3/5 := by
    simp only [soft, Fin.sum_univ_four, Function.comp_apply, Data.weights, data, p, vec4_2, vec4_3]
    norm_num [charge, Gauge.q, axis, mink, vec, vec4_2, vec4_3]
  rw [he] at h
  exact h

theorem graviton :
    (data 1).Forced (contact 1) ((data 1).stress pol) (36/5) := by
  have h := ((data 1).graviton (contact 1) standard).2.2
  rw [hard, mul_one] at h
  have he : soft 2 (data 1).weights (vec ∘ (data 1).p) (vec (data 1).q) pol = 36/5 := by
    simp only [soft, Fin.sum_univ_four, Function.comp_apply, Data.weights, data, p, vec4_2, vec4_3]
    norm_num [Gauge.q, pol, mink, vec, vec4_2, vec4_3, mul_pow, Complex.I_sq]
  rw [he] at h
  exact h

end
end FromAxioms.SoftShell.Dirac.Collision
