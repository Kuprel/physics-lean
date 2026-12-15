import FromAxioms.ScalarExchange

/-!
# Ward cancellation and a deflecting example for scalar exchange

For a conserved charge at each cubic interaction, the internal emission
cancels the change in the external terms under a gauge shift, at finite
wave momentum. The example has nonzero residues for both spins.
-/
namespace FromAxioms.ScalarExchange
noncomputable section
open Forces HigherSpin QEDScattering TreePoles Emission Filter Topology

namespace Model
variable (D : Model)

def Conserved := D.charge 0 - D.charge 2 = D.G ∧ D.charge 3 - D.charge 1 = D.G

theorem difference (h : D.Channel) (t : ℝ) :
    D.denom 0 0 - D.denom (-1) t = 2 * mink (vec D.K) D.Q * t := by
  have hn := (D.kinematics h).null
  simp only [denom, inversePropagator, shifted, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one] at hn ⊢
  linear_combination -(t : ℂ)^2 * hn

/-- On each external line a longitudinal insertion cancels its pole. -/
theorem longitudinal (h : D.Channel) (i : Leg) {t : ℝ} (ht : t ≠ 0) :
    D.numerator (Emission.photon D.Q) i t / D.external i t =
      D.weights i * (D.left * D.right / D.denom (side i) t) / t := by
  have k := D.kinematics h
  have ht' := Complex.ofReal_ne_zero.mpr ht
  have hn := k.away i
  rw [numerator, legVertex, vector_rule k.null, external, pole k i t, weights, P, pow_one]
  change mink (vec (D.p i)) D.Q ≠ 0 at hn
  rcases k.sign i with hs | hs <;> simp only [hs] <;> field_simp


theorem contact (h : D.Channel) {t : ℝ} (ht : t ≠ 0) (hd : D.denom (-1) t ≠ 0) :
    D.internal (Emission.photon D.Q) t =
      D.G * (D.left * D.right / D.denom (-1) t - D.left * D.right / D.denom 0 0) / t := by
  have h0 := D.denom_ne h 0
  have ht' := Complex.ofReal_ne_zero.mpr ht
  rw [internal, middleVertex, vector_rule (D.kinematics h).null, pow_one]
  field_simp
  linear_combination -D.left * D.right * (D.G : ℂ) * D.difference h t

theorem ward (h : D.Channel) (hc : D.Conserved) {t : ℝ} (ht : t ≠ 0)
    (hd : D.denom (-1) t ≠ 0) : D.radiation (Emission.photon D.Q) t = 0 := by
  rw [attachments, tree]
  change D.internal _ t + (∑ i, D.numerator (Emission.photon D.Q) i t / D.external i t) = 0
  rw [D.contact h ht hd]
  have hl : (D.charge 0 : ℂ) - D.charge 2 = D.G := by exact_mod_cast hc.1
  have hr : (D.charge 3 : ℂ) - D.charge 1 = D.G := by exact_mod_cast hc.2
  simp only [D.longitudinal h _ ht, Fin.sum_univ_four, weights, side, sign,
    show (0 : Leg) ≠ 2 by decide, show (1 : Leg) ≠ 2 by decide, show (3 : Leg) ≠ 2 by decide,
    one_ne_zero, show (3 : Leg) ≠ 0 by decide, if_true, if_false, or_true, or_false, D.denom_fixed]
  simp
  linear_combination -(D.left * D.right / D.denom (-1) t / t) * hl +
    (D.left * D.right / D.denom 0 0 / t) * hr


theorem gauge (h : D.Channel) (hc : D.Conserved) {t : ℝ} (ht : t ≠ 0)
    (hd : D.denom (-1) t ≠ 0) (e : V) (c : ℂ) :
    D.radiation (Emission.photon (e + c • D.Q)) t = D.radiation (Emission.photon e) t := by
  have hv (g m : ℝ) (p r : Four) :
      Emission.photon (e + c • D.Q) g m p r =
        Emission.photon e g m p r + c * Emission.photon D.Q g m p r := by
    simp only [photon_eq, current, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he : D.radiation (Emission.photon (e + c • D.Q)) t =
      D.radiation (Emission.photon e) t + c * D.radiation (Emission.photon D.Q) t := by
    simp only [attachments, tree, internal, numerator, middleVertex, legVertex, hv]
    rw [mul_add c, Finset.mul_sum, add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  rw [he, D.ward h hc ht hd, mul_zero, add_zero]

end Model

/-- Equal masses four, three-momentum of magnitude three, right-angle
scattering and a unit mass exchanged. The hard amplitude is normalized
to one. K is transverse to q and the internal emission is nonzero. -/
def collision (g : Leg → ℝ) : Model where
  p := ![![5,3,0,0], ![5,-3,0,0], ![5,0,3,0], ![5,0,-3,0]]
  mass := fun _ => 4
  charge := g
  q := ![1,0,0,1]
  M := 1
  G := 1
  left := 1
  right := 19

theorem transfer (g : Leg → ℝ) : (collision g).K = ![0,3,-3,0] := by
  funext i
  fin_cases i <;> norm_num [Model.K, collision, Forces.vec4_2, Forces.vec4_3]

theorem channel (g : Leg → ℝ) : (collision g).Channel := by
  constructor
  · funext i; fin_cases i <;> norm_num [collision, Forces.vec4_2, Forces.vec4_3]
  · norm_num [collision]
  · intro i; fin_cases i <;> norm_num [collision, minkowski_apply, Forces.vec4_2, Forces.vec4_3]
  · norm_num [collision, minkowski_apply, Forces.vec4_2, Forces.vec4_3]
  · intro i; fin_cases i <;> norm_num [collision, minkowski_apply, Forces.vec4_2, Forces.vec4_3]
  · rw [transfer]
    norm_num [collision, minkowski_apply, Forces.vec4_2, Forces.vec4_3]

theorem hard (g : Leg → ℝ) : (collision g).hard = 1 := by
  rw [Model.hard, Model.denom_zero, transfer]
  norm_num [collision, minkowski_apply, Forces.vec4_2, Forces.vec4_3]


def electromagnetic := collision ![2,1,1,2]
def gravitational := collision (fun _ => 1)

theorem conserved : electromagnetic.Conserved := by
  norm_num [Model.Conserved, electromagnetic, collision, Forces.vec4_2, Forces.vec4_3]

theorem transverse (g : Leg → ℝ) : mink (collision g).Q pol = 0 := by
  norm_num [Model.Q, vec, collision, mink, pol, Forces.vec4_2, Forces.vec4_3]

theorem photon_example :
    Expansion (electromagnetic.radiation (Emission.photon pol))
      (3/5 + 3/5 * Complex.I) := by
  have h := electromagnetic.photon (channel _) (transverse _)
  rw [electromagnetic, hard, mul_one] at h
  convert h using 1
  · rfl
  simp only [soft, Fin.sum_univ_four, Model.weights, Model.P, Model.Q, sign, collision,
    Forces.vec4_2, Forces.vec4_3]
  norm_num [mink, pol, vec, Forces.vec4_2, Forces.vec4_3]
  ring

theorem graviton_example :
    Expansion (gravitational.radiation (Emission.gravity pol)) (36/5) := by
  have ht : mink pol pol = 0 := by
    norm_num [mink, pol, Forces.vec4_2, Forces.vec4_3]
  have h := gravitational.graviton (channel _) (transverse _) ht
  rw [gravitational, hard, mul_one] at h
  convert h using 1
  · rfl
  simp only [soft, Fin.sum_univ_four, Model.weights, Model.P, Model.Q, sign, collision,
    Forces.vec4_2, Forces.vec4_3]
  norm_num [mink, pol, vec, Forces.vec4_2, Forces.vec4_3, mul_pow, Complex.I_sq]


/-- The regular graph has nonzero weight even at zero frequency. -/
theorem internal_example :
    electromagnetic.internal (Emission.photon pol) 0 = (6 - 6 * Complex.I) / 19 := by
  rw [electromagnetic, Model.internal, Model.middleVertex, vector_rule (transverse _),
    transfer, Model.denom_zero, Model.denom_zero, transfer]
  norm_num [collision, minkowski_apply, mink, pol, vec, Forces.vec4_2, Forces.vec4_3]
  ring

end
end FromAxioms.ScalarExchange
