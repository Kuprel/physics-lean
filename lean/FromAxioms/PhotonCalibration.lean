import FromAxioms.PhotonOperators
import FromAxioms.LocalInertial

/-!
# Matching the photon equation to a local field-strength law

For the local extension, consider the three metric contractions of the
first derivative of a two-form in an orthonormal frame. Matching the
low-momentum limit fixes the law on all skew jets, including affine
trials that are not plane waves. Using this class of laws in every frame
is a model choice. The flat estimate gives no bound on extra curvature
couplings.
-/
namespace FromAxioms.PhotonCalibration
noncomputable section
open Matrix CoordinateChange Curvature LocalInertial Forces MassiveResponse
  PhotonAction PhotonElimination PhotonExpansion PhotonBounds PhotonOperators Filter Topology

/-- Contract the derivative with the first slot, with the second slot,
or contract the two field slots with one another. -/
def contraction (a b c : ℝ) : Law := fun _ _ _ N i =>
  ∑ j, sgn j * (a * N j j i + b * N j i j + c * N i j j)

theorem skew_value (a b c : ℝ) (U V F N) (h : ∀ j : Fin 4, (N j : Mat 4 ℝ)ᵀ = -N j) :
    contraction a b c U V F N = (a - b) • source N := by
  have hs (i j l : Fin 4) : N i l j = -N i j l :=
    congrArg (fun T => T j l) (h i)
  funext i
  simp only [contraction, source, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hz : N i j j = 0 := by linarith [hs i j j]
  rw [hz, hs j j i]
  ring

def planeJet (k A : Vec) (i : Fin 4) : Mat 4 ℝ :=
  Matrix.of fun a b => k i * (k a * A b - k b * A a)

theorem symbol (a b c : ℝ) (k A : Vec) :
    contraction a b c flat 0 0 (planeJet k A) = (a - b) • leading k A := by
  have hs (i : Fin 4) : (planeJet k A i)ᵀ = -planeJet k A i := by
    ext j l
    simp only [planeJet, transpose_apply, of_apply, Matrix.neg_apply]
    ring
  rw [skew_value _ _ _ _ _ _ _ hs]
  congr 1
  funext i
  simp only [source, planeJet, of_apply, ← mul_assoc]
  exact maxwell_field_strength k A i

def Matches (M g : ℝ) (R : Law) : Prop :=
  ∀ k A : Vec, Tendsto (fun t : ℝ => (t^2)⁻¹ • effective M g (t • k) A) (𝓝[≠] 0)
    (𝓝 (R flat 0 0 (planeJet k A)))

theorem match_iff {M : ℝ} (hm : 0 < M) (g a b c : ℝ) :
    Matches M g (contraction a b c) ↔ a - b = 1 := by
  constructor
  · intro h
    let e : Vec := ![0, 1, 0, 0]
    let f : Vec := ![0, 0, 1, 0]
    have hv : leading e f 2 = 1 := by
      change candidate1 1 (-1) e f 2 = 1
      norm_num [candidate1, ksq_eq, e, f, vec4_2, vec4_3]
    have hu := tendsto_nhds_unique (h e f) (small_momentum hm g e f)
    rw [symbol] at hu
    simpa only [Pi.smul_apply, smul_eq_mul, hv, mul_one] using congrFun hu 2
  · intro h k A
    rw [symbol, h, one_smul]
    exact small_momentum hm g k A

section Calibration
variable {R : Type*} [CommRing R] [Algebra ℝ R]
  (δ : Fin 4 → Derivation ℝ R R) (p : R →ₐ[ℝ] ℝ) (x : Fin 4 → R)
  {M g a b c : ℝ}

theorem calibrated (hx : Coordinates δ x) (hm : 0 < M)
    (h : Matches M g (contraction a b c)) : Calibrated δ p x (contraction a b c) := by
  intro F N _ hn
  simp only [slope δ p x hx]
  rw [skew_value _ _ _ _ _ _ _ hn, (match_iff hm g a b c).mp h, one_smul]

/-- The flat limit supplies the affine trials for the existing local
inertial theorem. The usual geometric hypotheses remain explicit. -/
theorem curved (Γ : Fin 4 → Mat 4 R) (E : Mat 4 ℝ) (F : Mat 4 R)
    (hx : Coordinates δ x) {G q : Mat 4 R} (hi : G*q = 1)
    (hc : Compatible δ Γ G) (he : Eᵀ * p.mapMatrix G * E = flat)
    (hf : Fᵀ = -F) (hm : 0 < M) (h : Matches M g (contraction a b c)) (j : Fin 4 → R) :
    localValue δ p x Γ E F G (contraction a b c) = LocalInertial.read p E j ↔
      p ∘ Maxwell.current δ Γ q F = p ∘ j :=
  extension δ p x Γ E F hx hi hc he hf _ (calibrated δ p x hx hm h) j

end Calibration

/-- From the gauge-invariant two-vector action to a controlled Maxwell
truncation. The current is determined by the variational equations.
No series, coefficient bound or calibration is assumed. -/
theorem two_derivative_electromagnetism {M g b d u E : ℝ} {k : Vec}
    (hg : Gauge M g b d u) (hp : positiveKinetic g) (h : Band M E k) (A : Vec) :
    PhysicalInputs.VectorEquation leading 1 (-1) 0 ∧
    Matches M g (contraction 1 0 0) ∧
    (∀ J : Vec, (∃ B : Vec, ∀ X Y : Vec, HasDerivAt (fun t : ℝ =>
      action M g b d u k (A + t • X) (B + t • Y) - kdot J (A + t • X)) 0 0) ↔
        effective M g k A = J) ∧
    (∀ n : ℕ, |coefficient M g n| ≤ 1 / (M^2)^(n+1)) ∧
    HasSum (term M g k A) (effective M g k A - leading k A) ∧
    ‖effective M g k A - leading k A‖ ≤ g^2 * E^2 / (M^2 - E^2) * ‖leading k A‖ := by
  obtain ⟨rfl, rfl, rfl⟩ := (coefficients ..).mp hg
  exact ⟨equation, (match_iff h.mass g 1 0 0).mpr (sub_zero _),
    fun J => full_solution h.mass h.pole g J A,
    coefficient_bound M ((stable g).mp hp), series h.pole g A, h.relative g A⟩

/-- A transverse current at half the mass threshold. Both the leading
term and the correction are nonzero, and the relative bound is attained. -/
theorem mixed_example :
    let k : Vec := ![1,0,0,0]
    let A : Vec := ![0,1,0,0]
    let J := effective 2 (1/2) k A
    (∃ B, stationary 2 (1/2) k J A B) ∧
    J 1 = -13/12 ∧ leading k A 1 = -1 ∧ ‖J - leading k A‖ = 1/12 * ‖leading k A‖ := by
  intro k A J
  have hg : Gauge 2 (1/2) (-1) (-(1/2)) 0 := (coefficients ..).mpr ⟨rfl,rfl,rfl⟩
  have hp : positiveKinetic (1/2) := (stable _).mpr (by norm_num)
  have h : Band 2 1 k := (sharp (E := 1) (M := 2) (by norm_num) (by norm_num) (1/2) A).1
  have ht := two_derivative_electromagnetism hg hp h A
  refine ⟨(ht.2.2.1 J).mpr rfl, ?_, ?_, ?_⟩
  · change (1 - (1/2 : ℝ)^2 * ksq k / ((2 : ℝ)^2 + ksq k)) * candidate1 1 (-1) k A 1 = _
    norm_num [candidate1,k,A,ksq_eq,vec4_2,vec4_3]
  · change candidate1 1 (-1) k A 1 = _
    norm_num [candidate1,k,A,ksq_eq,vec4_2,vec4_3]
  · have hs := (sharp (E := 1) (M := 2) (by norm_num) (by norm_num) (1/2) A).2
    change ‖J - leading k A‖ = (1/2 : ℝ)^2 * 1^2 / (2^2 - 1^2) * ‖leading k A‖ at hs
    convert hs using 2
    norm_num

end
end FromAxioms.PhotonCalibration
