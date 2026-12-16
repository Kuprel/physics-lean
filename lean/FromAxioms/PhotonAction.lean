import FromAxioms.MassiveResponse
import FromAxioms.PhysicalInputs

/-!
# A photon kinetically mixed with a massive neutral vector

Work with real amplitudes of one Fourier mode, metric (-,+,+,+). Choose
unit transverse kinetic coefficients for both vectors and the Proca
quadratic form for B. Leave the photon mass term, its longitudinal
coefficient and the longitudinal mixing free. Gauge invariance of the
action for arbitrary off-shell fields fixes all three.
-/
namespace FromAxioms.PhotonAction
noncomputable section
open Matrix Forces MassiveResponse

theorem symmetric (A B : Vec) : kdot A B = kdot B A := by
  unfold kdot
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem add_right (A B C : Vec) : kdot A (B + C) = kdot A B + kdot A C := by
  simp [kdot, mul_add, Finset.sum_add_distrib]

theorem scale_right (A B : Vec) (s : ℝ) : kdot A (s • B) = s * kdot A B := by
  simp only [kdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem zero_right (A : Vec) : kdot A 0 = 0 := by simp [kdot]

theorem nondegenerate (A : Vec) (h : ∀ X, kdot A X = 0) : A = 0 := by
  funext i
  have ht := h (Pi.single i 1)
  simp [kdot, Pi.single_apply] at ht
  have hs : sgn i ≠ 0 := by fin_cases i <;> norm_num [sgn, vec4_2, vec4_3]
  exact ht.resolve_left hs

/-- The coefficient u is a signed mass squared. The source is added later. -/
def action (M g b d u : ℝ) (k A B : Vec) :=
  ((ksq k + u) * kdot A A + b * (kdot k A)^2) / 2 +
  g * ksq k * kdot A B + d * kdot k A * kdot k B +
  ((M^2 + ksq k) * kdot B B - (kdot k B)^2) / 2

def Gauge (M g b d u : ℝ) : Prop :=
  ∀ (k A B : Vec) (s : ℝ), action M g b d u k (A + s • k) B = action M g b d u k A B

theorem coefficients (M g b d u : ℝ) :
    Gauge M g b d u ↔ b = -1 ∧ d = -g ∧ u = 0 := by
  constructor
  · intro h
    have h₁ := h ![0,1,0,0] 0 0 1
    have h₂ := h ![0,2,0,0] 0 0 1
    have h₃ := h ![0,1,0,0] 0 ![0,1,0,0] 1
    norm_num [action, ksq_eq, kdot, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3,
      vec4_2, vec4_3] at h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ k A B s
    unfold action
    rw [symmetric (A + s • k) B, add_right, add_right, add_right, scale_right,
      symmetric (A + s • k) A, add_right, scale_right, scale_right, scale_right,
      symmetric A k, symmetric B A, symmetric B k,
      symmetric (A + s • k) k, add_right, scale_right, show kdot k k = ksq k from rfl]
    ring

/-- The leading operator is the transverse kinetic form with unit normalization. -/
def leading (k A : Vec) : Vec := maxwell k A

theorem equation : PhysicalInputs.VectorEquation leading 1 (-1) 0 := by
  intro k A i
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
  rfl

theorem transverse (k A : Vec) : kdot k (leading k A) = 0 :=
  (maxwell_unique 1 (-1)).mpr rfl k A

theorem pure_gauge (k : Vec) (s : ℝ) : leading k (s • k) = 0 :=
  funext ((maxwell_gauge 1 (-1)).mpr rfl k s)

theorem form (k A : Vec) : leading k A = ksq k • A + (-kdot k A) • k := by
  funext i
  change candidate1 1 (-1) k A i = _
  simp only [candidate1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pairing (k A X : Vec) :
    kdot X (leading k A) = ksq k * kdot X A - kdot k A * kdot k X := by
  rw [form, add_right, scale_right, scale_right, symmetric X k]
  ring

theorem square (k A : Vec) : leading k (leading k A) = ksq k • leading k A := by
  rw [form k (leading k A), transverse, neg_zero, zero_smul, add_zero]

/-- The mixed kinetic density is symmetric and has both gauge directions in its kernel. -/
def kinetic (k A B : Vec) := kdot A (leading k B)

theorem kinetic_symm (k A B : Vec) : kinetic k A B = kinetic k B A := by
  rw [kinetic, kinetic, pairing, pairing, symmetric A B, mul_comm (kdot k A)]

theorem kinetic_linear (k A B X : Vec) (s : ℝ) :
    kinetic k A (B + s • X) = kinetic k A B + s * kinetic k A X := by
  unfold kinetic leading
  rw [map_add, map_smul, add_right, scale_right]

theorem density (M g : ℝ) (k A B : Vec) :
    action M g (-1) (-g) 0 k A B = kinetic k A A / 2 + g * kinetic k A B +
      (kinetic k B B + M^2 * kdot B B) / 2 := by
  simp only [action, kinetic, pairing]
  ring

theorem order (t : ℝ) (k A : Vec) : leading (t • k) A = t^2 • leading k A :=
  maxwell_scale t k A

end
end FromAxioms.PhotonAction
