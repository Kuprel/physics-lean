import FromAxioms.QED
import FromAxioms.Maxwell

/-!
# Tree-level electrodynamics

In momentum space the photon and electron propagators are rational inverses away
from their poles. Overall factors of i are stripped off. This calculation does not
choose a distributional prescription at a pole.

* Invert the Maxwell symbol with covariant gauge fixing. A conserved current projects
  out the dependence on the gauge parameter. The static exchange has kernel 1/|k|².
* Invert the Dirac symbol using the Clifford rule. Contract a photon vertex with its
  momentum and it becomes a difference of inverse propagators.
* Sum the two tree diagrams for Compton scattering. Either photon polarization can be
  shifted by its own momentum. Both identities hold for the exact amplitude and
  require no soft-momentum limit.

The tree rules specify which diagrams to sum and how to attach a polarization to
a vertex. These are physical inputs, as are the external Dirac equations.
-/

namespace FromAxioms.QEDScattering

open Matrix
open FromAxioms.Forces (ksq kdot sgn candidate1)

abbrev Four := Fin 4 → ℝ

/-! ## The photon -/

/-- Minus the Fourier symbol of the current in the flat Maxwell equations.
The second summand fixes the gauge, with ξ = 1 for Feynman gauge. -/
noncomputable def photonOperator (ξ : ℝ) (k A : Four) : Four :=
  fun μ => candidate1 1 (-1) k A μ + ξ⁻¹ * k μ * kdot k A

/-- Contract one index of the photon propagator with a current. -/
noncomputable def photon (ξ : ℝ) (k J : Four) : Four :=
  fun μ => J μ / ksq k + (ξ - 1) * k μ * kdot k J / ksq k ^ 2

theorem operator_eq (ξ : ℝ) (k A : Four) (μ : Fin 4) :
    photonOperator ξ k A μ = ksq k * A μ + (ξ⁻¹ - 1) * k μ * kdot k A := by
  unfold photonOperator candidate1
  ring

theorem operator_div (ξ : ℝ) (k A : Four) :
    kdot k (photonOperator ξ k A) = ξ⁻¹ * ksq k * kdot k A := by
  have h := Forces.divergence_candidate1 1 (-1) k A
  rw [show (1 : ℝ) + -1 = 0 by norm_num, zero_mul] at h
  change ∑ i, sgn i * k i * photonOperator ξ k A i = _
  simp only [photonOperator, mul_add, Finset.sum_add_distrib, h, zero_add]
  rw [ksq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem photon_div (ξ : ℝ) (k J : Four) (hk : ksq k ≠ 0) :
    kdot k (photon ξ k J) = ξ * kdot k J / ksq k := by
  have h : ∀ i, sgn i * k i * photon ξ k J i =
      sgn i * k i * J i / ksq k +
        sgn i * k i * k i * ((ξ - 1) * kdot k J / ksq k ^ 2) := by
    intro i
    unfold photon
    ring
  change ∑ i, sgn i * k i * photon ξ k J i = _
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  change kdot k J / ksq k + ksq k * ((ξ - 1) * kdot k J / ksq k ^ 2) = _
  field_simp
  ring

/-- The propagator inverts the gauge-fixed equation for arbitrary sources. -/
theorem photon_right_inverse (ξ : ℝ) (k J : Four) (hξ : ξ ≠ 0) (hk : ksq k ≠ 0) :
    photonOperator ξ k (photon ξ k J) = J := by
  funext μ
  rw [operator_eq, photon_div _ _ _ hk, photon]
  field_simp
  ring

theorem photon_left_inverse (ξ : ℝ) (k A : Four) (hξ : ξ ≠ 0) (hk : ksq k ≠ 0) :
    photon ξ k (photonOperator ξ k A) = A := by
  funext μ
  rw [photon, operator_eq, operator_div]
  field_simp
  ring

/-- A conserved source gives a transverse field, independent of ξ.
The expression extends to ξ = 0 on this subspace. -/
theorem photon_conserved (ξ : ℝ) (k J : Four) (hc : kdot k J = 0) :
    photon ξ k J = fun μ => J μ / ksq k := by
  funext μ
  simp [photon, hc]

/-- In Lorenz gauge, solve the ungauged Maxwell equation as well. -/
theorem photon_maxwell (ξ : ℝ) (k J : Four) (hk : ksq k ≠ 0) (hc : kdot k J = 0) :
    candidate1 1 (-1) k (photon ξ k J) = J ∧ kdot k (photon ξ k J) = 0 := by
  have ht : kdot k (photon ξ k J) = 0 := by simp [photon_div ξ k J hk, hc]
  refine ⟨?_, ht⟩
  funext μ
  rw [candidate1, ht, photon_conserved ξ k J hc]
  simp
  field_simp

/-- Lift the momentum-space solution back to the field strength of a plane wave.
The minus sign comes from two derivatives of the wave. -/
theorem photon_solves_wave {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (φ : A)
    (ξ : ℝ) (k J : Four) (hk : ksq k ≠ 0) (hc : kdot k J = 0)
    (hφ : ∀ μ ν, δ μ (δ ν φ) = (-(k μ * k ν)) • φ) (μ : Fin 4) :
    Maxwell.current δ 0 Curvature.flat
        (Maxwell.fieldStrength δ fun ν => photon ξ k J ν • φ) μ = (-J μ) • φ := by
  rw [Maxwell.flat_current_eq_candidate δ k _ φ hφ, (photon_maxwell ξ k J hk hc).1]

/-- With the mostly-plus metric we use minus the current contraction for the
static interaction kernel. -/
noncomputable def exchange (ξ : ℝ) (k J J' : Four) : ℝ := -kdot J' (photon ξ k J)

theorem exchange_conserved (ξ : ℝ) (k J J' : Four) (hc : kdot k J = 0) :
    exchange ξ k J J' = -kdot J' J / ksq k := by
  rw [exchange, photon_conserved ξ k J hc, neg_div]
  simp only [kdot, ← mul_div_assoc, Finset.sum_div]

/-- Time-independent charges exchange spatial momentum. -/
theorem static_exchange (ξ q₁ q₂ : ℝ) (k : Four) (h0 : k 0 = 0) :
    exchange ξ k ![q₁, 0, 0, 0] ![q₂, 0, 0, 0] =
      q₁ * q₂ / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  have hc : kdot k ![q₁, 0, 0, 0] = 0 := by
    simp [kdot, Fin.sum_univ_four, h0]
  rw [exchange_conserved _ _ _ _ hc, Forces.ksq_eq]
  simp [kdot, sgn, Fin.sum_univ_four, h0, sq, mul_comm q₁ q₂]

/-! ## The electron -/

open FromAxioms.Soft (slash dot gam)
open Complex (I)

abbrev Spinor := Fin 4 → ℂ
abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- With signature (-,+,+,+) the positive branch at rest has eigenvalue i m. -/
noncomputable def dirac (m : ℝ) (p : Four) : SpinMatrix :=
  slash gam p - (I * m) • 1

/-- The free fermion propagator, in the same convention as the external spinors. -/
noncomputable def electron (m : ℝ) (p : Four) : SpinMatrix :=
  (dot p p + m ^ 2)⁻¹ • (slash gam p + (I * m) • 1)

/-- The Clifford relation supplies precisely the scalar denominator. -/
theorem dirac_factor (m : ℝ) (p : Four) :
    dirac m p * (slash gam p + (I * m) • 1) = (dot p p + m ^ 2) • (1 : SpinMatrix) := by
  have hsq := (QED.dirac_square_iff_clifford gam).mpr Soft.gam_clifford p
  have hi : (I * m) * (I * m) = -((m ^ 2 : ℝ) : ℂ) := by
    rw [← sq, mul_pow, Complex.I_sq, neg_one_mul]
    push_cast
    rfl
  rw [dirac, sub_mul, mul_add, mul_add, hsq, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    one_mul, Matrix.smul_mul, one_mul, smul_smul, hi, add_smul, QED.real_smul_matrix (m ^ 2),
    neg_smul]
  abel

theorem electron_inverse (m : ℝ) (p : Four) (hp : dot p p + m ^ 2 ≠ 0) :
    dirac m p * electron m p = 1 ∧ electron m p * dirac m p = 1 := by
  have h : dirac m p * electron m p = 1 := by
    rw [electron, Matrix.mul_smul, dirac_factor, smul_smul, inv_mul_cancel₀ hp, one_smul]
  exact ⟨h, mul_eq_one_comm.mp h⟩

theorem dot_minkowski (p q : Four) : dot p q = Forces.minkowski p q := by
  rw [QED.dot_expand, Forces.minkowski_apply]

/-- For real incident and scattered photons the two denominators reduce to
2 p·k and -2 p·k'. Their nonvanishing is the only kinematic restriction on inversion. -/
theorem compton_poles (m : ℝ) (p k k' : Four) (hp : dot p p = -m ^ 2)
    (hk : dot k k = 0) (hk' : dot k' k' = 0) :
    dot (p + k) (p + k) + m ^ 2 = 2 * dot p k ∧
    dot (p - k') (p - k') + m ^ 2 = -(2 * dot p k') := by
  simp only [dot_minkowski] at hp hk hk' ⊢
  exact ⟨Soft.pole_outgoing _ Forces.minkowski_symm _ _ _ hp hk,
    Soft.pole_incoming _ Forces.minkowski_symm _ _ _ hp hk'⟩

/-- The tree-level Ward identity at one vertex, valid also off shell. -/
theorem vertex_identity (m : ℝ) (p q : Four) :
    slash gam (q - p) = dirac m q - dirac m p := by
  rw [QED.slash_sub, dirac, dirac]
  abel

/-- Insert a spin matrix between an incoming column and an outgoing row. -/
def sandwich (u v : Spinor) (M : SpinMatrix) : ℂ := v ⬝ᵥ M *ᵥ u

theorem sandwich_add (u v : Spinor) (A B : SpinMatrix) :
    sandwich u v (A + B) = sandwich u v A + sandwich u v B := by
  rw [sandwich, add_mulVec, dotProduct_add]
  rfl

theorem sandwich_sub (u v : Spinor) (A B : SpinMatrix) :
    sandwich u v (A - B) = sandwich u v A - sandwich u v B := by
  rw [sandwich, sub_mulVec, dotProduct_sub]
  rfl

theorem sandwich_smul (u v : Spinor) (c : ℝ) (A : SpinMatrix) :
    sandwich u v (c • A) = c • sandwich u v A := by
  rw [sandwich, smul_mulVec, dotProduct_smul]
  rfl

theorem incoming_zero {u v : Spinor} {D : SpinMatrix} (h : D *ᵥ u = 0) (A : SpinMatrix) :
    sandwich u v (A * D) = 0 := by
  rw [sandwich, ← mulVec_mulVec, h, mulVec_zero, dotProduct_zero]

theorem outgoing_zero {u v : Spinor} {D : SpinMatrix} (h : v ᵥ* D = 0) (A : SpinMatrix) :
    sandwich u v (D * A) = 0 := by
  rw [sandwich, ← mulVec_mulVec, dotProduct_mulVec, h, zero_dotProduct]

/-- The current between solutions of the external Dirac equations is conserved. -/
theorem transition_current (m : ℝ) (p q : Four) (u v : Spinor)
    (hu : dirac m p *ᵥ u = 0) (hv : v ᵥ* dirac m q = 0) :
    ∑ μ, (q μ - p μ) • sandwich u v (gam μ) = 0 := by
  have h : sandwich u v (slash gam (q - p)) = 0 := by
    rw [vertex_identity m, sandwich_sub]
    have h₁ := outgoing_zero (u := u) hv 1
    have h₂ := incoming_zero (v := v) hu 1
    rw [mul_one] at h₁
    rw [one_mul] at h₂
    rw [h₁, h₂, sub_zero]
  simpa only [sandwich, slash, Pi.sub_apply, sum_mulVec, smul_mulVec,
    dotProduct_sum, dotProduct_smul] using h

/-! ## Compton scattering -/

/-- The two time orderings on the electron line. S and U are the internal propagators,
a and b are the incoming and outgoing photon polarization vectors. -/
noncomputable def diagrams (S U : SpinMatrix) (a b : Four) : SpinMatrix :=
  slash gam b * S * slash gam a + slash gam a * U * slash gam b

/-- The reduced tree amplitude. The overall coupling and phase factor are omitted. -/
noncomputable def compton (m : ℝ) (p k k' a b : Four) (u v : Spinor) : ℂ :=
  sandwich u v (diagrams (electron m (p + k)) (electron m (p - k')) a b)

/-- The incoming contraction leaves +B from the first diagram and -B from the second. -/
theorem ward_pair {u v : Spinor} {D D' E F S U K : SpinMatrix} (B : SpinMatrix)
    (hu : D *ᵥ u = 0) (hv : v ᵥ* D' = 0)
    (hs : S * E = 1) (ht : F * U = 1)
    (h₁ : K = E - D) (h₂ : K = D' - F) :
    sandwich u v (B * S * K + K * U * B) = 0 := by
  rw [sandwich_add]
  conv_lhs =>
    lhs
    rw [h₁, mul_sub, sandwich_sub, incoming_zero hu, sub_zero, mul_assoc, hs, mul_one]
  rw [h₂, sub_mul, sub_mul, sandwich_sub, mul_assoc, outgoing_zero hv, ht, one_mul]
  abel

/-- Momentum conservation ties both orientations of each vertex to the same photon. -/
theorem compton_ward (m : ℝ) (p p' k k' : Four) (u v : Spinor)
    (hP : p + k = p' + k') (hu : dirac m p *ᵥ u = 0) (hv : v ᵥ* dirac m p' = 0)
    (hs : dot (p + k) (p + k) + m ^ 2 ≠ 0)
    (ht : dot (p - k') (p - k') + m ^ 2 ≠ 0) :
    (∀ b, compton m p k k' k b u v = 0) ∧ (∀ a, compton m p k k' a k' u v = 0) := by
  have hS := electron_inverse m (p + k) hs
  have hU := electron_inverse m (p - k') ht
  constructor
  · intro b
    exact ward_pair (slash gam b) hu hv hS.2 hU.1
      (by rw [← vertex_identity, add_sub_cancel_left])
      (by rw [← vertex_identity, show p' - (p - k') = k by
                rw [sub_sub_eq_add_sub, ← hP, add_sub_cancel_left]])
  · intro a
    have h₁ : -slash gam k' = dirac m (p - k') - dirac m p := by
      rw [← vertex_identity, QED.slash_sub, QED.slash_sub]
      abel
    have h₂ : -slash gam k' = dirac m p' - dirac m (p + k) := by
      rw [hP, ← vertex_identity, QED.slash_sub, QED.slash_add]
      abel
    have h := ward_pair (slash gam a) hu hv hU.2 hS.1 h₁ h₂
    rw [mul_neg, neg_mul, neg_mul, ← neg_add, add_comm, sandwich, neg_mulVec,
      dotProduct_neg, neg_eq_zero] at h
    exact h

theorem slash_shift (a k : Four) (c : ℝ) :
    slash gam (a + c • k) = slash gam a + c • slash gam k := by
  rw [QED.slash_add]
  simp only [slash, Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul]

theorem diagrams_shift_in (S U : SpinMatrix) (a b k : Four) (c : ℝ) :
    diagrams S U (a + c • k) b = diagrams S U a b + c • diagrams S U k b := by
  unfold diagrams
  rw [slash_shift, mul_add, add_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_add]
  abel

theorem diagrams_shift_out (S U : SpinMatrix) (a b k : Four) (c : ℝ) :
    diagrams S U a (b + c • k) = diagrams S U a b + c • diagrams S U a k := by
  unfold diagrams
  rw [slash_shift, add_mul, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_add]
  abel

/-- Both photon polarizations may be changed independently, by any real multiples
of the respective momenta, without changing the amplitude. -/
theorem compton_gauge (m : ℝ) (p p' k k' a b : Four) (u v : Spinor)
    (hP : p + k = p' + k') (hu : dirac m p *ᵥ u = 0) (hv : v ᵥ* dirac m p' = 0)
    (hs : dot (p + k) (p + k) + m ^ 2 ≠ 0)
    (ht : dot (p - k') (p - k') + m ^ 2 ≠ 0) (c d : ℝ) :
    compton m p k k' (a + c • k) (b + d • k') u v = compton m p k k' a b u v := by
  obtain ⟨hi, ho⟩ := compton_ward m p p' k k' u v hP hu hv hs ht
  unfold compton at hi ho ⊢
  rw [diagrams_shift_in, sandwich_add, sandwich_smul, hi, smul_zero, add_zero,
    diagrams_shift_out, sandwich_add, sandwich_smul, ho, smul_zero, add_zero]

/-! ## Kinematics and a nonzero amplitude -/

/-- A photon of frequency ω meets an electron initially at rest. Energy-momentum
conservation and the final mass shell give the Compton shift in reciprocal energy. -/
theorem compton_shift (m ω ω' θ : ℝ) (hm : m ≠ 0) (hw : ω ≠ 0) (hw' : ω' ≠ 0)
    (p' : Four)
    (hP : p' + ![ω', ω' * Real.sin θ, 0, ω' * Real.cos θ] =
      ![m, 0, 0, 0] + ![ω, 0, 0, ω])
    (hp' : dot p' p' = -m ^ 2) :
    1 / ω' - 1 / ω = (1 - Real.cos θ) / m := by
  have h := eq_sub_of_add_eq hP
  rw [h, QED.dot_expand] at hp'
  simp only [Pi.sub_apply, Pi.add_apply, Forces.vec4_0, Forces.vec4_1,
    Forces.vec4_2, Forces.vec4_3] at hp'
  field_simp
  linear_combination -hp' / 2 + ω' ^ 2 / 2 * Real.sin_sq_add_cos_sq θ

/-- A column and its adjoint row for a rest electron, with squared norm two. -/
def restIn : Spinor := ![1, 0, I, 0]
def restOut : Spinor := ![1, 0, -I, 0]

theorem rest_external (m : ℝ) :
    dirac m ![m, 0, 0, 0] *ᵥ restIn = 0 ∧ restOut ᵥ* dirac m ![m, 0, 0, 0] = 0 := by
  constructor
  · rw [dirac, restIn, sub_mulVec, smul_mulVec, one_mulVec,
      (QED.rest_solutions m).1, sub_self]
  · rw [dirac, QED.slash_rest, vecMul_sub, vecMul_smul, vecMul_smul, vecMul_one]
    ext i
    fin_cases i <;> simp [restOut, Soft.g0,
      Complex.real_smul] <;> ring_nf
    simp [Complex.I_sq]

theorem rest_vertices (μ : Fin 4) :
    sandwich restIn restOut (gam μ) = if μ = 0 then 2 * I else 0 := by
  fin_cases μ <;> simp [sandwich, restIn, restOut, gam, Soft.g0, Soft.g1, Soft.g2, Soft.g3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Normalize the resting time component to the charge. -/
noncomputable def restCurrent (q : ℝ) : Four :=
  fun μ => q / 2 * (sandwich restIn restOut (gam μ)).im

theorem rest_current (q : ℝ) : restCurrent q = ![q, 0, 0, 0] := by
  funext μ
  rw [restCurrent, rest_vertices]
  fin_cases μ <;> simp

/-- The current contraction for two resting spinors has the static kernel. -/
theorem rest_exchange (ξ q₁ q₂ : ℝ) (k : Four) (h0 : k 0 = 0) :
    exchange ξ k (restCurrent q₁) (restCurrent q₂) =
      q₁ * q₂ / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  rw [rest_current, rest_current, static_exchange ξ q₁ q₂ k h0]

/-- In forward scattering the two internal momenta give opposite denominators. -/
theorem forward_propagators (m : ℝ) (p k : Four) (hp : dot p p = -m ^ 2)
    (hk : dot k k = 0) :
    electron m (p + k) + electron m (p - k) = (dot p k)⁻¹ • slash gam k := by
  obtain ⟨hs, hu⟩ := compton_poles m p k k hp hk hk
  rw [electron, electron, hs, hu, QED.slash_add, QED.slash_sub, inv_neg, mul_inv]
  module

/-- For identical transverse unit polarizations the forward amplitude reduces
to a single current matrix element. -/
theorem forward_amplitude (m : ℝ) (p k a : Four) (u v : Spinor)
    (hp : dot p p = -m ^ 2) (hk : dot k k = 0) (ha : dot a a = 1)
    (ht : dot a k = 0) :
    compton m p k k a a u v = -(dot p k)⁻¹ • sandwich u v (slash gam k) := by
  have ha' := (QED.dirac_square_iff_clifford gam).mpr Soft.gam_clifford a
  rw [ha, one_smul] at ha'
  have h := Soft.slash_anticomm gam Soft.gam_clifford a k
  rw [ht, mul_zero, zero_smul, add_eq_zero_iff_eq_neg] at h
  rw [compton, diagrams, ← add_mul, ← mul_add, forward_propagators m p k hp hk,
    Matrix.mul_smul, Matrix.smul_mul, h, neg_mul, mul_assoc, ha', mul_one,
    smul_neg, ← neg_smul, sandwich_smul]

/-- A genuine transverse polarization with a nonzero amplitude. The incoming
and outgoing spinors are those of rest_external, with the normalization above. -/
theorem forward_rest (m ω : ℝ) (hm : m ≠ 0) (hw : ω ≠ 0) :
    compton m ![m, 0, 0, 0] ![ω, 0, 0, ω] ![ω, 0, 0, ω] ![0, 1, 0, 0]
      ![0, 1, 0, 0] restIn restOut = 2 * I / m ∧ 2 * I / (m : ℂ) ≠ 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hw' : (ω : ℂ) ≠ 0 := by exact_mod_cast hw
  refine ⟨?_, div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hm'⟩
  have h : ∀ k : Four, sandwich restIn restOut (slash gam k) =
      ∑ μ, k μ • sandwich restIn restOut (gam μ) := by
    intro k
    simp only [sandwich, slash, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
  rw [forward_amplitude _ _ _ _ _ _ (by simp [QED.dot_expand, sq])
    (by simp [QED.dot_expand]) (by simp [QED.dot_expand]) (by simp [QED.dot_expand]), h]
  simp [QED.dot_expand, rest_vertices, Complex.real_smul]
  field_simp

end FromAxioms.QEDScattering
