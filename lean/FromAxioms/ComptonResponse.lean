import FromAxioms.DiracModes
import FromAxioms.TreeResponse

/-!
# Compton scattering as a mixed coefficient of the Dirac response

An incident and an outgoing wave enter as two independent perturbations.
Use the free matrix inverse in momentum space. Extract their mixed response
and read the outgoing spinor. This derives both orderings and the relative
sign, in the reduced normalization of QEDScattering. It describes the
one-electron tree sector of minimally coupled Dirac theory.
-/

namespace FromAxioms.ComptonResponse
open Matrix QEDScattering DiracModes TreeResponse
noncomputable section

abbrev Waves := Four → Spinor
abbrev Operator := Module.End ℂ Waves

/-- Multiplication by the external potential in position space shifts
a Fourier component by q. Its coefficient is a difference of free symbols. -/
def perturb (m : ℝ) (q a : Four) : Operator where
  toFun ψ r := insertion m (r - q) a *ᵥ ψ (r - q)
  map_add' ψ φ := by funext r; simp only [Pi.add_apply, mulVec_add]
  map_smul' c ψ := by funext r; simp only [RingHom.id_apply, Pi.smul_apply, mulVec_smul]

def free (m : ℝ) : Operator where
  toFun ψ r := (dirac m r)⁻¹ *ᵥ ψ r
  map_add' ψ φ := by funext r; simp only [Pi.add_apply, mulVec_add]
  map_smul' c ψ := by funext r; simp only [RingHom.id_apply, Pi.smul_apply, mulVec_smul]

/-- The exact free equation at all non-pole momenta. -/
theorem solves (m : ℝ) (r : Four) (hr : Soft.dot r r + m^2 ≠ 0) (ψ : Waves) :
    dirac m r *ᵥ free m ψ r = ψ r := by
  change dirac m r *ᵥ (dirac m r)⁻¹ *ᵥ ψ r = _
  rw [free_inverse m r hr, mulVec_mulVec, (electron_inverse m r hr).1, one_mulVec]

def Green (m : ℝ) (G : Operator) : Prop :=
  ∀ r, Soft.dot r r + m^2 ≠ 0 → ∀ ψ : Waves, dirac m r *ᵥ G ψ r = ψ r

theorem fixed {m : ℝ} {G : Operator} (hG : Green m G)
    (r : Four) (hr : Soft.dot r r + m^2 ≠ 0) (ψ : Waves) :
    G ψ r = electron m r *ᵥ ψ r := by
  have h := congrArg (fun z => electron m r *ᵥ z) (hG r hr ψ)
  simpa only [mulVec_mulVec, (electron_inverse m r hr).2, one_mulVec] using h

def incoming (p : Four) (u : Spinor) : Waves :=
  fun r => if r = p then u else 0

def read (T : Operator → PowerSeries Operator) (m : ℝ) (p k k' : Four) (u v : Spinor)
    (a b : Four) :=
  v ⬝ᵥ mixed T (perturb m k a) (perturb m (-k') b) (incoming p u) (p + k - k')

/-- Recover the perturbation used in the series by applying the project's
position-space Dirac operator to a single mode. Here f and h are the two
phase factors and hf specifies the derivative of the incoming phase. -/
theorem from_covariant_derivative {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A) (hι : ∀ μ z, δ μ (ι z) = 0)
    (e m : ℝ) (p q a : Four) (u : Spinor) (f h : A)
    (hf : ∀ μ, δ μ f = ι (Complex.I * p μ) * f) :
    QEDGauge.dirac δ ι (ι (Complex.I * e)) (potential ι a h) (mode ι u f) + ι m • mode ι u f =
      ι Complex.I • (mode ι (dirac m p *ᵥ u) f -
        ι e • mode ι (perturb m q a (incoming p u) (p+q)) (h * f)) := by
  have hshift : perturb m q a (incoming p u) (p+q) = Soft.slash Soft.gam a *ᵥ u := by
    change insertion m (p+q-q) a *ᵥ incoming p u (p+q-q) = _
    rw [add_sub_cancel_right, vertex, incoming, if_pos rfl]
  rw [hshift]
  exact on_mode δ ι hι e m p a u f h hf

/-- No special prescription for the free inverse at a pole is used by
this calculation. Only the two off-shell intermediate modes are read. -/
theorem ordered (m : ℝ) (G : Operator) (hG : Green m G) (p q r a b : Four) (u : Spinor)
    (h : Soft.dot (p + q) (p + q) + m^2 ≠ 0) :
    (perturb m r b * G * perturb m q a) (incoming p u) (p + q + r) =
      (Soft.slash Soft.gam b * electron m (p+q) * Soft.slash Soft.gam a) *ᵥ u := by
  change insertion m (p + q + r - r) b *ᵥ
    G (perturb m q a (incoming p u)) (p + q + r - r) = _
  rw [add_sub_cancel_right, fixed hG _ h]
  change insertion m (p + q) b *ᵥ (electron m (p + q) *ᵥ
    (insertion m (p + q - q) a *ᵥ incoming p u (p + q - q))) = _
  rw [add_sub_cancel_right, vertex, vertex,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, incoming, if_pos rfl]

theorem tree_of_dyson (T : Operator → PowerSeries Operator) (m : ℝ)
    (G : Operator) (hG : Green m G) (hT : ∀ V, Dyson V G (T V)) (p k k' : Four) (u v : Spinor)
    (hs : Soft.dot (p + k) (p + k) + m^2 ≠ 0)
    (ht : Soft.dot (p - k') (p - k') + m^2 ≠ 0) :
    PhysicalInputs.TreeCompton (read T m p k k' u v) m p k k' u v := by
  intro a b
  have h₁ := ordered m G hG p k (-k') a b u hs
  have h₂ := ordered m G hG p (-k') k b a u ht
  rw [← sub_eq_add_neg] at h₁
  rw [← sub_eq_add_neg, show p - k' + k = p + k - k' by abel] at h₂
  rw [read, orderings T G hT, LinearMap.add_apply, Pi.add_apply, h₁, h₂,
    compton, diagrams, sandwich, add_mulVec]

/-- The amplitude is computed from the power series, independently of
the diagram formula. The coupling squared and common phase are stripped. -/
def amplitude (m : ℝ) (p k k' : Four) (u v : Spinor) :=
  read (fun V => series V (free m)) m p k k' u v

theorem tree_compton (m : ℝ) (p k k' : Four) (u v : Spinor)
    (hs : Soft.dot (p + k) (p + k) + m^2 ≠ 0)
    (ht : Soft.dot (p - k') (p - k') + m^2 ≠ 0) :
    PhysicalInputs.TreeCompton (amplitude m p k k' u v) m p k k' u v :=
  tree_of_dyson _ m (free m) (solves m) (fun V => solution V _) p k k' u v hs ht

theorem gauge (m : ℝ) (p p' k k' a b : Four) (u v : Spinor) (hP : p + k = p' + k')
    (hu : dirac m p *ᵥ u = 0) (hv : v ᵥ* dirac m p' = 0)
    (hs : Soft.dot (p + k) (p + k) + m^2 ≠ 0)
    (ht : Soft.dot (p - k') (p - k') + m^2 ≠ 0) (c d : ℝ) :
    amplitude m p k k' u v (a + c • k) (b + d • k') = amplitude m p k k' u v a b :=
  PhysicalInputs.gauge_of_tree _ m p p' k k' a b u v
    (tree_compton m p k k' u v hs ht) hP hu hv hs ht c d

/-- Nonzero check with a resting electron and forward scattering. -/
theorem rest (m ω : ℝ) (hm : m ≠ 0) (hw : ω ≠ 0) :
    amplitude m ![m, 0, 0, 0] ![ω, 0, 0, ω] ![ω, 0, 0, ω] restIn restOut
      ![0, 1, 0, 0] ![0, 1, 0, 0] = 2 * Complex.I / m ∧
      2 * Complex.I / (m : ℂ) ≠ 0 := by
  let p : Four := ![m, 0, 0, 0]
  let k : Four := ![ω, 0, 0, ω]
  have hp : Soft.dot p p = -m^2 := by simp [p, QED.dot_expand, sq]
  have hk : Soft.dot k k = 0 := by simp [k, QED.dot_expand]
  have hn : Soft.dot p k ≠ 0 := by simp [p, k, QED.dot_expand, hm, hw]
  obtain ⟨hs, hu⟩ := compton_poles m p k k hp hk hk
  have ht := tree_compton m p k k restIn restOut
    (by rw [hs]; exact mul_ne_zero two_ne_zero hn)
    (by rw [hu]; exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hn))
  exact ⟨(ht _ _).trans (forward_rest m ω hm hw).1, (forward_rest m ω hm hw).2⟩

end
end FromAxioms.ComptonResponse
