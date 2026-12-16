import FromAxioms.StaticEinstein

/-!
# Equal and opposite forces

Translation invariance equates moving the second position to moving
the first by the opposite displacement. Differentiating this identity
requires only a first derivative in one position. No radial symmetry
or inverse-square law is needed.
-/
namespace FromAxioms.PairForces
noncomputable section
open QEDCoulomb StaticEinstein Real
open scoped RealInnerProductSpace

def Invariant (U : Space → Space → ℝ) :=
  ∀ x y z, U (x + z) (y + z) = U x y

def left (U : Space → Space → ℝ) (x y : Space) := -gradient (fun z => U z y) x
def right (U : Space → Space → ℝ) (x y : Space) := -gradient (U x) y

theorem opposite {U : Space → Space → ℝ} (hi : Invariant U) (x y : Space)
    (hd : DifferentiableAt ℝ (fun z => U z y) x) :
    right U x y = -left U x y := by
  let f := fun z => U z y
  let g := fun z => x+y-z
  have he : U x = f ∘ g := by
    funext z
    have h := hi x z (y-z)
    rw [show z + (y-z) = y by abel, ← add_sub_assoc] at h
    exact h.symm
  have hx : g y = x := add_sub_cancel_right _ _
  have h1 : HasGradientAt f (gradient f x) (g y) := by rw [hx]; exact hd.hasGradientAt
  have h2 := h1.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub (x+y))
  have h3 : HasGradientAt (U x) (-gradient f x) y := by
    rw [he, hasGradientAt_iff_hasFDerivAt]
    apply h2.congr_fderiv
    ext v
    simp
  exact congrArg Neg.neg h3.gradient

def energy (V : Space → ℝ) (x y : Space) := V (x-y)

theorem invariant (V : Space → ℝ) : Invariant (energy V) :=
  fun x y z => by simp [energy]

theorem pair {V : Space → ℝ} {x y F : Space} (h : HasGradientAt V F (x-y)) :
    left (energy V) x y = -F ∧ right (energy V) x y = F := by
  have e : HasGradientAt (fun z => energy V z y) F x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  rw [opposite (invariant V) x y e.differentiableAt]
  simp [left, e.gradient]

theorem gravity (G M : ℝ) (x : Space) (hx : x ≠ 0) :
    HasGradientAt (phi G M) ((G*M / ‖x‖^3) • x) x := by
  have he : phi G M = QEDCoulomb.potential (-(4*π*G)) M 1 := by
    funext z
    rw [StaticEinstein.potential, QEDCoulomb.potential, div_eq_mul_inv, div_eq_mul_inv]
    field_simp
  rw [he]
  convert potential_gradient (-(4*π*G)) M 1 x hx using 2
  field_simp

theorem newton_pair (G m M : ℝ) {x y : Space} (h : x ≠ y) :
    let F := (G*m*M/‖x-y‖^2) • (‖x-y‖⁻¹ • (x-y))
    left (energy (phi G (m*M))) x y = -F ∧ right (energy (phi G (m*M))) x y = F := by
  have he : (G*m*M/‖x-y‖^2) • (‖x-y‖⁻¹ • (x-y)) = (G*(m*M)/‖x-y‖^3) • (x-y) := by
    rw [smul_smul]
    congr 1
    ring
  rw [he]
  exact pair (gravity G (m*M) _ (sub_ne_zero.mpr h))

theorem opposite_signs {G M q r ε : ℝ} (hg : 0 < G) (hm : 0 < M) (he : 0 < q*r)
    (hp : 0 < ε) {x : Space} (hx : x ≠ 0) :
    ⟪-gradient (phi G M) x, x⟫ < 0 ∧ 0 < ⟪-gradient (QEDCoulomb.potential q r ε) x, x⟫ := by
  refine ⟨?_, (force_sign q r ε hp x hx).1.mpr he⟩
  rw [(gravity G M x hx).gradient, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact neg_neg_of_pos (by positivity)

end
end FromAxioms.PairForces
