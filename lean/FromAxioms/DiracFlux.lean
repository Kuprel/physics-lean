import FromAxioms.DiracFrame

/-!
# Lorentz invariance of the conserved Dirac flux

Use the same three parameters for the original and transformed embeddings.
On t = g(x) the future normal (1, ∇g) already contains the proper area
factor √(1 − ‖dg‖²). Its contraction with the current gives the graph
integrand. The lift and the transformed field are independent of the graph.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

def areaNormal (g : X → ℝ) (x : X) : Event :=
  (1,(InnerProductSpace.toDual ℝ X).symm (fderiv ℝ g x))

def properArea (g : X → ℝ) (x : X) := Real.sqrt (1 - ‖fderiv ℝ g x‖^2)
def futureUnit (g : X → ℝ) (x : X) := (properArea g x)⁻¹ • areaNormal g x

theorem normal_pair (g : X → ℝ) (x : X) (p : Event) :
    mink (areaNormal g x) p = fderiv ℝ g x p.2 - p.1 := by
  simp only [mink,areaNormal,InnerProductSpace.toDual_symm_apply,one_mul]

theorem normal_sq (g : X → ℝ) (x : X) :
    mink (areaNormal g x) (areaNormal g x) = ‖fderiv ℝ g x‖^2 - 1 := by
  simp [mink,areaNormal]

theorem area_pos {g : X → ℝ} (hs : Spacelike g) (x : X) : 0 < properArea g x := by
  apply Real.sqrt_pos.mpr
  nlinarith [hs x,norm_nonneg (fderiv ℝ g x)]

theorem normal_properties {g : X → ℝ} (hs : Spacelike g) (x : X) :
    0 < (futureUnit g x).1 ∧
    mink (futureUnit g x) (futureUnit g x) = -1 ∧
    (∀ v : X, mink (futureUnit g x) (fderiv ℝ g x v,v) = 0) ∧
    properArea g x • futureUnit g x = areaNormal g x := by
  have hp := area_pos hs x
  have he : (properArea g x)^2 = 1 - ‖fderiv ℝ g x‖^2 :=
    Real.sq_sqrt (by nlinarith [hs x,norm_nonneg (fderiv ℝ g x)])
  unfold futureUnit
  refine ⟨?_,?_,fun v => ?_,smul_inv_smul₀ hp.ne' _⟩
  · simpa [areaNormal] using inv_pos.mpr hp
  · rw [mink_scale,mink_scale',normal_sq,← mul_assoc,← mul_inv,← sq]
    rw [show ‖fderiv ℝ g x‖^2 - 1 = -(properArea g x)^2 by linarith]
    field_simp
  · rw [mink_scale,normal_pair]
    simp

def frameField (L : Event ≃ₗ[ℝ] Event) (U : S ≃ₗ[ℂ] S) (ψ : Field) : Field :=
  fun p => U (ψ (L.symm p))

/-- Parameters x label the same physical points before and after the frame change. -/
def fluxDensity (φ : Field) (z n : X → Event) (w : X → ℝ) (x : X) :=
  -w x * mink (n x) (current (φ (z x)))

def observed (L : Event ≃ₗ[ℝ] Event) (U : S ≃ₗ[ℂ] S) (ψ : Field) (g : X → ℝ) :=
  fluxDensity (frameField L U ψ) (fun x => L (g x,x)) (fun x => L (futureUnit g x)) (properArea g)

theorem flux_covariance {L : Event ≃ₗ[ℝ] Event} (hl : Preserves L)
    {U : S ≃ₗ[ℂ] S} (hu : ∀ v, current (U v) = L (current v))
    (ψ : Field) {g : X → ℝ} (hs : Spacelike g) :
    observed L U ψ g = surface ψ g 1 := by
  funext x
  rw [observed,fluxDensity,frameField,L.symm_apply_apply,hu,hl _ _,neg_mul,
    ← mink_scale,(normal_properties hs x).2.2.2,normal_pair,surface_eq]
  simp only [current,neg_sub]


def tangent (g : X → ℝ) (x : X) (i : Fin 3) : Event := (fderiv ℝ g x (basis i),basis i)

def induced (L : Event → Event) (g : X → ℝ) (x : X) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => mink (L (tangent g x i)) (L (tangent g x j))

theorem induced_det {L : Event → Event} (hl : Preserves L) (g : X → ℝ) (x : X) :
    (induced L g x).det = 1 - ‖fderiv ℝ g x‖^2 := by
  let y := (areaNormal g x).2
  have hy : ‖y‖ = ‖fderiv ℝ g x‖ := by simp [y,areaNormal]
  have hi (i) : fderiv ℝ g x (basis i) = y i := by
    have he := normal_pair g x (spaceAxis i)
    rw [space_coord] at he
    simpa [spaceAxis,y] using he.symm
  rw [← hy,EuclideanSpace.norm_sq_eq,Matrix.det_fin_three]
  have hE (i j) : induced L g x i j = ⟪basis i,basis j⟫_ℝ - y i * y j := by
    rw [induced,Matrix.of_apply,hl _ _]
    simp only [mink,tangent,hi]
  simp only [hE]
  simp [Fin.sum_univ_three,basis,EuclideanSpace.inner_single_right]
  ring

theorem proper_area_invariant {L : Event → Event} (hl : Preserves L) (g : X → ℝ) (x : X) :
    Real.sqrt (induced L g x).det = properArea g x := by rw [induced_det hl]; rfl


theorem future_time {L : Event ≃ₗ[ℝ] Event} (hl : Preserves L)
    (hf : 0 < (L timeAxis).1) {n : Event} (hn : mink n n = -1) (ht : 0 < n.1) :
    0 < (L n).1 := by
  let u := L.symm timeAxis
  have hu : L u = timeAxis := L.apply_symm_apply _
  have he := hl u u
  rw [hu] at he
  have hs : mink u u = -1 := by rw [← he,time_coord]; rfl
  have hu0 : 0 < u.1 := by
    have heq := hl u timeAxis
    rw [hu,mink_comm,time_coord,time_coord,neg_inj] at heq
    exact heq ▸ hf
  have small (v : Event) (hv : mink v v = -1) (htv : 0 < v.1) : ‖v.2‖ < v.1 := by
    rw [mink,real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v.2]
  have hlt : mink n u < 0 := by
    apply sub_neg.mpr
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_lt
      (mul_lt_mul_of_nonneg_of_pos (small n hn ht) (small u hs hu0).le (norm_nonneg _) hu0)
  rw [← hl n u,hu,time_coord] at hlt
  exact neg_neg_iff_pos.mp hlt

theorem transformed_normal {L : Event ≃ₗ[ℝ] Event} (hl : Preserves L)
    (hf : 0 < (L timeAxis).1) {g : X → ℝ} (hs : Spacelike g) (x : X) :
    0 < (L (futureUnit g x)).1 ∧
    mink (L (futureUnit g x)) (L (futureUnit g x)) = -1 ∧
    ∀ i, mink (L (futureUnit g x)) (L (tangent g x i)) = 0 := by
  obtain ⟨ht,hn,ho,_⟩ := normal_properties hs x
  exact ⟨future_time hl hf hn ht,(hl _ _).trans hn,
    fun i => (hl _ _).trans (ho (basis i))⟩

/-- One frame lift works simultaneously for all localized classical solutions
and all pairs of spacelike Cauchy graphs. -/
theorem lorentz_flux (L : Event ≃ₗ[ℝ] Event) (hl : Preserves L) (hf : 0 < (L timeAxis).1) :
    ∃ U : S ≃ₗ[ℂ] S, (∀ v, current (U v) = L (current v)) ∧
      ∀ {m : ℝ} {ψ : Field}, Solution m ψ → HasCompactSupport (fun x => ψ (0,x)) →
      ∀ {f g : X → ℝ}, CauchyGraph f → CauchyGraph g →
        Integrable (observed L U ψ g) ∧ (∫ x, observed L U ψ g x) = flux ψ f ∧
        flux ψ f = ∫ x, ‖ψ (0,x)‖^2 := by
  obtain ⟨U,hu⟩ := frame_equiv L hl hf
  refine ⟨U,hu,?_⟩
  intro m ψ h hi f g ha hb
  rw [flux_covariance hl hu ψ hb.slope]
  exact ⟨(h.total_flux hi hb).1,h.surface_independence hi hb ha,(h.total_flux hi ha).2⟩


end
end FromAxioms.DiracHamiltonian
