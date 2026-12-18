import math.OpticalStress

/-!
# Positive intensity on a regular Lorentzian chart
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics

open scoped ContDiff

variable {n : ℕ}

/-- Positive time signature. The orthogonal complement of a timelike
covector is negative definite. -/
def Lorentz (Q : Form n ℝ) :=
  ∃ t : Fin n → ℝ, 0 < pair Q t t ∧
    ∀ w, w ≠ 0 → pair Q t w = 0 → pair Q w w < 0

theorem positive {Q : Form n ℝ} {k a : Fin n → ℝ} (hq : Lorentz Q)
    (hs : Qᵀ = Q) (hk : pair Q k k = 0) (ha : pair Q k a = 0) (hf : wedge k a ≠ 0) :
    0 < intensity Q a := by
  obtain ⟨t,_,ht⟩ := hq
  have kn : k ≠ 0 := by
    rintro rfl
    exact hf (by ext i j; simp [wedge_apply])
  have d : pair Q t k ≠ 0 := fun e => (ht k kn e).ne hk
  let v := -(pair Q t a) / pair Q t k
  have e : pair Q t (a + v • k) = 0 := by
    rw [pair_add,pair_scale]
    unfold v
    field_simp
    ring
  have b : a + v • k ≠ 0 := by
    intro l
    apply hf
    rw [← gauge_wedge k a v,l]
    ext i j
    simp [wedge_apply]
  rw [← gauge_intensity Q hs hk ha v,intensity]
  exact neg_pos.mpr (ht _ b e)

abbrev Pt (n : ℕ) := Fin n → ℝ
abbrev SmoothForm (n : ℕ) := Form n (SmoothFn n)
abbrev Co (n : ℕ) := Fin n → SmoothFn n

def sample (x : Pt n) : SmoothFn n →ₐ[ℝ] ℝ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

theorem local_unit {u : SmoothFn n} (h : ∀ x, sample x u ≠ 0) : IsUnit u := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨u.val⁻¹,(smooth_contDiff _).inv h⟩,?_⟩
  apply Subtype.ext
  funext x
  exact mul_inv_cancel₀ (h x)

theorem inverse_amplitude {u : SmoothFn n} (h : ∀ x, 0 < sample x u) :
    ∃ R : SmoothFn n, R * R * u = 1 := by
  have hh : ∀ x, u.val x ≠ 0 := fun x => (h x).ne'
  refine ⟨⟨fun x => (Real.sqrt (u.val x))⁻¹,((smooth_contDiff u).sqrt hh).inv
    (fun x => (Real.sqrt_pos.mpr (h x)).ne')⟩,?_⟩
  apply Subtype.ext
  funext x
  change (Real.sqrt (u.val x))⁻¹ * (Real.sqrt (u.val x))⁻¹ * u.val x = 1
  rw [← mul_inv,Real.mul_self_sqrt (show 0 ≤ u.val x from (h x).le),inv_mul_cancel₀ (hh x)]


variable {g q F H : SmoothForm n} {Γ : Fin n → SmoothForm n}

theorem regular_wave (hf : ∀ x, F.map (sample x) ≠ 0) : RegularWave F := by
  intro z h
  apply Subtype.ext
  funext x
  change sample x z = 0
  by_contra e
  apply hf x
  ext i j
  have l := congrArg (sample x) (h i j)
  rw [map_mul,map_zero] at l
  exact (mul_eq_zero.mp l).resolve_left e

theorem sample_pair (x : Pt n) (k a : Co n) :
    sample x (pair q k a) = pair (q.map (sample x)) (sample x ∘ k) (sample x ∘ a) := by
  simp only [pair,map_sum,map_mul,Matrix.map_apply,Function.comp_apply]

theorem sample_wedge (x : Pt n) (k a : Co n) :
    (wedge k a).map (sample x) = wedge (sample x ∘ k) (sample x ∘ a) := by
  ext i j
  simp only [Matrix.map_apply,wedge_apply,map_sub,map_mul,Function.comp_apply]

theorem smooth_positive {k a : Co n} (hq : ∀ x, Lorentz (q.map (sample x)))
    (hs : qᵀ = q) (hk : pair q k k = 0) (ha : pair q k a = 0)
    (hf : ∀ x, (wedge k a).map (sample x) ≠ 0) (x) :
    0 < sample x (intensity q a) := by
  rw [intensity,map_neg,sample_pair,← intensity]
  apply positive (hq x)
  · exact congrArg (fun M : SmoothForm n => M.map (sample x)) hs
  · rw [← sample_pair,hk,map_zero]
  · rw [← sample_pair,ha,map_zero]
  rw [← sample_wedge]
  exact hf x

theorem smooth_optics (ht : TorsionFree Γ) (hg : gᵀ = g) (hi : g * q = 1)
    (hc : Compatible (smoothD n) Γ g) (hq : ∀ x, Lorentz (q.map (sample x)))
    (S : SmoothFn n) {r : Fin n} (hr : ∀ x, sample x (grad (smoothD n) S r) ≠ 0)
    (hf : ∀ x, F.map (sample x) ≠ 0) (h : Principal q (grad (smoothD n) S) F)
    (l : Next (smoothD n) Γ q (grad (smoothD n) S) F H) :
    let k := grad (smoothD n) S
    pair q k k = 0 ∧ (∀ d, along (smoothD n) Γ q k k d = 0) ∧
    ∃ a R, F = wedge k a ∧ (∀ x, 0 < sample x (intensity q a)) ∧
      covDiv (smoothD n) Γ q (intensity q a • k) = 0 ∧
      R * R * intensity q a = 1 ∧ pair q k (R • a) = 0 ∧
      pair q (R • a) (R • a) = -1 ∧
      ∀ v : SmoothFn n, ParallelMod (smoothD n) Γ q k (R • a + v • k) := by
  obtain ⟨hk,ray,⟨a,ha⟩,t⟩ := geometric_optics (smoothD n) Γ g q
    (smoothD_commuting n) ht hg hi hc S (local_unit hr) (regular_wave hf) h l
  obtain ⟨tr,_,_,_,law,pol⟩ := t a ha
  have hp := smooth_positive hq (inverse_symm g q hg hi) hk tr (ha ▸ hf)
  obtain ⟨R,hR⟩ := inverse_amplitude hp
  exact ⟨hk,ray,a,R,ha,hp,law,hR,pol R hR⟩


end
end Theory.FieldOptics
