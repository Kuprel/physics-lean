import math.Universal
import math.Capacity

/-!
# Affine symmetries of density matrices preserve overlaps

We allow any finite set of indices. A real-linear map need only map the set
of densities onto itself. On its span it is then injective. The pure states
are exactly the extreme points. The identity is fixed because it dominates
every density and has the least possible trace among such upper bounds.
Consequently a complete family of orthogonal pure states is taken to
another such family. Spectral expansion and polarization give the overlap
identity on all Hermitian matrices. On the trace-one slice an affine map
agrees with a linear map obtained by multiplying its constant by the trace.
-/

namespace Theory.StateAutomorphisms

open Matrix Set Universal
open scoped ComplexOrder MatrixOrder
noncomputable section

/-- Normalized complex states, with the index type left arbitrary. -/
def densities (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

theorem ketbra_mem {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ketbra v v ∈ densities ι :=
  ⟨ketbra_posSemidef _, (ketbra_trace _ _).trans hv⟩

theorem convex_densities : Convex ℝ (densities ι) := by
  rintro x ⟨hx, hxt⟩ y ⟨hy, hyt⟩ a b ha hb hab
  refine ⟨(hx.smul ha).add (hy.smul hb), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hxt, hyt, ← add_smul, hab, one_smul]

theorem trace_ketbra (A : M) (v : ι → ℂ) :
    (A * ketbra v v).trace = star v ⬝ᵥ (A *ᵥ v) := by
  rw [ketbra, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

variable [DecidableEq ι]

theorem complement_pure {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (1 - ketbra v v).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - ketbra v v)
  rw [conjTranspose_sub, conjTranspose_one, ketbra_conjTranspose,
    sub_mul, one_mul, mul_sub, mul_one, ketbra_mul_ketbra, hv, one_smul,
    sub_self, sub_zero] at h
  exact h

theorem complement_density {ρ : M} (h : ρ ∈ densities ι) : (1 - ρ).PosSemidef := by
  obtain ⟨p, v, hp, hs, hv, he⟩ := mixture_of_pure_states ρ h.1 h.2
  have hc : (∑ i, p i • (1 - ketbra (v i) (v i))).PosSemidef :=
    posSemidef_sum _ fun i _ => (complement_pure (hv i)).smul (hp i)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul] at hc
  simp only [Complex.coe_smul] at he
  rwa [← he] at hc

/-- The test for a pure state has just one state on which it is certain. -/
theorem eq_of_overlap_one {ρ : M} (h : ρ ∈ densities ι) {v : ι → ℂ}
    (hv : star v ⬝ᵥ v = 1) (ht : (ρ * ketbra v v).trace = 1) : ρ = ketbra v v := by
  have h₁ := Capacity.mul_eq_zero_of_trace_mul_eq_zero ρ (1 - ketbra v v)
    h.1 (complement_pure hv) (by rw [mul_sub, mul_one, trace_sub, h.2, ht, sub_self])
  rw [sub_mul, one_mul, sub_eq_zero] at h₁
  have h₂ := Capacity.mul_eq_zero_of_trace_mul_eq_zero (1 - ρ) (ketbra v v)
    (complement_density h) (ketbra_posSemidef _)
    (by rw [sub_mul, one_mul, trace_sub, ketbra_trace, hv, ht, sub_self])
  rw [mul_sub, mul_one, sub_eq_zero] at h₂
  exact h₁.trans h₂.symm

theorem extremePoints_densities :
    (densities ι).extremePoints ℝ =
      {ρ | ∃ v : ι → ℂ, star v ⬝ᵥ v = 1 ∧ ρ = ketbra v v} := by
  ext ρ
  constructor
  · intro hx
    obtain ⟨p, v, hp, hs, hv, he⟩ := mixture_of_pure_states ρ hx.1.1 hx.1.2
    let T := range fun i => ketbra (v i) (v i)
    have hT : T ⊆ densities ι := by
      rintro _ ⟨i, rfl⟩
      exact ketbra_mem (hv i)
    have hin : ρ ∈ convexHull ℝ T := by
      simp only [Complex.coe_smul] at he
      rw [he]
      exact (convex_convexHull ℝ T).sum_mem (fun i _ => hp i) hs
        (fun i _ => subset_convexHull ℝ T ⟨i, rfl⟩)
    have hext : ρ ∈ (convexHull ℝ T).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_min hT convex_densities) ⟨hin, hx⟩
    obtain ⟨i, hi⟩ := extremePoints_convexHull_subset hext
    exact ⟨v i, hv i, hi.symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine mem_extremePoints.mpr ⟨ketbra_mem hv, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
    have h := congrArg (fun z : M => (z * ketbra v v).trace.re) he
    simp only [add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.real_smul,
      Complex.add_re, Complex.re_ofReal_mul, ketbra_mul_ketbra, hv, one_smul,
      ketbra_trace, Complex.one_re] at h
    obtain ⟨-, hx', hxi⟩ := Capacity.born_probability_valid _ _ hx.1 hx.2
      (ketbra_posSemidef _) (complement_pure hv)
    obtain ⟨-, hy', hyi⟩ := Capacity.born_probability_valid _ _ hy.1 hy.2
      (ketbra_posSemidef _) (complement_pure hv)
    exact ⟨eq_of_overlap_one hx hv (Complex.ext (by rw [Complex.one_re]; nlinarith) hxi),
      eq_of_overlap_one hy hv (Complex.ext (by rw [Complex.one_re]; nlinarith) hyi)⟩

variable {Φ : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem auto_mem (hΦ : ⇑Φ '' densities ι = densities ι) {ρ : M}
    (hρ : ρ ∈ densities ι) : Φ ρ ∈ densities ι :=
  hΦ ▸ (show Φ ρ ∈ ⇑Φ '' densities ι from ⟨ρ, hρ, rfl⟩)

omit [DecidableEq ι] in
theorem auto_injOn (hΦ : ⇑Φ '' densities ι = densities ι) :
    InjOn Φ (densities ι) := by
  let S := Submodule.span ℝ (densities ι)
  have hS : S.map Φ = S := by unfold S; rw [Submodule.map_span, hΦ]
  let f : S →ₗ[ℝ] S := Φ.restrict (fun x hx => hS ▸
    (show Φ x ∈ S.map Φ from ⟨x, hx, rfl⟩))
  have hi : Function.Injective f := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    have hy : y.val ∈ S.map Φ := by rw [hS]; exact y.property
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  intro x hx y hy he
  exact congrArg Subtype.val (hi (a₁ := ⟨x, Submodule.subset_span hx⟩)
    (a₂ := ⟨y, Submodule.subset_span hy⟩) (Subtype.ext he))

theorem auto_maps_pure (hΦ : ⇑Φ '' densities ι = densities ι)
    (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ w : ι → ℂ, star w ⬝ᵥ w = 1 ∧ Φ (ketbra v v) = ketbra w w := by
  have hm := ketbra_mem hv
  have hp : ketbra v v ∈ (densities ι).extremePoints ℝ := by
    rw [extremePoints_densities]
    exact ⟨v, hv, rfl⟩
  suffices Φ (ketbra v v) ∈ (densities ι).extremePoints ℝ by
    rwa [extremePoints_densities] at this
  refine mem_extremePoints.mpr ⟨auto_mem hΦ hm, fun x hx y hy hxy => ?_⟩
  obtain ⟨X, hX, rfl⟩ := (show x ∈ ⇑Φ '' densities ι by rwa [hΦ])
  obtain ⟨Y, hY, rfl⟩ := (show y ∈ ⇑Φ '' densities ι by rwa [hΦ])
  obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
  have he' := auto_injOn hΦ (convex_densities hX hY ha.le hb.le hab) hm
    (by rw [map_add, map_smul, map_smul, he])
  obtain ⟨hx', hy'⟩ := (mem_extremePoints.mp hp).2 X hX Y hY ⟨a,b,ha,hb,hab,he'⟩
  exact ⟨congrArg Φ hx', congrArg Φ hy'⟩


/-- A square family of columns is orthonormal exactly when its projectors sum to one. -/
theorem ortho_iff_sum (v : ι → ι → ℂ) :
    (∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ↔
    ∑ i, ketbra (v i) (v i) = 1 := by
  let U : M := Matrix.of fun i j => v j i
  have left : Uᴴ * U = 1 ↔ ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    rw [← Matrix.ext_iff]
    simp [U, Matrix.mul_apply, Matrix.one_apply, dotProduct]
  have right : U * Uᴴ = ∑ i, ketbra (v i) (v i) := by
    ext i j
    simp [U, Matrix.mul_apply, Matrix.sum_apply, ketbra_apply]
  rw [← left, ← right, mul_eq_one_comm]

/-- Expand a Hermitian matrix in an orthonormal basis, with real coefficients. -/
theorem spectral {A : M} (hA : A.IsHermitian) :
    ∃ (v : ι → ι → ℂ) (p : ι → ℝ),
      (∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ∧
      A = ∑ i, p i • ketbra (v i) (v i) := by
  let U : M := hA.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  refine ⟨fun k i => U i k, hA.eigenvalues, ?_, ?_⟩
  · intro i j
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using congrArg (fun B : M => B i j) hU
  · have he : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA.spectral_theorem
    ext i j
    conv_lhs => rw [he]
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_diagonal, Function.comp_apply, Matrix.smul_apply, ketbra_apply,
      conjTranspose_apply, Complex.real_smul, RCLike.ofReal_eq_complex_ofReal]
    ring

theorem spectral_mul (v : ι → ι → ℂ) (p : ι → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) (k : ι) :
    (∑ i, p i • ketbra (v i) (v i)) * ketbra (v k) (v k) =
      p k • ketbra (v k) (v k) := by
  rw [Finset.sum_mul, Finset.sum_eq_single k]
  · rw [Matrix.smul_mul, ketbra_mul_ketbra, hv, ite_eq_left rfl, one_smul]
  · intro i _ hi
    rw [Matrix.smul_mul, ketbra_mul_ketbra, hv, ite_eq_right hi, zero_smul, smul_zero]
  · simp

/-- Pure states detect positivity of a Hermitian matrix. -/
theorem positive_of_pure {A : M} (hA : A.IsHermitian)
    (h : ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 → 0 ≤ (A * ketbra v v).trace.re) :
    A.PosSemidef := by
  obtain ⟨v, p, hv, he⟩ := spectral hA
  rw [he]
  refine posSemidef_sum _ fun i _ => (ketbra_posSemidef _).smul ?_
  have hi := h (v i) (by rw [hv, ite_eq_left rfl])
  rwa [he, spectral_mul v p hv, trace_smul, ketbra_trace, hv, ite_eq_left rfl,
    Complex.real_smul, mul_one, Complex.ofReal_re] at hi


/-- The order of two observables is exactly the order of their readings
on normalized pure states. -/
theorem le_iff_pure {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    A ≤ B ↔ ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 →
      (A * ketbra v v).trace.re ≤ (B * ketbra v v).trace.re := by
  rw [Matrix.le_iff]
  constructor
  · intro h v _
    have h' := (Capacity.trace_mul_posSemidef_nonneg _ _ h (ketbra_posSemidef v)).1
    rwa [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at h'
  · intro h
    apply positive_of_pure (hb.sub ha)
    intro v hv
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg]
    exact h v hv

/-- Pure-state expectations determine a Hermitian matrix uniquely. -/
theorem eq_iff_pure {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    A = B ↔ ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 →
      (A * ketbra v v).trace.re = (B * ketbra v v).trace.re := by
  refine ⟨fun h _ _ => by rw [h], fun h => le_antisymm ?_ ?_⟩
  · exact (le_iff_pure ha hb).mpr fun v hv => (h v hv).le
  · exact (le_iff_pure hb ha).mpr fun v hv => (h v hv).ge

omit [DecidableEq ι] in
theorem auto_positive (hΦ : ⇑Φ '' densities ι = densities ι) {A : M} (hA : A.PosSemidef) :
    (Φ A).PosSemidef ∧ (Φ A).trace = A.trace := by
  by_cases hz : A = 0
  · rw [hz, map_zero]
    exact ⟨PosSemidef.zero, rfl⟩
  have hp := Complex.pos_iff.mp
    (lt_of_le_of_ne hA.trace_nonneg (Ne.symm (mt hA.trace_eq_zero_iff.mp hz)))
  let t := A.trace.re
  have ht : 0 < t := hp.1
  have he : A.trace = (t : ℂ) := Complex.ext rfl (by simpa using hp.2.symm)
  have hm : t⁻¹ • A ∈ densities ι := by
    refine ⟨hA.smul (inv_nonneg.mpr ht.le), ?_⟩
    rw [trace_smul, Complex.real_smul, he, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht.ne', Complex.ofReal_one]
  have h := auto_mem hΦ hm
  have hc : Φ A = t • Φ (t⁻¹ • A) := by rw [map_smul, smul_inv_smul₀ ht.ne']
  rw [hc, trace_smul, h.2, Complex.real_smul, mul_one, he]
  exact ⟨h.1.smul ht.le, rfl⟩

/-- The identity dominates every density. Its image does too, with the same trace. -/
theorem auto_one (hΦ : ⇑Φ '' densities ι = densities ι) : Φ 1 = 1 := by
  obtain ⟨hpos, ht⟩ := auto_positive hΦ PosSemidef.one
  apply sub_eq_zero.mp
  suffices (Φ 1 - 1).PosSemidef by
    exact this.trace_eq_zero_iff.mp (by rw [trace_sub, ht, sub_self])
  apply positive_of_pure (hpos.isHermitian.sub PosSemidef.one.isHermitian)
  intro v hv
  obtain ⟨ρ, hρ, h⟩ := (show ketbra v v ∈ ⇑Φ '' densities ι by rw [hΦ]; exact ketbra_mem hv)
  have hp := (auto_positive hΦ (complement_density hρ)).1
  rw [map_sub, h] at hp
  have hn := (Capacity.trace_mul_posSemidef_nonneg _ _ hp (ketbra_posSemidef v)).1
  rw [sub_mul, one_mul]
  rwa [sub_mul, ketbra_mul_ketbra, hv, one_smul] at hn

/-- The images of the basis projectors again give an orthonormal basis. -/
theorem auto_basis (hΦ : ⇑Φ '' densities ι = densities ι) (v : ι → ι → ℂ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    ∃ w : ι → ι → ℂ, (∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0) ∧
      ∀ i, Φ (ketbra (v i) (v i)) = ketbra (w i) (w i) := by
  choose w _ hw using fun i => auto_maps_pure hΦ (v i) (by rw [hv, ite_eq_left rfl])
  refine ⟨w, (ortho_iff_sum w).mpr ?_, hw⟩
  simp only [← hw, ← map_sum, (ortho_iff_sum v).mp hv, auto_one hΦ]

theorem spectral_square (v : ι → ι → ℂ) (p : ι → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    (∑ i, p i • ketbra (v i) (v i)) * (∑ i, p i • ketbra (v i) (v i)) =
      ∑ i, (p i * p i) • ketbra (v i) (v i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, spectral_mul v p hv, smul_smul]

theorem auto_square (hΦ : ⇑Φ '' densities ι = densities ι) {A : M} (hA : A.IsHermitian) :
    Φ (A * A) = Φ A * Φ A := by
  obtain ⟨v, p, hv, he⟩ := spectral hA
  obtain ⟨w, hw, hf⟩ := auto_basis hΦ v hv
  rw [he, spectral_square v p hv]
  simp only [map_sum, map_smul, hf, spectral_square w p hw]

theorem auto_purity (hΦ : ⇑Φ '' densities ι = densities ι) {A : M} (hA : A.IsHermitian) :
    (Φ A * Φ A).trace = (A * A).trace := by
  rw [← auto_square hΦ hA]
  exact (auto_positive hΦ (by simpa only [hA.eq] using
    posSemidef_conjTranspose_mul_self A)).2

/-- Polarize the square identity. This holds on the entire Hermitian span. -/
theorem auto_overlap_hermitian (hΦ : ⇑Φ '' densities ι = densities ι)
    {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Φ A * Φ B).trace = (A * B).trace := by
  have h := auto_purity hΦ (hA.add hB)
  simp only [map_add, add_mul, mul_add, trace_add, auto_purity hΦ hA,
    auto_purity hΦ hB, trace_mul_comm (Φ B) (Φ A), trace_mul_comm B A] at h
  linear_combination (norm := ring) h / 2

theorem auto_keeps_overlap (hΦ : ⇑Φ '' densities ι = densities ι) :
    ∀ ρ ∈ densities ι, ∀ σ ∈ densities ι, (Φ ρ * Φ σ).trace = (ρ * σ).trace :=
  fun _ hρ _ hσ => auto_overlap_hermitian hΦ hρ.1.isHermitian hσ.1.isHermitian

omit [DecidableEq ι] in
/-- Extend the affine rule linearly from trace one, including its translation. -/
def linearize (f : M →ᵃ[ℝ] M) : M →ₗ[ℝ] M where
  toFun A := f.linear A + A.trace.re • f 0
  map_add' A B := by rw [map_add, trace_add, Complex.add_re, add_smul]; abel
  map_smul' r A := by
    simp only [map_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_add, smul_smul]

omit [DecidableEq ι] in
theorem linearize_apply (f : M →ᵃ[ℝ] M) {A : M} (ht : A.trace = 1) :
    linearize f A = f A := by
  change f.linear A + A.trace.re • f 0 = f A
  rw [ht, Complex.one_re, one_smul]
  simpa only [vadd_eq_add, add_zero] using (f.map_vadd 0 A).symm

omit [DecidableEq ι] in
theorem linearize_onto {f : M →ᵃ[ℝ] M} (hf : ⇑f '' densities ι = densities ι) :
    ⇑(linearize f) '' densities ι = densities ι :=
  (Set.image_congr (s := densities ι) (fun _ h => linearize_apply f h.2)).trans hf

/-- W1 for an arbitrary affine map onto the state set. -/
theorem affine_keeps_overlap {f : M →ᵃ[ℝ] M} (hf : ⇑f '' densities ι = densities ι)
    {ρ σ : M} (hρ : ρ ∈ densities ι) (hσ : σ ∈ densities ι) :
    (f ρ * f σ).trace = (ρ * σ).trace := by
  rw [← linearize_apply f hρ.2, ← linearize_apply f hσ.2]
  exact auto_keeps_overlap (linearize_onto hf) ρ hρ σ hσ


theorem auto_hermitian (hΦ : ⇑Φ '' densities ι = densities ι)
    {A : M} (hA : A.IsHermitian) : (Φ A).IsHermitian := by
  obtain ⟨v, p, hv, he⟩ := spectral hA
  obtain ⟨w, _, hw⟩ := auto_basis hΦ v hv
  rw [he, IsHermitian]
  simp only [map_sum, map_smul, hw, conjTranspose_sum, conjTranspose_smul,
    star_trivial, ketbra_conjTranspose]

theorem auto_maps_ketbra (hΦ : ⇑Φ '' densities ι = densities ι) (v : ι → ℂ) :
    ∃ w : ι → ℂ, Φ (ketbra v v) = ketbra w w := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv, ketbra]⟩
  have hz := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)
  let c := (star v ⬝ᵥ v).re
  let r := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hz.1
  have he : star v ⬝ᵥ v = (c : ℂ) := Complex.ext rfl (by simpa using hz.2.symm)
  have hr' : r * r = c := Real.mul_self_sqrt hz.1.le
  have hn : star ((r⁻¹ : ℝ) • v) ⬝ᵥ ((r⁻¹ : ℝ) • v) = 1 := by
    rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, he, ← hr']
    simp only [Complex.real_smul, ← Complex.ofReal_mul]
    rw [show r⁻¹ * (r⁻¹ * (r * r)) = 1 by field_simp, Complex.ofReal_one]
  obtain ⟨w, _, hw⟩ := auto_maps_pure hΦ _ hn
  have hs (t : ℝ) (x : ι → ℂ) : ketbra (t • x) (t • x) = (t * t) • ketbra x x := by
    ext i j
    simp only [ketbra_apply, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul,
      star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  refine ⟨r • w, ?_⟩
  rw [hs, ← hw, ← map_smul, ← hs, smul_inv_smul₀ hr.ne']

end
end Theory.StateAutomorphisms
