import FromAxioms.Turns
import FromAxioms.TwoBits
import FromAxioms.Universal

/-!
# The states of a pair are the density matrices, and the trace rule

This file is the fourth step of the pair part of the reconstruction of Masanes and Mueller
(New J. Phys. 13 (2011) 063001, arXiv:1004.1483, Section IV I, Theorem 6). A state of a pair of
bits is a triple `ω = (x, y, T)` (`ThreeDimensions.Pair 2`). The two-qubit states are the
triples `TwoBits.qubitPairs` read from the density matrices, that is, from the positive
semidefinite 4 by 4 matrices of trace one. Lengths and dot products of triples are always
written out in full: the length of `ω` is `|x|² + |y|² + Σ T_ij²`.

* `extremePoints_of_sharedBit`: when product measurements never get negative odds, the shared
  bit is a face of the state set, so its extreme states are extreme states of the pair.
* `length_of_extreme`: if the reversible changes keep length and carry the product "both read
  0" to every extreme state (A4), every extreme state of the shared bit has length 3. This is
  the last hypothesis of `PairLength.shared_is_qubit`.
* `pure_mem_extremePoints`: if the shared bit is the shared bit of two qubits and the local
  rotations keep the state set, every pure two-qubit state is an extreme state.
* `states_eq_qubitPairs`: under the same hypotheses, with a set of reversible changes that keeps
  length and reaches every extreme state from "both read 0", the state set is exactly the set
  of two-qubit states (Masanes and Mueller, Theorem 6).
* `measurement_trace_rule`: every straight-line rule that gives each two-qubit state a number
  between 0 and 1 is `ρ ↦ re tr(E ρ)` for a matrix `E` with `0 ≤ E ≤ 1`.
* `reversible_keeps_trace`: a change that keeps length and keeps the two-qubit states keeps
  `tr(ρ σ)` between density matrices. Restricted to pure states (which go to pure states, since
  `tr ρ²` is kept), this is the hypothesis of Wigner's theorem, the next step, not used here.
* `pair_is_two_qubits`: the whole chain, from the axioms' readings plus the named inputs listed
  in its docstring. A convex state set
  with nonnegative product odds, A3 for the pair, the product "both read 0", and a set of linear
  reversible changes that keeps a positive form, holds the local rotations, meets the cited
  swap and CNOT condition and reaches every extreme state from "both read 0", is the set of
  two-qubit states, or its mirror image in the chart of the second bit.
* `qubitPairs_meets_states_hypotheses`, `qubitPairs_meets_trace_hypotheses`,
  `measurement_trace_rule_hypotheses_hold`, `qubitPairs_meets_chain_hypotheses`: with two
  qubits, the unitary conjugations and the dot product of triples, every hypothesis of these
  theorems holds.

Results proved in the earlier files of this step (`PairPauli`, `PairLocal`, `PairLength`) enter
as hypotheses with the same names and statements, so this file checks on its own against the
library. Each one is a theorem there, not a cited result.

What is taken for granted. The reversible changes are linear maps of triples. This holds when
they act linearly on states and keep the maximally mixed state, the zero triple, fixed
(Masanes and Mueller, Lemma 1 and eq. (12)); neither fact is proved here. In
`pair_is_two_qubits` the invariant positive form `B` is a hypothesis: for a compact group it is
an average over the group (`Averaging.exists_invariant_inner`, after carrying the triples to a
Euclidean space), and the swap and CNOT condition is Masanes and Mueller's Lemma 7, cited.

How the proof differs from the paper. Masanes and Mueller argue that each rank-one projector
`|ψ⟩⟨ψ|` gives an allowed measurement and that these effects generate all effects. Here the
upper inclusion uses one measurement only: the product measurement "both read 0", moved by the
reversible change that carries "both read 0" to `|ψ⟩⟨ψ|`. Since that change keeps dot products,
the odds it gives a state `ρ` are `⟨ψ|ρ|ψ⟩`, and A5 for each bit makes them nonnegative. The
trace rule for every measurement then follows by writing a straight-line rule as a dot product.
The paper's partial transpose is the mirror of the second chart here.
-/

namespace FromAxioms.PairStates

open Matrix ThreeDimensions TwoBits Turns
open scoped Kronecker ComplexOrder

noncomputable section

/-- The product state "both bits read 0", as a triple. -/
local notation "p₀₀" => ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2)

/-- The mirror of the plane across the pole of a ball. -/
local notation "𝔽" => aboutPole (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)

/-! ## Dot products of triples -/

/-- The dot product of two triples. -/
private def dt (ω ω' : Pair 2) : ℝ :=
  ω.1 ⬝ᵥ ω'.1 + ω.2.1 ⬝ᵥ ω'.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω'.2.2 i j

private theorem dt_comm (ω ω' : Pair 2) : dt ω ω' = dt ω' ω := by
  simp only [dt, dotProduct_comm ω.1, dotProduct_comm ω.2.1, mul_comm (ω.2.2 _ _)]

private theorem dt_add_self (u v : Pair 2) :
    dt (u + v) (u + v) = dt u u + 2 * dt u v + dt v v := by
  have h := dt_comm v u
  simp only [dt, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Matrix.add_apply,
    add_mul, mul_add, Finset.sum_add_distrib] at h ⊢
  linarith

/-- A linear change that keeps length keeps dot products. -/
private theorem dt_map {g : Pair 2 →ₗ[ℝ] Pair 2} (hg : ∀ ω, dt (g ω) (g ω) = dt ω ω)
    (u v : Pair 2) : dt (g u) (g v) = dt u v := by
  have h := hg (u + v)
  rw [map_add, dt_add_self, dt_add_self, hg u, hg v] at h
  linarith

/-- The weight of "0 and 0" is one plus the dot product with the product "both read 0". -/
private theorem weight_pole_pole (ω : Pair 2) :
    weight ω (pole 2) (pole 2) = 1 + dt p₀₀ ω := by
  have hs : ∑ i, ∑ j, Matrix.vecMulVec (pole 2) (pole 2) i j * ω.2.2 i j =
      ω.2.2 (Sum.inl ()) (Sum.inl ()) := by
    simp [Matrix.vecMulVec_apply, pole, Fintype.sum_sum_type]
  rw [weight, dt]
  simp only [hs, pole_dotProduct, mulVec_pole]
  ring

private theorem dt_p00 : dt p₀₀ p₀₀ = 3 := by
  have h := weight_pole_pole p₀₀
  have hw : weight p₀₀ (pole 2) (pole 2) = 4 := by
    simp only [weight, pole_dotProduct, mulVec_pole, Matrix.vecMulVec_apply]
    simp [pole]
    norm_num
  linarith

/-- The weight is a straight-line function of the state. -/
private theorem weight_segment (ω₁ ω₂ : Pair 2) {a b : ℝ} (hab : a + b = 1)
    (u v : Coord 2 → ℝ) :
    weight (a • ω₁ + b • ω₂) u v = a * weight ω₁ u v + b * weight ω₂ u v := by
  simp only [weight, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
    dotProduct_smul, Matrix.add_mulVec, Matrix.smul_mulVec, smul_eq_mul]
  linear_combination -hab

/-! ## Local changes as linear equivalences -/

private theorem localPair_comp (A B C D : Matrix (Coord 2) (Coord 2) ℝ) (ω : Pair 2) :
    localPair A B (localPair C D ω) = localPair (A * C) (B * D) ω := by
  simp [localPair, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem localPair_one (ω : Pair 2) : localPair 1 1 ω = ω := by
  simp [localPair]

/-- A pair of invertible changes of the two balls, as a linear equivalence of triples. -/
private def localEquiv (A B A' B' : Matrix (Coord 2) (Coord 2) ℝ) (hA : A * A' = 1)
    (hA' : A' * A = 1) (hB : B * B' = 1) (hB' : B' * B = 1) : Pair 2 ≃ₗ[ℝ] Pair 2 :=
  LinearEquiv.ofLinearMap (localPair A B) (localPair A' B')
    (LinearMap.ext fun ω => by
      rw [LinearMap.comp_apply, localPair_comp, hA, hB, localPair_one]
      rfl)
    (LinearMap.ext fun ω => by
      rw [LinearMap.comp_apply, localPair_comp, hA', hB', localPair_one]
      rfl)

/-- A linear equivalence that carries a set onto itself keeps its extreme points. -/
private theorem map_mem_extremePoints (e : Pair 2 ≃ₗ[ℝ] Pair 2) {𝒮 : Set (Pair 2)}
    (he : e '' 𝒮 = 𝒮) {ω : Pair 2} (hω : ω ∈ 𝒮.extremePoints ℝ) :
    e ω ∈ 𝒮.extremePoints ℝ := by
  rw [← he, ← image_extremePoints]
  exact ⟨ω, hω, rfl⟩

/-- Local rotations that keep a state set carry its extreme states to extreme states. -/
private theorem localPair_mem_extremePoints {A B : Matrix (Coord 2) (Coord 2) ℝ}
    (hA : A ∈ rotationsThree) (hB : B ∈ rotationsThree) {𝒮 : Set (Pair 2)}
    (hloc : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    {ω : Pair 2} (hω : ω ∈ 𝒮.extremePoints ℝ) : localPair A B ω ∈ 𝒮.extremePoints ℝ := by
  have hA1 := (mem_rotations_iff'.mp hA).1
  have hB1 := (mem_rotations_iff'.mp hB).1
  have hA2 := rotation_transpose_mul hA
  have hB2 := rotation_transpose_mul hB
  let e := localEquiv A B Aᵀ Bᵀ hA1 hA2 hB1 hB2
  have he : e '' 𝒮 = 𝒮 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨ν, hν, rfl⟩
      exact hloc A hA B hB ν hν
    · intro ν hν
      refine ⟨localPair Aᵀ Bᵀ ν, hloc _ (transpose_mem_rotations' hA) _
        (transpose_mem_rotations' hB) ν hν, ?_⟩
      change localPair A B (localPair Aᵀ Bᵀ ν) = ν
      rw [localPair_comp, hA1, hB1, localPair_one]
  exact map_mem_extremePoints e he hω

/-! ## Extreme points of the shared bit of two qubits -/

/-- A point of the unit sphere is not inside a segment of the unit ball. -/
private theorem eq_of_mem_openSegment_unit {a b u : Coord 2 → ℝ} (ha : a ⬝ᵥ a ≤ 1)
    (hb : b ⬝ᵥ b ≤ 1) (hu : u ⬝ᵥ u = 1) (h : u ∈ openSegment ℝ a b) : a = u := by
  obtain ⟨t, s, ht, hs, hts, rfl⟩ := h
  have e1 : (t • a + s • b) ⬝ᵥ (t • a + s • b) =
      t * t * (a ⬝ᵥ a) + 2 * (t * s) * (a ⬝ᵥ b) + s * s * (b ⬝ᵥ b) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm b a]
    ring
  have e2 : (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm b a]
    ring
  have key : t * s * ((a - b) ⬝ᵥ (a - b)) = t * (a ⬝ᵥ a) + s * (b ⬝ᵥ b) - 1 := by
    rw [e2, ← hu, e1]
    linear_combination (t * (a ⬝ᵥ a) + s * (b ⬝ᵥ b)) * hts
  have h0 : 0 ≤ (a - b) ⬝ᵥ (a - b) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : t * (a ⬝ᵥ a) ≤ t := by nlinarith
  have h2 : s * (b ⬝ᵥ b) ≤ s := by nlinarith
  have h3 : t * s * ((a - b) ⬝ᵥ (a - b)) ≤ 0 := by linarith
  have h4 : (a - b) ⬝ᵥ (a - b) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (mul_pos ht hs) hc
    linarith
  have hab : a = b := sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm h4 h0))
  subst hab
  rw [← add_smul, hts, one_smul]

/-- A pure state of the shared bit of two qubits is an extreme point of that shared bit. -/
private theorem shape_mem_extremePoints {a b s : ℝ} (hs : s ^ 2 + a ^ 2 + b ^ 2 = 1) :
    shape s (reflectionOf (a, b)) ∈ qubitShared.extremePoints ℝ := by
  set u : Coord 2 → ℝ := Sum.elim (fun _ => s) ![a, b] with hu_def
  have hu : u ⬝ᵥ u = 1 := by
    rw [dotProduct_self_two]
    simpa [hu_def] using hs
  have hfu : sharedPlace u = shape s (reflectionOf (a, b)) := by
    rw [sharedPlace_apply]
    simp [hu_def]
  rw [← hfu, ← sharedPlace_unitBall]
  refine ⟨⟨u, hu.le, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hseg
  rw [← image_openSegment] at hseg
  obtain ⟨z, hz, hzu⟩ := hseg
  obtain rfl := sharedPlace_injective hzu
  rw [eq_of_mem_openSegment_unit hc hd hu hz]

/-! ## Positive semidefinite matrices from unit vectors -/

private theorem star_dotProduct_mulVec_eq_trace {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    star ψ ⬝ᵥ (H *ᵥ ψ) = (H * Universal.ketbra ψ ψ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Universal.ketbra_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A Hermitian matrix whose expectation value in every unit vector has a nonnegative real part
is positive semidefinite. -/
private theorem posSemidef_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian)
    (h : ∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 → 0 ≤ (star ψ ⬝ᵥ (H *ᵥ ψ)).re) : H.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  swap
  · have := hH.im_star_dotProduct_mulVec_self x
    simp only [RCLike.im_to_complex] at this
    exact this.symm
  by_cases hx : x = 0
  · simp [hx]
  have hz := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hx)
  set c := (star x ⬝ᵥ x).re with hc
  set r := Real.sqrt c with hr_def
  have hr : 0 < r := Real.sqrt_pos.mpr hz.1
  have hrr : r * r = c := Real.mul_self_sqrt hz.1.le
  have hzc : star x ⬝ᵥ x = (c : ℂ) := Complex.ext (by simp [hc]) (by simp [← hz.2])
  have hψ : star (((r⁻¹ : ℝ) : ℂ) • x) ⬝ᵥ (((r⁻¹ : ℝ) : ℂ) • x) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hzc]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hrr]
    have : r⁻¹ * (r⁻¹ * (r * r)) = 1 := by field_simp
    rw [this, Complex.ofReal_one]
  have hval := h _ hψ
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hval
  simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul] at hval
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  exact (mul_nonneg_iff_of_pos_left hri).mp ((mul_nonneg_iff_of_pos_left hri).mp hval)

/-! ## The shared bit is a face -/

/-- **The extreme states of the shared bit are extreme states of the pair.** Assume that every
product measurement gets nonnegative odds (`Turns.Nonneg`). If a state of the shared bit, which
never reads `01` or `10`, is a mixture of two states of the pair, then both of them never read
`01` or `10` either, since the odds of a mixture are the mixture of the odds and odds are never
negative. So the shared bit is a face of the state set, and a state that cannot be split
inside the shared bit cannot be split inside the whole set. -/
theorem extremePoints_of_sharedBit {𝒮 : Set (Pair 2)} (hP : Nonneg 𝒮) {ω : Pair 2}
    (hω : ω ∈ (sharedBit 𝒮).extremePoints ℝ) : ω ∈ 𝒮.extremePoints ℝ := by
  refine ⟨hω.1.1, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
  have hu : pole 2 ⬝ᵥ pole 2 = 1 := pole_dotProduct_pole
  have hn : -pole 2 ⬝ᵥ -pole 2 = 1 := by rw [neg_dotProduct, dotProduct_neg, neg_neg, hu]
  have k1 := weight_segment x₁ x₂ hab (pole 2) (-pole 2)
  have k2 := weight_segment x₁ x₂ hab (-pole 2) (pole 2)
  rw [hx, hω.1.2.1] at k1
  rw [hx, hω.1.2.2] at k2
  have p1 := hP x₁ hx₁ _ _ hu hn
  have p2 := hP x₂ hx₂ _ _ hu hn
  have p3 := hP x₁ hx₁ _ _ hn hu
  have p4 := hP x₂ hx₂ _ _ hn hu
  have zero_of : ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ → 0 = a * w₁ + b * w₂ → w₁ = 0 ∧ w₂ = 0 := by
    intro w₁ w₂ h1 h2 h
    have e1 : a * w₁ = 0 := by nlinarith [mul_nonneg ha.le h1, mul_nonneg hb.le h2]
    have e2 : b * w₂ = 0 := by nlinarith [mul_nonneg ha.le h1, mul_nonneg hb.le h2]
    exact ⟨(mul_eq_zero.mp e1).resolve_left ha.ne', (mul_eq_zero.mp e2).resolve_left hb.ne'⟩
  obtain ⟨e1, e2⟩ := zero_of _ _ p1 p2 k1
  obtain ⟨e3, e4⟩ := zero_of _ _ p3 p4 k2
  exact hω.2 ⟨hx₁, e1, e3⟩ ⟨hx₂, e2, e4⟩ ⟨a, b, ha, hb, hab, hx⟩

/-- **A4 gives the extreme states of the shared bit length 3.** Let `𝒢` be a set of linear
changes of triples that keep length, and assume that every extreme state of `𝒮` is the image
of the product "both read 0" under some change in `𝒢` (A4 read with the reversible changes:
they carry each pure state to each other). With nonnegative product odds, every extreme state
of the shared bit is an extreme state of `𝒮` (`extremePoints_of_sharedBit`), so it has the
length of "both read 0", which is 3. This is the last hypothesis of
`PairLength.shared_is_qubit`. -/
theorem length_of_extreme {𝒮 : Set (Pair 2)} (hP : Nonneg 𝒮)
    {𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)}
    (hlen : ∀ g ∈ 𝒢, ∀ ω : Pair 2,
      (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 + ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
        ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j)
    (htrans : ∀ ω ∈ 𝒮.extremePoints ℝ, ∃ g ∈ 𝒢,
      g ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) = ω) :
    ∀ ω ∈ (sharedBit 𝒮).extremePoints ℝ,
      ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j = 3 := by
  intro ω hω
  obtain ⟨g, hg, rfl⟩ := htrans ω (extremePoints_of_sharedBit hP hω)
  rw [hlen g hg]
  exact dt_p00

/-! ## Pure states are extreme -/

/-- **Every pure two-qubit state is an extreme state.** Assume nonnegative product odds, that
the shared bit of `𝒮` is the shared bit of two qubits, and that local rotations keep `𝒮`.
Then the reading of `|ψ⟩⟨ψ|`, for every unit vector `ψ` of two qubits, is an extreme point of
`𝒮`. Proof: by the Schmidt form (`pure_eq_local_shared`, proved in `PairLocal`) the pure state
is a local unitary image of a pure state of the shared bit, and local unitaries act on triples
as local rotations (`blochPair_local`, proved in `PairLocal`). A pure state of the shared bit is
a point of the sphere of a ball, so it is extreme in the shared bit, hence in `𝒮`
(`extremePoints_of_sharedBit`), and local rotations that keep `𝒮` keep its extreme points. -/
theorem pure_mem_extremePoints
    (blochPair_local : ∀ {U V : Matrix (Fin 2) (Fin 2) ℂ}, Uᴴ * U = 1 → Vᴴ * V = 1 →
      ∃ A ∈ Turns.rotationsThree, ∃ B ∈ Turns.rotationsThree,
        ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = Turns.localPair A B (blochPair ρ))
    (pure_eq_local_shared : ∀ {ψ : Fin 2 × Fin 2 → ℂ}, star ψ ⬝ᵥ ψ = 1 →
      ∃ U V : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
        ∃ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 = 1 ∧
          Universal.ketbra ψ ψ = (U ⊗ₖ V) * matchingState a b s * (U ⊗ₖ V)ᴴ)
    {𝒮 : Set (Pair 2)} (hP : Nonneg 𝒮) (hshared : sharedBit 𝒮 = qubitShared)
    (hloc : ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ 𝒮,
      Turns.localPair A B ω ∈ 𝒮)
    {ψ : Fin 2 × Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    blochPair (Universal.ketbra ψ ψ) ∈ 𝒮.extremePoints ℝ := by
  obtain ⟨U, V, hU, hV, a, b, s, hs, hψeq⟩ := pure_eq_local_shared hψ
  obtain ⟨A, hA, B, hB, hAB⟩ := blochPair_local hU hV
  have hM : (matchingState a b s).IsHermitian :=
    ((matchingState_posSemidef_iff a b s).mpr hs.le).isHermitian
  rw [hψeq, hAB _ hM, bloch_matching]
  have hext : shape s (reflectionOf (a, b)) ∈ 𝒮.extremePoints ℝ := by
    apply extremePoints_of_sharedBit hP
    rw [hshared]
    exact shape_mem_extremePoints hs
  exact localPair_mem_extremePoints hA hB hloc hext

/-! ## The states are the density matrices -/

/-- **The states of the pair are exactly the two-qubit states** (Masanes and Mueller 2011,
Theorem 6).

Hypotheses on the state set `𝒮`: it is convex (mixtures), product measurements get
nonnegative odds (A5 for each bit), its shared bit is the shared bit of two qubits (what
`PairLength.shared_is_qubit` gives, up to a relabeling), and local rotations keep it. On the
set `𝒢` of reversible changes: each one carries `𝒮` onto itself, keeps length
(`PairLength.reversible_keeps_length`), and every extreme state of `𝒮` is the image of the
product "both read 0" under one of them (A4). The other hypotheses are results of `PairPauli`
and `PairLocal`, restated with the same names.

Lower inclusion: `qubitPairs_subset` (Schmidt form and mixtures). Upper inclusion: write a
state as the reading of a Hermitian matrix `ρ` of trace one. For a unit vector `ψ` the pure
state `|ψ⟩⟨ψ|` is extreme (`pure_mem_extremePoints`), so it is `g` of "both read 0" for a `g`
in `𝒢`. Write the state as `g ω'` with `ω'` in `𝒮`. Since `g` keeps dot products,
`4 ⟨ψ|ρ|ψ⟩ = 1 + dot(g ω', g p₀₀) = 1 + dot(ω', p₀₀)`, which is the weight of "0 and 0" in
`ω'` and so is nonnegative. Hence `ρ` is positive semidefinite. -/
theorem states_eq_qubitPairs
    (exists_blochPair_eq : ∀ ω : Pair 2, ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochPair ρ = ω)
    (trace_mul_re : ∀ {ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      ρ.IsHermitian → ρ.trace = 1 → σ.trace = 1 →
      (ρ * σ).trace.re = (1 + ((blochPair ρ).1 ⬝ᵥ (blochPair σ).1 +
        (blochPair ρ).2.1 ⬝ᵥ (blochPair σ).2.1 +
          ∑ i, ∑ j, (blochPair ρ).2.2 i j * (blochPair σ).2.2 i j)) / 4)
    (mem_qubitPairs_iff : ∀ {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      ρ.IsHermitian → ρ.trace = 1 → (blochPair ρ ∈ qubitPairs ↔ ρ.PosSemidef))
    (blochPair_local : ∀ {U V : Matrix (Fin 2) (Fin 2) ℂ}, Uᴴ * U = 1 → Vᴴ * V = 1 →
      ∃ A ∈ Turns.rotationsThree, ∃ B ∈ Turns.rotationsThree,
        ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = Turns.localPair A B (blochPair ρ))
    (pure_eq_local_shared : ∀ {ψ : Fin 2 × Fin 2 → ℂ}, star ψ ⬝ᵥ ψ = 1 →
      ∃ U V : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
        ∃ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 = 1 ∧
          Universal.ketbra ψ ψ = (U ⊗ₖ V) * matchingState a b s * (U ⊗ₖ V)ᴴ)
    (qubitPairs_subset : ∀ {𝒮 : Set (Pair 2)}, Convex ℝ 𝒮 → qubitShared ⊆ 𝒮 →
      (∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ 𝒮,
        Turns.localPair A B ω ∈ 𝒮) → qubitPairs ⊆ 𝒮)
    {𝒮 : Set (Pair 2)} (hconv : Convex ℝ 𝒮) (hP : Nonneg 𝒮)
    (hshared : sharedBit 𝒮 = qubitShared)
    (hloc : ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ 𝒮,
      Turns.localPair A B ω ∈ 𝒮)
    (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)) (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮)
    (hlen : ∀ g ∈ 𝒢, ∀ ω : Pair 2,
      (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 + ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
        ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j)
    (htrans : ∀ ω ∈ 𝒮.extremePoints ℝ, ∃ g ∈ 𝒢,
      g ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) = ω) :
    𝒮 = qubitPairs := by
  refine Set.Subset.antisymm (fun ω hω => ?_) (qubitPairs_subset hconv ?_ hloc)
  swap
  · intro ν hν
    rw [← hshared] at hν
    exact hν.1
  obtain ⟨ρ, hρ, htr, rfl⟩ := exists_blochPair_eq ω
  refine (mem_qubitPairs_iff hρ htr).mpr (posSemidef_of_unit hρ fun ψ hψ => ?_)
  have hext := pure_mem_extremePoints blochPair_local pure_eq_local_shared hP hshared hloc hψ
  obtain ⟨g, hg, hgψ⟩ := htrans _ hext
  have hmem : blochPair ρ ∈ g '' 𝒮 := by
    rw [hG g hg]
    exact hω
  obtain ⟨ω', hω', hgω'⟩ := hmem
  have hk : (Universal.ketbra ψ ψ).trace = 1 := by
    rw [Universal.ketbra_trace]
    exact hψ
  have ht := trace_mul_re hρ htr hk
  have hd : dt (blochPair ρ) (blochPair (Universal.ketbra ψ ψ)) = dt ω' p₀₀ := by
    rw [← hgω', ← hgψ]
    exact dt_map (hlen g hg) ω' p₀₀
  have hw := hP ω' hω' (pole 2) (pole 2) pole_dotProduct_pole pole_dotProduct_pole
  rw [weight_pole_pole, dt_comm] at hw
  rw [star_dotProduct_mulVec_eq_trace, ht]
  change 0 ≤ (1 + dt (blochPair ρ) (blochPair (Universal.ketbra ψ ψ))) / 4
  rw [hd]
  linarith

/-! ## The trace rule for measurements -/

private abbrev Idx := Coord 2 ⊕ Coord 2 ⊕ (Coord 2 × Coord 2)

private def bv : Idx → Pair 2
  | Sum.inl i => (Pi.single i 1, 0, 0)
  | Sum.inr (Sum.inl j) => (0, Pi.single j 1, 0)
  | Sum.inr (Sum.inr (i, j)) => (0, 0, Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1))

private def coef : Idx → Pair 2 → ℝ
  | Sum.inl i, ω => ω.1 i
  | Sum.inr (Sum.inl j), ω => ω.2.1 j
  | Sum.inr (Sum.inr (i, j)), ω => ω.2.2 i j

private theorem decomp (ω : Pair 2) : ω = ∑ α, coef α ω • bv α := by
  obtain ⟨x, y, T⟩ := ω
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, coef, bv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a
    rcases a with ⟨⟩ | a <;> (try fin_cases a) <;> simp
  · funext a
    rcases a with ⟨⟩ | a <;> (try fin_cases a) <;> simp
  · ext a b
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> (try fin_cases a) <;> (try fin_cases b) <;>
      simp [Matrix.vecMulVec_apply]

/-- Every linear function of triples is the dot product with a fixed triple. -/
private theorem exists_dt (L : Pair 2 →ₗ[ℝ] ℝ) : ∃ w : Pair 2, ∀ ω, L ω = dt w ω := by
  refine ⟨(fun i => L (bv (Sum.inl i)), fun j => L (bv (Sum.inr (Sum.inl j))),
    Matrix.of fun i j => L (bv (Sum.inr (Sum.inr (i, j))))), fun ω => ?_⟩
  conv_lhs => rw [decomp ω, map_sum]
  simp only [map_smul, smul_eq_mul, dt, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, coef, Matrix.of_apply]
  simp only [mul_comm (L _)]
  ring

/-- **The trace rule for every measurement on two qubits.** Let `f` be a straight-line rule on
triples that gives every two-qubit state a number between 0 and 1. Then there is a 4 by 4
matrix `E` with `0 ≤ E` and `0 ≤ 1 - E` (an effect) such that `f` gives the state read from
`ρ` the number `re tr(E ρ)`, for every matrix `ρ` of trace one. Proof: the straight-line part of
`f` is the dot product with a triple `w`, which is the reading of a Hermitian matrix `R` of
trace one (`exists_blochPair_eq`). By `trace_mul_re`, `E = 4 R + (f 0 - 1) 1` works. Applied to
the pure states `|ψ⟩⟨ψ|`, the bounds on `f` give `0 ≤ ⟨ψ|E|ψ⟩ ≤ 1`. Both earlier results are
proved in `PairPauli` and restated here as hypotheses. -/
theorem measurement_trace_rule
    (exists_blochPair_eq : ∀ ω : Pair 2, ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochPair ρ = ω)
    (trace_mul_re : ∀ {ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      ρ.IsHermitian → ρ.trace = 1 → σ.trace = 1 →
      (ρ * σ).trace.re = (1 + ((blochPair ρ).1 ⬝ᵥ (blochPair σ).1 +
        (blochPair ρ).2.1 ⬝ᵥ (blochPair σ).2.1 +
          ∑ i, ∑ j, (blochPair ρ).2.2 i j * (blochPair σ).2.2 i j)) / 4)
    (f : Pair 2 →ᵃ[ℝ] ℝ) (hf : ∀ ω ∈ qubitPairs, 0 ≤ f ω ∧ f ω ≤ 1) :
    ∃ E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, E.PosSemidef ∧ (1 - E).PosSemidef ∧
      ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.trace = 1 →
        f (blochPair ρ) = (E * ρ).trace.re := by
  obtain ⟨w, hw⟩ := exists_dt f.linear
  obtain ⟨R, hR, hRtr, hRw⟩ := exists_blochPair_eq w
  have hfu : ∀ u, f u = f.linear u + f 0 := by
    intro u
    have h := f.linearMap_vsub u 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    rw [h]
    ring
  set E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((4 : ℝ) : ℂ) • R + ((f 0 - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    with hE
  have hrule : ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.trace = 1 →
      f (blochPair ρ) = (E * ρ).trace.re := by
    intro ρ hρ
    have h := trace_mul_re hR hRtr hρ
    rw [hRw] at h
    rw [hfu, hw, hE, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ, Complex.add_re, smul_eq_mul,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h, Complex.one_re, mul_one]
    simp only [dt]
    ring
  have hEh : E.IsHermitian := by
    rw [Matrix.IsHermitian, hE, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hR.eq, Matrix.conjTranspose_one]
    simp [Complex.conj_ofReal]
  have hstate : ∀ ψ : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 →
      (Universal.ketbra ψ ψ).trace = 1 ∧ blochPair (Universal.ketbra ψ ψ) ∈ qubitPairs := by
    intro ψ hψ
    have htr : (Universal.ketbra ψ ψ).trace = 1 := by
      rw [Universal.ketbra_trace]
      exact hψ
    exact ⟨htr, ⟨_, ⟨Universal.ketbra_posSemidef ψ, htr⟩, rfl⟩⟩
  refine ⟨E, posSemidef_of_unit hEh fun ψ hψ => ?_,
    posSemidef_of_unit (Matrix.isHermitian_one.sub hEh) fun ψ hψ => ?_, hrule⟩
  · obtain ⟨htr, hmem⟩ := hstate ψ hψ
    rw [star_dotProduct_mulVec_eq_trace, ← hrule _ htr]
    exact (hf _ hmem).1
  · obtain ⟨htr, hmem⟩ := hstate ψ hψ
    rw [star_dotProduct_mulVec_eq_trace, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Complex.sub_re, htr, ← hrule _ htr, Complex.one_re]
    linarith [(hf _ hmem).2]

/-! ## Reversible changes keep the trace of products -/

private theorem im_trace_mul {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : (ρ * σ).trace.im = 0 := by
  have h : star (ρ * σ).trace = (ρ * σ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hσ.eq,
      Matrix.trace_mul_comm]
  have h2 := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at h2
  linarith

/-- **Reversible changes keep `tr(ρ σ)`.** Let `𝒢` be a set of linear changes of triples that
keep length and carry two-qubit states to two-qubit states. For two density matrices `ρ` and
`σ` and a change `g` in `𝒢`, the images `g ρ` and `g σ` are again density matrices `ρ'` and `σ'`,
and `tr(ρ' σ') = tr(ρ σ)`. Proof: for density matrices `tr(ρ σ) = (1 + dot)/4` in Pauli
coordinates (`trace_mul_re`, proved in `PairPauli`), and a linear change that keeps length keeps
dot products. Taking `σ = ρ` shows that `g` keeps `tr(ρ²)`, so it carries pure states to pure
states; this remark is not a separate theorem here. Restricted to pure states, the result is the
hypothesis of Wigner's theorem (E. P. Wigner 1931; V. Bargmann, J. Math. Phys. 5 (1964) 862),
which is not used here. `qubitPairs_meets_trace_hypotheses` shows the hypotheses can hold. -/
theorem reversible_keeps_trace
    (trace_mul_re : ∀ {ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      ρ.IsHermitian → ρ.trace = 1 → σ.trace = 1 →
      (ρ * σ).trace.re = (1 + ((blochPair ρ).1 ⬝ᵥ (blochPair σ).1 +
        (blochPair ρ).2.1 ⬝ᵥ (blochPair σ).2.1 +
          ∑ i, ∑ j, (blochPair ρ).2.2 i j * (blochPair σ).2.2 i j)) / 4)
    {𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)} (hG : ∀ g ∈ 𝒢, ∀ ω ∈ qubitPairs, g ω ∈ qubitPairs)
    (hlen : ∀ g ∈ 𝒢, ∀ ω : Pair 2,
      (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 + ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
        ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j) :
    ∀ g ∈ 𝒢, ∀ ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      σ.PosSemidef → σ.trace = 1 →
      ∃ ρ' σ' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ'.PosSemidef ∧ ρ'.trace = 1 ∧
        σ'.PosSemidef ∧ σ'.trace = 1 ∧ blochPair ρ' = g (blochPair ρ) ∧
        blochPair σ' = g (blochPair σ) ∧ (ρ' * σ').trace = (ρ * σ).trace := by
  intro g hg ρ σ hρ hρtr hσ hσtr
  obtain ⟨ρ', ⟨hρ', hρ'tr⟩, e1⟩ := hG g hg _ ⟨ρ, ⟨hρ, hρtr⟩, rfl⟩
  obtain ⟨σ', ⟨hσ', hσ'tr⟩, e2⟩ := hG g hg _ ⟨σ, ⟨hσ, hσtr⟩, rfl⟩
  refine ⟨ρ', σ', hρ', hρ'tr, hσ', hσ'tr, e1, e2, Complex.ext ?_ ?_⟩
  · rw [trace_mul_re hρ'.isHermitian hρ'tr hσ'tr, trace_mul_re hρ.isHermitian hρtr hσtr, e1, e2]
    exact congrArg (fun t => (1 + t) / 4) (dt_map (hlen g hg) _ _)
  · rw [im_trace_mul hρ'.isHermitian hσ'.isHermitian, im_trace_mul hρ.isHermitian hσ.isHermitian]

/-! ## The hypotheses hold for two qubits -/

private theorem blochPair_add (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (ρ + σ) = blochPair ρ + blochPair σ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; simp [blochPair, blochLeft, expect, Matrix.add_mul, Matrix.trace_add]
  · funext i; simp [blochPair, blochRight, expect, Matrix.add_mul, Matrix.trace_add]
  · ext i k; simp [blochPair, blochCorr, expect, Matrix.add_mul, Matrix.trace_add]

private theorem blochPair_smul (c : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (c • ρ) = c • blochPair ρ := by
  rw [← Complex.coe_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [blochPair, blochLeft, expect, Matrix.trace_smul]
  · funext i
    simp [blochPair, blochRight, expect, Matrix.trace_smul]
  · ext i k
    simp [blochPair, blochCorr, expect, Matrix.trace_smul]

private def blochPairL : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℝ] Pair 2 where
  toFun := blochPair
  map_add' := blochPair_add
  map_smul' := blochPair_smul

private theorem convex_qubitPairs : Convex ℝ qubitPairs := by
  have hc : Convex ℝ
      {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ | ρ.PosSemidef ∧ ρ.trace = 1} := by
    rintro x ⟨hx, hxtr⟩ y ⟨hy, hytr⟩ a b ha hb hab
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    refine ⟨(hx.smul (Complex.zero_le_real.mpr ha)).add
      (hy.smul (Complex.zero_le_real.mpr hb)), ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hxtr, hytr, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  exact hc.linear_image blochPairL

private theorem p00_eq : p₀₀ = shape 1 0 := by
  have h : Matrix.vecMulVec (pole 2) (pole 2) =
      Matrix.fromBlocks 1 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> simp [pole, vecMulVec_apply]
  rw [h]
  simp [shape]

private theorem p00_eq_ketbra : p₀₀ =
    blochPair (Universal.ketbra (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1)
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1)) := by
  have h : Universal.ketbra (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℂ))
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1) = matchingState 0 0 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Universal.ketbra_apply, matchingState, onMatching, Qubit.ρ_eq, Pi.single_apply]
  rw [h, bloch_matching, p00_eq, Prod.mk_zero_zero, map_zero]

private theorem conj_ketbra {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (a : ι → ℂ) :
    U * Universal.ketbra a a * Uᴴ = Universal.ketbra (U *ᵥ a) (U *ᵥ a) := by
  simp only [Universal.ketbra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- A change of triples that acts as a unitary conjugation carries the two-qubit states onto
themselves. -/
private theorem conj_image_eq {g : Pair 2 →ₗ[ℝ] Pair 2}
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (hUg : ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
      blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) :
    g '' qubitPairs = qubitPairs := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨ρ, ⟨hρ, htr⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := Capacity.unitary_keeps_states U ρ hU hρ htr
    rw [← hUg ρ hρ.isHermitian]
    exact ⟨_, ⟨h1, h2⟩, rfl⟩
  · rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩
    have hUh : Uᴴᴴ * Uᴴ = 1 := by
      rw [conjTranspose_conjTranspose]
      exact hU'
    obtain ⟨h1, h2, -⟩ := Capacity.unitary_keeps_states Uᴴ ρ hUh hρ htr
    refine ⟨blochPair (Uᴴ * ρ * Uᴴᴴ), ⟨_, ⟨h1, h2⟩, rfl⟩, ?_⟩
    rw [← hUg _ h1.isHermitian, conjTranspose_conjTranspose]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [hU', Matrix.one_mul, Matrix.mul_assoc, hU', Matrix.mul_one]

/-- **The hypotheses of `states_eq_qubitPairs` hold for two qubits.** Take for `𝒢` the actions
on triples of conjugation by unitary 4 by 4 matrices (`blochPair_conj`, proved in `PairPauli`).
The set of two-qubit states is convex, gives nonnegative odds to product measurements, has the
shared bit of two qubits, and is kept by local rotations (`localPair_qubitPairs`, proved in
`PairLocal`). Each change in `𝒢` carries it onto itself and keeps length, and each extreme state
is a pure state `|ψ⟩⟨ψ|` (`extremePoints_qubitPairs`, proved in `PairLocal`) with `ψ = U e₀₀`
for a unitary `U` (`exists_unitary_mulVec`, proved in `PairLocal`), so it is reached from "both
read 0". -/
theorem qubitPairs_meets_states_hypotheses
    (blochPair_conj : ∀ {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}, Uᴴ * U = 1 →
      ∃ g : Pair 2 →ₗ[ℝ] Pair 2,
        (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
        ∀ ω : Pair 2, (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 +
            ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
          ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j)
    (localPair_qubitPairs : ∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree,
      ∀ ω ∈ qubitPairs, Turns.localPair A B ω ∈ qubitPairs)
    (extremePoints_qubitPairs : ∀ {ω : Pair 2}, ω ∈ qubitPairs.extremePoints ℝ →
      ∃ ψ : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ω = blochPair (Universal.ketbra ψ ψ))
    (exists_unitary_mulVec : ∀ {ψ : Fin 2 × Fin 2 → ℂ}, star ψ ⬝ᵥ ψ = 1 →
      ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        Uᴴ * U = 1 ∧ U *ᵥ Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 = ψ) :
    ∃ 𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2),
      Convex ℝ qubitPairs ∧ Nonneg qubitPairs ∧ sharedBit qubitPairs = qubitShared ∧
      (∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ qubitPairs,
        Turns.localPair A B ω ∈ qubitPairs) ∧
      (∀ g ∈ 𝒢, g '' qubitPairs = qubitPairs) ∧
      (∀ g ∈ 𝒢, ∀ ω : Pair 2,
        (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 + ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
          ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j) ∧
      ∀ ω ∈ qubitPairs.extremePoints ℝ, ∃ g ∈ 𝒢,
        g ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) = ω := by
  refine ⟨{g | ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, Uᴴ * U = 1 ∧
      (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
        blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
      ∀ ω : Pair 2, dt (g ω) (g ω) = dt ω ω},
    convex_qubitPairs, weight_nonneg_of_products qubitPairs_products, sharedBit_qubitPairs,
    localPair_qubitPairs, ?_, ?_, ?_⟩
  · rintro g ⟨U, hU, hUg, -⟩
    exact conj_image_eq hU hUg
  · rintro g ⟨-, -, -, h⟩
    exact h
  · intro ω hω
    obtain ⟨ψ, hψ, rfl⟩ := extremePoints_qubitPairs hω
    obtain ⟨U, hU, hUψ⟩ := exists_unitary_mulVec hψ
    obtain ⟨g, hg1, hg2⟩ := blochPair_conj hU
    refine ⟨g, ⟨U, hU, hg1, hg2⟩, ?_⟩
    rw [p00_eq_ketbra, ← hg1 _ (Universal.ketbra_posSemidef _).isHermitian, conj_ketbra, hUψ]

/-- **The hypotheses of `reversible_keeps_trace` hold for two qubits.** Take for `𝒢` the
actions on triples of conjugation by unitary 4 by 4 matrices (`blochPair_conj`, proved in
`PairPauli`). Every unitary has such an action in `𝒢`, so `𝒢` is not empty; each change in `𝒢`
carries two-qubit states to two-qubit states and keeps length. The remaining hypothesis,
`trace_mul_re`, is proved in `PairPauli`. -/
theorem qubitPairs_meets_trace_hypotheses
    (blochPair_conj : ∀ {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}, Uᴴ * U = 1 →
      ∃ g : Pair 2 →ₗ[ℝ] Pair 2,
        (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
        ∀ ω : Pair 2, (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 +
            ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
          ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j) :
    ∃ 𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2),
      (∀ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, Uᴴ * U = 1 → ∃ g ∈ 𝒢,
        ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
      (∀ g ∈ 𝒢, ∀ ω ∈ qubitPairs, g ω ∈ qubitPairs) ∧
      ∀ g ∈ 𝒢, ∀ ω : Pair 2,
        (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 + ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
          ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j := by
  refine ⟨{g | ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, Uᴴ * U = 1 ∧
      (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
        blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
      ∀ ω : Pair 2, dt (g ω) (g ω) = dt ω ω}, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨g, hg1, hg2⟩ := blochPair_conj hU
    exact ⟨g, ⟨U, hU, hg1, hg2⟩, hg1⟩
  · rintro g ⟨U, hU, hUg, -⟩ ω hω
    rw [← conj_image_eq hU hUg]
    exact ⟨ω, hω, rfl⟩
  · rintro g ⟨-, -, -, h⟩
    exact h

/-- The weight of "0 and 0" divided by four, less its constant part, as a linear map. -/
private def poleLin : Pair 2 →ₗ[ℝ] ℝ where
  toFun ω := (ω.1 (Sum.inl ()) + ω.2.1 (Sum.inl ()) + ω.2.2 (Sum.inl ()) (Sum.inl ())) / 4
  map_add' ω ω' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply]
    ring
  map_smul' c ω := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The weight of "0 and 0" divided by four, as a straight-line rule on triples. -/
private def oddsZeroZero : Pair 2 →ᵃ[ℝ] ℝ where
  toFun ω := poleLin ω + 1 / 4
  linear := poleLin
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    ring

/-- **The hypothesis of `measurement_trace_rule` can hold.** The odds of the product measurement
"both read 0", which are a quarter of the weight `weight ω (pole 2) (pole 2)`, form a
straight-line rule on triples with values between 0 and 1 on every two-qubit state. The upper
bound holds because the four weights of "0 and 0", "0 and 1", "1 and 0" and "1 and 1" add up to
four and none is negative. -/
theorem measurement_trace_rule_hypotheses_hold :
    ∃ f : Pair 2 →ᵃ[ℝ] ℝ, (∀ ω ∈ qubitPairs, 0 ≤ f ω ∧ f ω ≤ 1) ∧
      ∀ ω : Pair 2, f ω = weight ω (pole 2) (pole 2) / 4 := by
  have hf : ∀ ω : Pair 2, oddsZeroZero ω = weight ω (pole 2) (pole 2) / 4 := by
    intro ω
    rw [weight_pole_pole]
    change poleLin ω + 1 / 4 = (1 + dt p₀₀ ω) / 4
    simp only [poleLin, LinearMap.coe_mk, AddHom.coe_mk, dt]
    have hs : ∑ i, ∑ j, Matrix.vecMulVec (pole 2) (pole 2) i j * ω.2.2 i j =
        ω.2.2 (Sum.inl ()) (Sum.inl ()) := by
      simp [Matrix.vecMulVec_apply, pole, Fintype.sum_sum_type]
    rw [hs, pole_dotProduct, pole_dotProduct]
    ring
  refine ⟨oddsZeroZero, fun ω hω => ?_, hf⟩
  have hP := weight_nonneg_of_products qubitPairs_products
  have hu : pole 2 ⬝ᵥ pole 2 = 1 := pole_dotProduct_pole
  have hn : -pole 2 ⬝ᵥ -pole 2 = 1 := by rw [neg_dotProduct, dotProduct_neg, neg_neg, hu]
  have hsum : weight ω (pole 2) (pole 2) + weight ω (pole 2) (-pole 2) +
      weight ω (-pole 2) (pole 2) + weight ω (-pole 2) (-pole 2) = 4 := by
    simp only [weight, neg_dotProduct, dotProduct_neg, Matrix.mulVec_neg]
    ring
  rw [hf]
  have h1 := hP ω hω _ _ hu hu
  have h2 := hP ω hω _ _ hu hn
  have h3 := hP ω hω _ _ hn hu
  have h4 := hP ω hω _ _ hn hn
  constructor <;> linarith

/-! ## The whole chain for a pair -/

/-- The length of a triple is kept by a pair of orthogonal changes. -/
private theorem dt_localPair {A B : Matrix (Coord 2) (Coord 2) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) (ω : Pair 2) :
    dt (localPair A B ω) (localPair A B ω) = dt ω ω := by
  have frob : ∀ M : Matrix (Coord 2) (Coord 2) ℝ, ∑ i, ∑ j, M i j * M i j = (M * Mᵀ).trace :=
    fun M => by simp [Matrix.trace, mul_apply]
  simp only [dt, localPair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [orthogonal_dotProduct hA, orthogonal_dotProduct hB, frob (A * ω.2.2 * Bᵀ), frob ω.2.2]
  have e : A * ω.2.2 * Bᵀ * (A * ω.2.2 * Bᵀ)ᵀ = A * (ω.2.2 * ω.2.2ᵀ) * Aᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    calc A * ω.2.2 * Bᵀ * (B * (ω.2.2ᵀ * Aᵀ))
        = A * ω.2.2 * (Bᵀ * B) * (ω.2.2ᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = A * (ω.2.2 * ω.2.2ᵀ) * Aᵀ := by
        rw [hB, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [e, trace_mul_comm (A * (ω.2.2 * ω.2.2ᵀ)) Aᵀ, ← Matrix.mul_assoc Aᵀ A, hA, Matrix.one_mul]

/-- The weight of a locally changed state is the weight of the state for the moved vectors. -/
private theorem weight_localPair (A B : Matrix (Coord 2) (Coord 2) ℝ) (ω : Pair 2)
    (a b : Coord 2 → ℝ) : weight (localPair A B ω) a b = weight ω (Aᵀ *ᵥ a) (Bᵀ *ᵥ b) := by
  have h1 : ∀ (M : Matrix (Coord 2) (Coord 2) ℝ) (u v : Coord 2 → ℝ),
      u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v :=
    fun M u v => by rw [dotProduct_mulVec_swap, dotProduct_comm]
  simp only [weight, localPair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1 A a ω.1, h1 B b ω.2.1, h1 A a]

private theorem flip_transpose :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem F_transpose : 𝔽ᵀ = 𝔽 := by
  rw [aboutPole_transpose, flip_transpose]

private theorem F_mul : 𝔽 * 𝔽 = 1 := by
  have h : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [aboutPole, Matrix.fromBlocks_multiply, h]
  simp [Matrix.fromBlocks_one]

private theorem F_det : Matrix.det 𝔽 = -1 := by
  simp only [aboutPole]
  rw [Matrix.det_fromBlocks_zero₂₁]
  simp [Matrix.det_fin_two]

private theorem F_pole : 𝔽 *ᵥ pole 2 = pole 2 := aboutPole_mulVec_pole _

private theorem F_neg_pole : 𝔽 *ᵥ -pole 2 = -pole 2 := by
  rw [Matrix.mulVec_neg, F_pole]

private theorem FBF_mem {B : Matrix (Coord 2) (Coord 2) ℝ} (hB : B ∈ rotationsThree) :
    𝔽 * B * 𝔽 ∈ rotationsThree := by
  have hB1 := (mem_rotations_iff'.mp hB)
  refine mem_rotations_iff'.mpr ⟨?_, ?_⟩
  · rw [transpose_mul, transpose_mul, F_transpose]
    calc 𝔽 * B * 𝔽 * (𝔽 * (Bᵀ * 𝔽)) = 𝔽 * B * (𝔽 * 𝔽) * Bᵀ * 𝔽 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [F_mul, Matrix.mul_one, Matrix.mul_assoc 𝔽 B, hB1.1, Matrix.mul_one, F_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, F_det, hB1.2]
    norm_num

/-- The rotation by a half turn about the first axis across the pole. -/
private def flipD : Coord 2 → ℝ := Sum.elim (fun _ => -1) ![1, -1]

private theorem flipD_mem : Matrix.diagonal flipD ∈ rotationsThree := by
  have hsq : ∀ i, flipD i * flipD i = 1 := by
    intro i
    rcases i with ⟨⟩ | i
    · simp [flipD]
    · fin_cases i <;> simp [flipD]
  refine mem_rotations_iff'.mpr ⟨?_, ?_⟩
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [show (fun i => flipD i * flipD i) = fun _ => (1 : ℝ) from funext hsq]
    exact Matrix.diagonal_one
  · simp [Matrix.det_diagonal, Fintype.prod_sum_type, Fin.prod_univ_two, flipD]

private theorem flipD_pole : Matrix.diagonal flipD *ᵥ pole 2 = -pole 2 := by
  funext a
  rw [Matrix.mulVec_diagonal]
  rcases a with ⟨⟩ | a
  · simp [flipD, pole]
  · simp [pole]

private theorem p11_of_p00 :
    localPair (Matrix.diagonal flipD) (Matrix.diagonal flipD) p₀₀ =
      ((-pole 2, -pole 2, Matrix.vecMulVec (-pole 2) (-pole 2)) : Pair 2) := by
  simp only [localPair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, flipD_pole]

/-- The mirror of the second chart, as a linear map of triples. -/
local notation "𝕞" => localPair 1 𝔽

private theorem m_m (ω : Pair 2) : 𝕞 (𝕞 ω) = ω := by
  rw [localPair_comp, Matrix.mul_one, F_mul, localPair_one]

private theorem m_image_image (X : Set (Pair 2)) : 𝕞 '' (𝕞 '' X) = X := by
  rw [Set.image_image]
  simp only [m_m, Set.image_id']

private theorem m_p00 : 𝕞 p₀₀ = p₀₀ := by
  simp only [localPair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.one_mulVec, Matrix.one_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, F_pole]

private theorem F_orth : 𝔽ᵀ * 𝔽 = 1 := by rw [F_transpose, F_mul]

private theorem m_len (ω : Pair 2) : dt (𝕞 ω) (𝕞 ω) = dt ω ω :=
  dt_localPair (by rw [Matrix.transpose_one, Matrix.one_mul]) F_orth ω

private theorem weight_m (ω : Pair 2) (a b : Coord 2 → ℝ) :
    weight (𝕞 ω) a b = weight ω a (𝔽 *ᵥ b) := by
  rw [weight_localPair, Matrix.transpose_one, Matrix.one_mulVec, F_transpose]

private def mEquiv : Pair 2 ≃ₗ[ℝ] Pair 2 :=
  LinearEquiv.ofLinearMap 𝕞 𝕞 (LinearMap.ext fun ω => m_m ω) (LinearMap.ext fun ω => m_m ω)

private theorem extremePoints_m (𝒮 : Set (Pair 2)) :
    (𝕞 '' 𝒮).extremePoints ℝ = 𝕞 '' 𝒮.extremePoints ℝ := by
  have h := image_extremePoints (𝕜 := ℝ) mEquiv 𝒮
  exact h.symm

/-- **The pair is two qubits.** This is the whole chain of the pair step, from the axioms'
readings plus the named inputs listed below, assembled from the four files of this step.

Hypotheses on the state set `𝒮`: it is convex; product measurements get nonnegative odds (A5
for each bit, `Turns.Nonneg`); the states that never read `01` or `10` form a bit (A3 for the
pair, `TwoBits.SharedIsBit`); and the product "both read 0" is a state. On the set `𝒢` of
reversible changes, taken as linear maps of triples: each carries `𝒮` onto itself; each keeps a
bilinear form `B` with `B v v > 0` for `v ≠ 0` (Masanes and Mueller, Lemma 2, for a compact
group); `𝒢` holds every pair of local rotations (`hlocG`). This combines the qubit step (A4
for one bit: the reversible changes of a bit are all rotations of its three-dimensional ball;
Masanes and Mueller, Section IV E, cited in `Turns` as `TurnsFromTransitivity`) with locality
(a reversible change of one bit is allowed when the bit is half of a pair, and acts on triples
as `localPair A A'`); neither link is proved in this file. `𝒢` also holds a swap and a CNOT on
the four pole products (`hsc`, the body of `PairLength.SwapAndCnot`, written out: Masanes and
Mueller, Appendix A, Lemma 7, cited); and every extreme state of `𝒮` is the image of "both read
0" under some change in `𝒢` (A4). The other hypotheses are results of `PairPauli`, `PairLocal`
and `PairLength`, restated with the same names; each is a theorem there. Of the inputs, only the
swap and CNOT condition is a cited published result; the form `B`, the linearity of `𝒢`,
`hlocG`, `hG` and `htrans` are further assumptions (see the module docstring).

The changes in `𝒢` are taken to be linear maps of triples (see the module docstring).
`qubitPairs_meets_chain_hypotheses` shows that all hypotheses hold for two qubits.

Conclusion: `𝒮` is the set of two-qubit states, or its image under the mirror of the second
chart is. The mirror reverses one axis across the pole of the second ball; it relabels that
ball's chart and is not a physical change. In the second case every hypothesis is carried
through the mirror, and `states_eq_qubitPairs` applies to the mirrored set. -/
theorem pair_is_two_qubits
    (exists_blochPair_eq : ∀ ω : Pair 2, ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochPair ρ = ω)
    (trace_mul_re : ∀ {ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      ρ.IsHermitian → ρ.trace = 1 → σ.trace = 1 →
      (ρ * σ).trace.re = (1 + ((blochPair ρ).1 ⬝ᵥ (blochPair σ).1 +
        (blochPair ρ).2.1 ⬝ᵥ (blochPair σ).2.1 +
          ∑ i, ∑ j, (blochPair ρ).2.2 i j * (blochPair σ).2.2 i j)) / 4)
    (mem_qubitPairs_iff : ∀ {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      ρ.IsHermitian → ρ.trace = 1 → (blochPair ρ ∈ qubitPairs ↔ ρ.PosSemidef))
    (blochPair_local : ∀ {U V : Matrix (Fin 2) (Fin 2) ℂ}, Uᴴ * U = 1 → Vᴴ * V = 1 →
      ∃ A ∈ Turns.rotationsThree, ∃ B ∈ Turns.rotationsThree,
        ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = Turns.localPair A B (blochPair ρ))
    (pure_eq_local_shared : ∀ {ψ : Fin 2 × Fin 2 → ℂ}, star ψ ⬝ᵥ ψ = 1 →
      ∃ U V : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
        ∃ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 = 1 ∧
          Universal.ketbra ψ ψ = (U ⊗ₖ V) * matchingState a b s * (U ⊗ₖ V)ᴴ)
    (qubitPairs_subset : ∀ {𝒮 : Set (Pair 2)}, Convex ℝ 𝒮 → qubitShared ⊆ 𝒮 →
      (∀ A ∈ Turns.rotationsThree, ∀ B ∈ Turns.rotationsThree, ∀ ω ∈ 𝒮,
        Turns.localPair A B ω ∈ 𝒮) → qubitPairs ⊆ 𝒮)
    (reversible_keeps_length : ∀ {𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)}
      (B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ), (∀ v, v ≠ 0 → 0 < B v v) →
      (∀ g ∈ 𝒢, ∀ u v, B (g u) (g v) = B u v) →
      (∀ A ∈ rotationsThree, ∀ A' ∈ rotationsThree, localPair A A' ∈ 𝒢) →
      ((∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
          g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
            (δ • pole 2, ε • pole 2, Matrix.vecMulVec (δ • pole 2) (ε • pole 2))) ∧
        (∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
          g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
            (ε • pole 2, (ε * δ) • pole 2, Matrix.vecMulVec (ε • pole 2) ((ε * δ) • pole 2)))) →
      ∀ g ∈ 𝒢, ∀ ω : Pair 2,
        (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 +
            ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
          ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j)
    (shared_is_qubit : ∀ {𝒮 : Set (Pair 2)}, Nonneg 𝒮 → SharedIsBit 𝒮 →
      (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
        ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮) →
      ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) ∈ 𝒮 →
      ((-pole 2, -pole 2, Matrix.vecMulVec (-pole 2) (-pole 2)) : Pair 2) ∈ 𝒮 →
      (∀ ω ∈ (sharedBit 𝒮).extremePoints ℝ,
        ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j = 3) →
      sharedBit 𝒮 = qubitShared ∨
        sharedBit 𝒮 = localPair 1 (aboutPole !![1, 0; 0, -1]) '' qubitShared)
    {𝒮 : Set (Pair 2)} (hconv : Convex ℝ 𝒮) (hP : Nonneg 𝒮) (hA3 : SharedIsBit 𝒮)
    (h00 : ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) ∈ 𝒮)
    (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)) (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮)
    (B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ) (hBpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hBinv : ∀ g ∈ 𝒢, ∀ u v, B (g u) (g v) = B u v)
    (hlocG : ∀ A ∈ rotationsThree, ∀ A' ∈ rotationsThree, localPair A A' ∈ 𝒢)
    (hsc : (∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
        g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
          (δ • pole 2, ε • pole 2, Matrix.vecMulVec (δ • pole 2) (ε • pole 2))) ∧
      (∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
        g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
          (ε • pole 2, (ε * δ) • pole 2, Matrix.vecMulVec (ε • pole 2) ((ε * δ) • pole 2))))
    (htrans : ∀ ω ∈ 𝒮.extremePoints ℝ, ∃ g ∈ 𝒢,
      g ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) = ω) :
    𝒮 = qubitPairs ∨ localPair 1 (aboutPole !![1, 0; 0, -1]) '' 𝒮 = qubitPairs := by
  have hlen := reversible_keeps_length B hBpos hBinv hlocG hsc
  have hloc : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮 := by
    intro A hA B' hB' ω hω
    rw [← hG _ (hlocG A hA B' hB')]
    exact ⟨ω, hω, rfl⟩
  have hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮 := by
    intro R hR S hS ω hω
    rw [turn_eq_localPair]
    exact hloc _ (aboutPole_mem_rotations hR) _ (aboutPole_mem_rotations hS) ω hω
  have h11 : ((-pole 2, -pole 2, Matrix.vecMulVec (-pole 2) (-pole 2)) : Pair 2) ∈ 𝒮 := by
    rw [← p11_of_p00]
    exact hloc _ flipD_mem _ flipD_mem _ h00
  have hlen3 := length_of_extreme hP hlen htrans
  rcases shared_is_qubit hP hA3 hL h00 h11 hlen3 with hs | hs
  · left
    exact states_eq_qubitPairs exists_blochPair_eq trace_mul_re mem_qubitPairs_iff
      blochPair_local pure_eq_local_shared qubitPairs_subset hconv hP hs hloc 𝒢 hG hlen htrans
  · right
    -- Carry every hypothesis through the mirror of the second chart.
    have hconv' : Convex ℝ (𝕞 '' 𝒮) := hconv.linear_image _
    have hP' : Nonneg (𝕞 '' 𝒮) := by
      rintro _ ⟨ω, hω, rfl⟩ a b ha hb
      rw [weight_m]
      refine hP ω hω a _ ha ?_
      rw [orthogonal_dotProduct F_orth, hb]
    have hshared' : sharedBit (𝕞 '' 𝒮) = qubitShared := by
      have h : sharedBit (𝕞 '' 𝒮) = 𝕞 '' sharedBit 𝒮 := by
        ext ν
        constructor
        · rintro ⟨⟨ω, hω, rfl⟩, h1, h2⟩
          rw [weight_m, F_neg_pole] at h1
          rw [weight_m, F_pole] at h2
          exact ⟨ω, ⟨hω, h1, h2⟩, rfl⟩
        · rintro ⟨ω, ⟨hω, h1, h2⟩, rfl⟩
          refine ⟨⟨ω, hω, rfl⟩, ?_, ?_⟩
          · rw [weight_m, F_neg_pole]
            exact h1
          · rw [weight_m, F_pole]
            exact h2
      rw [h, hs, m_image_image]
    have hloc' : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, ∀ ω ∈ 𝕞 '' 𝒮,
        localPair A B ω ∈ 𝕞 '' 𝒮 := by
      rintro A hA B' hB' _ ⟨ω, hω, rfl⟩
      refine ⟨localPair A (𝔽 * B' * 𝔽) ω, hloc A hA _ (FBF_mem hB') ω hω, ?_⟩
      rw [localPair_comp, localPair_comp, Matrix.one_mul, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, F_mul, Matrix.one_mul]
    let 𝒢' : Set (Pair 2 →ₗ[ℝ] Pair 2) := (fun g => 𝕞 ∘ₗ g ∘ₗ 𝕞) '' 𝒢
    have hG' : ∀ g ∈ 𝒢', g '' (𝕞 '' 𝒮) = 𝕞 '' 𝒮 := by
      rintro _ ⟨g, hg, rfl⟩
      rw [LinearMap.coe_comp, LinearMap.coe_comp, Set.image_comp, Set.image_comp,
        m_image_image, hG g hg]
    have hlen' : ∀ g ∈ 𝒢', ∀ ω : Pair 2, dt (g ω) (g ω) = dt ω ω := by
      rintro _ ⟨g, hg, rfl⟩ ω
      simp only [LinearMap.comp_apply]
      rw [m_len]
      exact (hlen g hg (𝕞 ω)).trans (m_len ω)
    have htrans' : ∀ ν ∈ (𝕞 '' 𝒮).extremePoints ℝ, ∃ g ∈ 𝒢', g p₀₀ = ν := by
      intro ν hν
      rw [extremePoints_m] at hν
      obtain ⟨ω, hω, rfl⟩ := hν
      obtain ⟨g, hg, rfl⟩ := htrans ω hω
      refine ⟨𝕞 ∘ₗ g ∘ₗ 𝕞, ⟨g, hg, rfl⟩, ?_⟩
      simp only [LinearMap.comp_apply, m_p00]
    exact states_eq_qubitPairs exists_blochPair_eq trace_mul_re mem_qubitPairs_iff
      blochPair_local pure_eq_local_shared qubitPairs_subset hconv' hP' hshared' hloc' 𝒢' hG'
      hlen' htrans'


/-! ## The hypotheses of the whole chain hold for two qubits -/

/-- The dot product of triples, as a bilinear map. -/
private def dtB : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dt
    (fun a b c => by
      simp only [dt, Prod.fst_add, Prod.snd_add, add_dotProduct, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      simp only [dt, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, Matrix.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring)
    (fun a b c => by
      simp only [dt, Prod.fst_add, Prod.snd_add, dotProduct_add, Matrix.add_apply, mul_add,
        Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      simp only [dt, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, Matrix.smul_apply,
        smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]
      ring)

private theorem dt_self_pos {v : Pair 2} (hv : v ≠ 0) : 0 < dt v v := by
  have h1 : 0 ≤ v.1 ⬝ᵥ v.1 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 ≤ v.2.1 ⬝ᵥ v.2.1 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : 0 ≤ ∑ i, ∑ j, v.2.2 i j * v.2.2 i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine lt_of_le_of_ne (by simp only [dt]; linarith) fun h => hv ?_
  have h' : v.1 ⬝ᵥ v.1 + v.2.1 ⬝ᵥ v.2.1 + ∑ i, ∑ j, v.2.2 i j * v.2.2 i j = 0 := h.symm
  have hT : v.2.2 = 0 := by
    ext i j
    have k1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (v.2.2 i j)).mp (by linarith)
      i (Finset.mem_univ _)
    have k2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v.2.2 i j)).mp k1 j
      (Finset.mem_univ _)
    simpa using k2
  exact Prod.ext (dotProduct_self_eq_zero.mp (by linarith))
    (Prod.ext (dotProduct_self_eq_zero.mp (by linarith)) hT)

private theorem kronecker_unitary {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- **The hypotheses of `pair_is_two_qubits` hold for two qubits.** Take for `𝒮` the two-qubit
states, for `𝒢` the changes of triples that act as conjugation by a unitary 4 by 4 matrix, and
for `B` the dot product of triples. The state set is convex, gives nonnegative odds to product
measurements, meets A3 for the pair (`TwoBits.qubitPairs_sharedIsBit`), and contains "both read
0". Each change in `𝒢` carries it onto itself and keeps the dot product, since it keeps length
(`blochPair_conj`, proved in `PairPauli`). Every pair of local rotations is in `𝒢`
(`exists_unitary_of_rotations`, proved in `PairLocal`), the SWAP and CNOT gates give the swap
and CNOT condition (`swapAndCnot_of_gates`, proved in `PairLength`), and every extreme state is
reached from "both read 0" (`extremePoints_qubitPairs`, `exists_unitary_mulVec`, proved in
`PairLocal`). -/
theorem qubitPairs_meets_chain_hypotheses
    (exists_blochPair_eq : ∀ ω : Pair 2, ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochPair ρ = ω)
    (blochPair_conj : ∀ {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}, Uᴴ * U = 1 →
      ∃ g : Pair 2 →ₗ[ℝ] Pair 2,
        (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
        ∀ ω : Pair 2, (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 +
            ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
          ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j)
    (exists_unitary_of_rotations : ∀ {A B : Matrix (Coord 2) (Coord 2) ℝ},
      A ∈ Turns.rotationsThree → B ∈ Turns.rotationsThree →
      ∃ U V : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
        ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
          blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = Turns.localPair A B (blochPair ρ))
    (swapAndCnot_of_gates : ∀ S C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ p q, S p q = if p = q.swap then 1 else 0) →
      (∀ p q, C p q = if p = (q.1, q.2 + q.1) then 1 else 0) →
      Sᴴ * S = 1 ∧ Cᴴ * C = 1 ∧
        ∃ gs gc : Pair 2 →ₗ[ℝ] Pair 2,
          (∀ ρ, blochPair (S * ρ * Sᴴ) = gs (blochPair ρ)) ∧
          (∀ ρ, blochPair (C * ρ * Cᴴ) = gc (blochPair ρ)) ∧
          ((∃ g ∈ ({gs, gc} : Set (Pair 2 →ₗ[ℝ] Pair 2)), ∀ ε δ : ℝ,
              (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
              g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
                (δ • pole 2, ε • pole 2, Matrix.vecMulVec (δ • pole 2) (ε • pole 2))) ∧
            (∃ g ∈ ({gs, gc} : Set (Pair 2 →ₗ[ℝ] Pair 2)), ∀ ε δ : ℝ,
              (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
              g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
                (ε • pole 2, (ε * δ) • pole 2,
                  Matrix.vecMulVec (ε • pole 2) ((ε * δ) • pole 2)))))
    (extremePoints_qubitPairs : ∀ {ω : Pair 2}, ω ∈ qubitPairs.extremePoints ℝ →
      ∃ ψ : Fin 2 × Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ω = blochPair (Universal.ketbra ψ ψ))
    (exists_unitary_mulVec : ∀ {ψ : Fin 2 × Fin 2 → ℂ}, star ψ ⬝ᵥ ψ = 1 →
      ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        Uᴴ * U = 1 ∧ U *ᵥ Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 = ψ) :
    Convex ℝ qubitPairs ∧ Nonneg qubitPairs ∧ SharedIsBit qubitPairs ∧
      ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) ∈ qubitPairs ∧
      ∃ (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)) (B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ),
        (∀ g ∈ 𝒢, g '' qubitPairs = qubitPairs) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
        (∀ g ∈ 𝒢, ∀ u v, B (g u) (g v) = B u v) ∧
        (∀ A ∈ rotationsThree, ∀ A' ∈ rotationsThree, localPair A A' ∈ 𝒢) ∧
        ((∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
            g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
              (δ • pole 2, ε • pole 2, Matrix.vecMulVec (δ • pole 2) (ε • pole 2))) ∧
          (∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
            g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
              (ε • pole 2, (ε * δ) • pole 2,
                Matrix.vecMulVec (ε • pole 2) ((ε * δ) • pole 2)))) ∧
        ∀ ω ∈ qubitPairs.extremePoints ℝ, ∃ g ∈ 𝒢,
          g ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) = ω := by
  set 𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2) := {g | ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
    Uᴴ * U = 1 ∧ ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsHermitian →
      blochPair (U * ρ * Uᴴ) = g (blochPair ρ)} with h𝒢
  have hlen : ∀ g ∈ 𝒢, ∀ ω, dt (g ω) (g ω) = dt ω ω := by
    rintro g ⟨U, hU, hUg⟩ ω
    obtain ⟨g', hg'1, hg'2⟩ := blochPair_conj hU
    obtain ⟨ρ, hρ, -, rfl⟩ := exists_blochPair_eq ω
    rw [← hUg ρ hρ, hg'1 ρ hρ]
    exact hg'2 _
  have hp00 : p₀₀ ∈ qubitPairs := by
    rw [p00_eq_ketbra]
    refine ⟨_, ⟨Universal.ketbra_posSemidef _, ?_⟩, rfl⟩
    rw [Universal.ketbra_trace]
    simp
  obtain ⟨hSu, hCu, gs, gc, hgs, hgc, hsw, hcn⟩ := swapAndCnot_of_gates
    (Matrix.of fun p q => if p = q.swap then 1 else 0)
    (Matrix.of fun p q => if p = (q.1, q.2 + q.1) then 1 else 0) (fun _ _ => rfl)
    (fun _ _ => rfl)
  have hsub : ∀ g ∈ ({gs, gc} : Set (Pair 2 →ₗ[ℝ] Pair 2)), g ∈ 𝒢 := by
    rintro g (rfl | rfl)
    · exact ⟨_, hSu, fun ρ _ => hgs ρ⟩
    · exact ⟨_, hCu, fun ρ _ => hgc ρ⟩
  refine ⟨convex_qubitPairs, weight_nonneg_of_products qubitPairs_products,
    qubitPairs_sharedIsBit, hp00, 𝒢, dtB, ?_, fun v hv => dt_self_pos hv,
    fun g hg u v => dt_map (hlen g hg) u v, ?_, ?_, ?_⟩
  · rintro g ⟨U, hU, hUg⟩
    exact conj_image_eq hU hUg
  · intro A hA A' hA'
    obtain ⟨U, V, hU, hV, hUV⟩ := exists_unitary_of_rotations hA hA'
    exact ⟨U ⊗ₖ V, kronecker_unitary hU hV, hUV⟩
  · obtain ⟨g, hg, hg'⟩ := hsw
    obtain ⟨g2, hg2, hg2'⟩ := hcn
    exact ⟨⟨g, hsub g hg, hg'⟩, ⟨g2, hsub g2 hg2, hg2'⟩⟩
  · intro ω hω
    obtain ⟨ψ, hψ, rfl⟩ := extremePoints_qubitPairs hω
    obtain ⟨U, hU, hUψ⟩ := exists_unitary_mulVec hψ
    obtain ⟨g, hg1, -⟩ := blochPair_conj hU
    refine ⟨g, ⟨U, hU, hg1⟩, ?_⟩
    rw [p00_eq_ketbra, ← hg1 _ (Universal.ketbra_posSemidef _).isHermitian, conj_ketbra, hUψ]

end

end FromAxioms.PairStates
