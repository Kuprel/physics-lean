import FromAxioms.EvaporationEndpoint
import Mathlib.Tactic.Positivity

/-!
# An external reference for the evaporation test

Represent a positive trace-one input by a countable ensemble of unnormalized
vectors on H ⊗ ℂᵈ. The ith component of the nth vector is p n i : H. The
ij block of the density matrix is ∑ n |p n i⟩⟨p n j|. Both Hilbert spaces
can have infinite dimension. We prove convergence of every tested block.
-/

namespace FromAxioms.EvaporationEndpoint
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Φ : H → H → K → K → ℂ} {V : H →ₗᵢ[ℂ] K}

def mass {d : ℕ} (v : Fin d → H) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- Equality of every matrix element of every reference block, with the
same V for all dimensions, inputs and matrix elements. -/
def WithReference (Φ : H → H → K → K → ℂ) (V : H →ₗᵢ[ℂ] K) : Prop :=
  ∀ (d : ℕ) (p : ℕ → Fin d → H), HasSum (fun n => mass (p n)) 1 →
    ∀ (i j : Fin d) (x y : K),
      HasSum (fun n => Φ (p n i) (p n j) x y)
        (∑' n, ⟪x, V (p n i)⟫_ℂ * ⟪V (p n j), y⟫_ℂ)

theorem block_summable {d : ℕ} {p : ℕ → Fin d → H}
    (hp : HasSum (fun n => mass (p n)) 1) (V : H →ₗᵢ[ℂ] K)
    (i j : Fin d) (x y : K) :
    Summable (fun n => ⟪x, V (p n i)⟫_ℂ * ⟪V (p n j), y⟫_ℂ) := by
  apply (hp.summable.mul_left (‖x‖ * ‖y‖)).of_norm_bounded
  intro n
  have le (k : Fin d) : ‖p n k‖ ^ 2 ≤ mass (p n) :=
    Finset.single_le_sum (f := fun k => ‖p n k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hij : ‖p n i‖ * ‖p n j‖ ≤ mass (p n) := by
    nlinarith [le i, le j, sq_nonneg (‖p n i‖ - ‖p n j‖)]
  rw [norm_mul]
  refine (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [V.norm_map, V.norm_map]
  calc
    _ = ‖x‖ * ‖y‖ * (‖p n i‖ * ‖p n j‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hij (by positivity)

theorem extend_to_reference (h : ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ) :
    WithReference Φ V := by
  intro d p hp i j x y
  simp_rw [h]
  exact (block_summable hp V i j x y).hasSum

private theorem left_scale (hc : Channel Φ) (c : ℂ) (ψ χ : H) (x y : K) :
    Φ (c • ψ) χ x y = c * Φ ψ χ x y := by
  obtain ⟨A, hA⟩ := hc.columns χ y
  rw [hA, hA, map_smul, inner_smul_right]

private theorem both_scale (hc : Channel Φ) (c : ℂ) (ψ χ : H) (x y : K) :
    Φ (c • ψ) (c • χ) x y = (c * conj c) * Φ ψ χ x y := by
  rw [left_scale hc, hc.adjoint (c • χ) ψ y x, left_scale hc,
    map_mul, ← hc.adjoint χ ψ y x, mul_assoc]

private theorem zero_left (hc : Channel Φ) (χ : H) (x y : K) : Φ 0 χ x y = 0 := by
  obtain ⟨A, hA⟩ := hc.columns χ y
  simp [hA]

/-- Only the 01 output block on normalized pure inputs with a qubit
reference. The two components need not be orthogonal. -/
def TwoLevel (Φ : H → H → K → K → ℂ) (V : H →ₗᵢ[ℂ] K) : Prop :=
  ∀ ψ χ : H, ‖ψ‖ ^ 2 + ‖χ‖ ^ 2 = 1 →
    ∀ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ

theorem test_two_level (hc : Channel Φ) (hr : WithReference Φ V) : TwoLevel Φ V := by
  intro ψ χ hnorm x y
  let p (n : ℕ) (i : Fin 2) := if n = 0 then (if i = 0 then ψ else χ) else 0
  have hp : HasSum (fun n => mass (p n)) 1 := by
    have h0 : mass (p 0) = 1 := by simpa [mass, Fin.sum_univ_two, p] using hnorm
    rw [← h0]
    exact hasSum_single 0 (fun n hn => by simp [mass, p, hn])
  have h := (hr 2 p hp 0 1 x y).tsum_eq
  rw [tsum_eq_single 0 (by intro n hn; simp [p, hn, zero_left hc]),
    tsum_eq_single 0 (by intro n hn; simp [p, hn])] at h
  simpa [p] using h

/-- Rescale the probe to recover the action on every |ψ⟩⟨χ|. -/
theorem two_level_iff (hc : Channel Φ) :
    TwoLevel Φ V ↔ ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ := by
  refine ⟨?_, fun h ψ χ _ => h ψ χ⟩
  intro hr ψ χ x y
  by_cases hz : ψ = 0
  · simp [hz, zero_left hc]
  have ht : 0 < ‖ψ‖ ^ 2 + ‖χ‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hz)) (sq_nonneg _)
  let c := (Real.sqrt (‖ψ‖ ^ 2 + ‖χ‖ ^ 2) : ℂ)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 ht).ne')
  have hp : ‖c • ψ‖ ^ 2 + ‖c • χ‖ ^ 2 = 1 := by
    have hs : ‖c‖ ^ 2 = (‖ψ‖ ^ 2 + ‖χ‖ ^ 2)⁻¹ := by
      unfold c
      rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt ht.le]
    rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, hs, inv_mul_cancel₀ ht.ne']
  have h := hr _ _ hp x y
  rw [both_scale hc, map_smul, map_smul, inner_smul_right, inner_smul_left,
    mul_mul_mul_comm] at h
  have hc1 : conj c ≠ 0 := by simpa using hc0
  exact mul_left_cancel₀ (mul_ne_zero hc0 hc1) h

theorem reference_iff (hc : Channel Φ) :
    WithReference Φ V ↔ ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ :=
  ⟨fun hr => (two_level_iff hc).1 (test_two_level hc hr), extend_to_reference⟩

theorem qubit_suffices (hc : Channel Φ) : TwoLevel Φ V ↔ WithReference Φ V :=
  (two_level_iff hc).trans (reference_iff hc).symm

end
end FromAxioms.EvaporationEndpoint
