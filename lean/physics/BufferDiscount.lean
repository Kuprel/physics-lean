import physics.RegionEntropy

/-!
# The entropy of a region given a buffer around it

For a gapped ground state, `2 S(X | T) ≤ S(X) + error` when `T` surrounds the region `X`.
One norm of a product of filters is bounded from above by the gap and from below by the
entropies, and strong subadditivity compares the two.

Adapted from QICLean, Apache License 2.0. See `licenses/NOTICE` for the source files and the changes.
-/

section

open Complex Matrix
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace Theory.Buffer

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {k : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The filters of a prefix of length `k + 1` before the last one form the prefix of length
`k`. -/
theorem chainList_lt_last (D : ℕ → Finset V)
    (K : (i : Fin (k + 1)) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ) :
    chainList D K (· < Fin.last k) =
      chainList D (fun i : Fin k ↦ K i.castSucc) (fun _ ↦ True) := by
  unfold chainList
  rw [List.finRange_succ_last, List.filter_append, List.filter_map]
  have h1 : (List.finRange k).filter ((fun i ↦ decide (i < Fin.last k)) ∘ Fin.castSucc) =
      (List.finRange k).filter (fun _ ↦ decide True) := by
    refine List.filter_congr fun i _ ↦ ?_
    simp [Fin.castSucc_lt_last]
  rw [h1]
  simp

omit [Fintype V] [DecidableEq V] in
/-- No filter of a prefix comes after its last one. -/
theorem chainList_last_lt (D : ℕ → Finset V)
    (K : (i : Fin (k + 1)) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ) :
    chainList D K (Fin.last k < ·) = [] := by
  unfold chainList
  simp [List.filter_eq_nil_iff, Fin.le_last]

/-- **Splitting off the last filter.** -/
theorem liftProd_chainList_succ (D : ℕ → Finset V)
    (K : (i : Fin (k + 1)) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ) :
    liftProd (chainList D K fun _ ↦ True) =
      Theory.Sites.place (D k) (K (Fin.last k)) *
        liftProd (chainList D (fun i : Fin k ↦ K i.castSucc) fun _ ↦ True) := by
  rw [chainList_eq_split D K (Fin.last k), chainList_last_lt, chainList_lt_last,
    List.nil_append, liftProd_cons]
  rfl

/-- **One step of the first norm comparison.** Let `ψ = L_k ⋯ L_0 Ω` with Hermitian last
filter, and suppose its normalization has overlap at least `s` with `Ω` and the output of
the first `k` filters has norm at most `N`. Then `s ‖ψ‖ ≤ ‖L_k Ω‖ N`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 443–475. -/
theorem mul_norm_le_of_overlap (D : ℕ → Finset V)
    (K : (i : Fin (k + 1)) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ)
    (hherm : (K (Fin.last k)).IsHermitian) (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) {s N : ℝ}
    (hov : s ≤ ‖⟪Ω, ((‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖⁻¹ : ℝ) : ℂ) •
      toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω⟫_ℂ‖)
    (hN : ‖toEuclideanLin (liftProd (chainList D (fun i : Fin k ↦ K i.castSucc)
      fun _ ↦ True)) Ω‖ ≤ N) :
    s * ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤
      ‖toEuclideanLin (Theory.Sites.place (D k) (K (Fin.last k))) Ω‖ * N := by
  set ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
  set L := Theory.Sites.place (D k) (K (Fin.last k))
  set Y := toEuclideanLin (liftProd (chainList D (fun i : Fin k ↦ K i.castSucc)
    fun _ ↦ True)) Ω
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  rcases eq_or_ne ψ 0 with hψ | hψ
  · rw [hψ, norm_zero, mul_zero]; positivity
  have hψY : ψ = toEuclideanLin L Y := by
    simp only [ψ, Y, L, liftProd_chainList_succ D K, toEuclideanLin_mul_apply]
  have hLh : Lᴴ = L := by rw [← Theory.Sites.place_conjTranspose, hherm.eq]
  have hov' : s * ‖ψ‖ ≤ ‖⟪Ω, ψ⟫_ℂ‖ := by
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      at hov
    have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    calc s * ‖ψ‖ ≤ ‖ψ‖⁻¹ * ‖⟪Ω, ψ⟫_ℂ‖ * ‖ψ‖ := by gcongr
      _ = ‖⟪Ω, ψ⟫_ℂ‖ := by field_simp
  have hinner : ⟪Ω, ψ⟫_ℂ = ⟪toEuclideanLin L Ω, Y⟫_ℂ := by
    rw [hψY, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hLh]
  calc s * ‖ψ‖ ≤ ‖⟪Ω, ψ⟫_ℂ‖ := hov'
    _ = ‖⟪toEuclideanLin L Ω, Y⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖toEuclideanLin L Ω‖ * ‖Y‖ := norm_inner_le_norm _ _
    _ ≤ ‖toEuclideanLin L Ω‖ * N := by gcongr

/-- The optimal output norm `N_k` of feasible filters on the first `k` regions, with floors
`f_j` and weights `a_j`. -/
noncomputable def chainOptimum (D : ℕ → Finset V) (f a : ℕ → ℝ) (k : ℕ)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) : ℝ :=
  sSup
      ((fun K : (i : Fin k) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ ↦
    ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖) ''
      {K | ∀ j : Fin k, IsFeasibleFilter (f j) (a j) (K j)})

/-- With no filters the optimum is `‖Ω‖`. -/
theorem chainOptimum_zero (D : ℕ → Finset V) (f a : ℕ → ℝ)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) : chainOptimum D f a 0 Ω = ‖Ω‖ := by
  have hset :
      {K : (i : Fin 0) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ |
      ∀ j : Fin 0, IsFeasibleFilter (f j) (a j) (K j)} = Set.univ :=
    Set.eq_univ_of_forall fun K j ↦ j.elim0
  have hK : ∀ K : (i : Fin 0) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ = ‖Ω‖ := fun K ↦ by
    simp [chainList, toLpLin_one]
  rw [chainOptimum, hset, Set.image_univ]
  have : Set.range (fun K : (i : Fin 0) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ ↦ ‖toEuclideanLin
          (liftProd (chainList D K fun _ ↦ True)) Ω‖) =
      {‖Ω‖} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, hK]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun j ↦ j.elim0, h.symm⟩⟩
  rw [this, csSup_singleton]

/-- **The optimum is attained.** Under the dimension conditions there is a feasible family
whose output norm equals `N_k` and dominates every feasible family. -/
theorem exists_eq_chainOptimum (D : ℕ → Finset V) (f a : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (ha : ∀ j, 0 ≤ a j)
        (hne : ∀ j : Fin k, Nonempty (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)))
    (hcard : ∀ j : Fin k, Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j ≤ 1)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ∃ K : (i : Fin k) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j : Fin k, IsFeasibleFilter (f j) (a j) (K j)) ∧
      ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ = chainOptimum D f a k Ω ∧
      ∀ K' : (i : Fin k) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
          (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
        (∀ j : Fin k, IsFeasibleFilter (f j) (a j) (K' j)) →
        ‖toEuclideanLin (liftProd (chainList D K' fun _ ↦ True)) Ω‖ ≤
          ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ := by
  obtain ⟨K, hK, hmax⟩ := exists_max_feasible_chain D (fun j : Fin k ↦ f j) (fun j ↦ a j)
    (fun j ↦ hf j) (fun j ↦ ha j) hne hcard Ω
  refine ⟨K, hK, ?_, hmax⟩
  set M := ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖
  refine le_antisymm (le_csSup ⟨M, ?_⟩ ⟨K, hK, rfl⟩) (csSup_le ⟨_, K, hK, rfl⟩ ?_)
  · rintro x ⟨K', hK', rfl⟩
    exact hmax K' hK'
  · rintro x ⟨K', hK', rfl⟩
    exact hmax K' hK'

/-- **Telescoping.** If `s N_{k+1} ≤ x_k N_k` for every `k < m` with `s, x_k ≥ 0`, then
`s^m N_m ≤ N_0 ∏_{k<m} x_k`. -/
theorem pow_mul_le_prod_of_step {N x : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hx : ∀ k, 0 ≤ x k) :
    ∀ {m : ℕ}, (∀ k < m, s * N (k + 1) ≤ x k * N k) →
      s ^ m * N m ≤ N 0 * ∏ k ∈ Finset.range m, x k
  | 0, _ => by simp
  | m + 1, h => by
    have ih := pow_mul_le_prod_of_step hs hx fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    calc s ^ (m + 1) * N (m + 1) = s ^ m * (s * N (m + 1)) := by ring
      _ ≤ s ^ m * (x m * N m) :=
        mul_le_mul_of_nonneg_left (h m (Nat.lt_succ_self m)) (pow_nonneg hs m)
      _ = x m * (s ^ m * N m) := by ring
      _ ≤ x m * (N 0 * ∏ k ∈ Finset.range m, x k) := mul_le_mul_of_nonneg_left ih (hx m)
      _ = N 0 * ∏ k ∈ Finset.range (m + 1), x k := by
        rw [Finset.prod_range_succ]; ring

/-- **Overlap from the gap.** If `H - E₀ ≥ Δ (1 - |Ω⟩⟨Ω|)` with `Δ > 0`, then a unit vector
`φ` with `Re ⟨φ, H φ⟩ - E₀ ≤ E` satisfies `|⟨Ω, φ⟩|² ≥ 1 - E/Δ`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 443–445. -/
theorem sq_norm_inner_ge_of_gap {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}
    {E₀ Δ E : ℝ} {Ω φ : EuclideanSpace ℂ m} (hΔ : 0 < Δ)
    (hgap : (H - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    (hφ : ‖φ‖ = 1) (hE : (⟪φ, toEuclideanLin H φ⟫_ℂ).re - E₀ ≤ E) :
    1 - E / Δ ≤ ‖⟪Ω, φ⟫_ℂ‖ ^ 2 := by
  have h := hgap.gap_le φ
  rw [hφ, one_pow, mul_one] at h
  have h2 : 1 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2 ≤ E / Δ := by
    rw [le_div_iff₀ hΔ]; nlinarith
  linarith

/-- Every feasible family has output norm at most the optimum. -/
theorem norm_le_chainOptimum (D : ℕ → Finset V) (f a : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (ha : ∀ j, 0 ≤ a j)
        (hne : ∀ j : Fin k, Nonempty (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)))
    (hcard : ∀ j : Fin k, Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j ≤ 1)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v)))
    {K : (i : Fin k) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ}
    (hK : ∀ j : Fin k, IsFeasibleFilter (f j) (a j) (K j)) :
    ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤ chainOptimum D f a k Ω := by
  obtain ⟨K₀, -, heq, hmax⟩ := exists_eq_chainOptimum D f a hf ha hne hcard Ω
  exact heq ▸ hmax K hK

/-- The gap and an energy estimate for the actual optimizing prefix imply the
successor norm comparison. The budget may be any real number; the statement does
not divide by the square root. Source: area-law manuscript, `02-initial.tex`,
lines 443–475. The proof extracts the corresponding existing prefix argument. -/
private theorem sqrt_mul_chainOptimum_succ_le_of_max_energy
    (D : ℕ → Finset V) (f a : ℕ → ℝ)
    (hf : ∀ j, 0 < f j) (ha : ∀ j, 0 ≤ a j)
    (hcard : ∀ j, Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1)
    {H : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {E₀ Δ E : ℝ}
    (hΔ : 0 < Δ)
    (hgap : (H - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    (henergy : ∀ K : (i : Fin (k + 1)) →
        Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
            (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j : Fin (k + 1), IsFeasibleFilter (f j) (a j) (K j)) →
      (∀ K' : (i : Fin (k + 1)) →
          Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
              (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
        (∀ j : Fin (k + 1), IsFeasibleFilter (f j) (a j) (K' j)) →
        ‖toEuclideanLin (liftProd (chainList D K' fun _ ↦ True)) Ω‖ ≤
          ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖) →
      let ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
      let φ := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      (⟪φ, toEuclideanLin H φ⟫_ℂ).re - E₀ ≤ E)
    {x : ℝ}
    (hx : ∀ L, IsFeasibleFilter (f k) (a k) L →
      ‖toEuclideanLin (Theory.Sites.place (D k) L) Ω‖ ≤ x) :
    √(1 - E / Δ) * chainOptimum D f a (k + 1) Ω ≤
      x * chainOptimum D f a k Ω := by
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hcoord : WithLp.ofLp Ω ≠ 0 := by
    exact fun h0 ↦ hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp hcoord
  have hne : ∀ j : ℕ, Nonempty (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) := fun j ↦
      ⟨fun v ↦ σ₀ v⟩
  obtain ⟨K, hK, hKeq, hmax⟩ := exists_eq_chainOptimum (k := k + 1) D f a (fun j ↦ (hf j).le)
    (fun j ↦ ha j) (fun j ↦ hne j) (fun j ↦ (hcard j).le) Ω
  set ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
  have hψ : ψ ≠ 0 := toEuclideanLin_liftProd_chainList_ne_zero D (f := fun j : Fin (k + 1) ↦ f j)
    (fun j ↦ hf j) hK _ hΩ0
  have hφ : ‖(((‖ψ‖⁻¹ : ℝ)) : ℂ) • ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ)]
  have hen := henergy K hK hmax
  have hov2 := sq_norm_inner_ge_of_gap hΔ hgap hφ hen
  have hov : √(1 - E / Δ) ≤ ‖⟪Ω, (((‖ψ‖⁻¹ : ℝ)) : ℂ) • ψ⟫_ℂ‖ := by
    calc √(1 - E / Δ) ≤ √(‖⟪Ω, (((‖ψ‖⁻¹ : ℝ)) : ℂ) • ψ⟫_ℂ‖ ^ 2) := Real.sqrt_le_sqrt hov2
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  have hN : ‖toEuclideanLin (liftProd (chainList D (fun i : Fin k ↦ K i.castSucc)
      fun _ ↦ True)) Ω‖ ≤ chainOptimum D f a k Ω :=
    norm_le_chainOptimum D f a (fun j ↦ (hf j).le) (fun j ↦ ha j) (fun j ↦ hne j)
      (fun j ↦ (hcard j).le) Ω fun j ↦ hK j.castSucc
  have hNk : 0 ≤ chainOptimum D f a k Ω := (norm_nonneg _).trans hN
  have hstep := mul_norm_le_of_overlap D K ((hK (Fin.last k)).posDef (hf k)).1 Ω hov hN
  rw [← hKeq]
  calc √(1 - E / Δ) * ‖ψ‖ ≤ ‖toEuclideanLin (Theory.Sites.place (D k) (K (Fin.last k))) Ω‖ *
        chainOptimum D f a k Ω := hstep
    _ ≤ x * chainOptimum D f a k Ω := by
        gcongr
        exact hx _ (hK (Fin.last k))

/-- If the quadratic energy budget with coefficient `κ ≥ 1` is at most `E`, the optimal
prefix norms satisfy `√(1 - E/Δ) N_{k+1} ≤ x N_k`. The energy estimate is applied to the
same maximizing family that defines `N_{k+1}`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 443–475; TNLean
one-dimensional note, `part1_arealaw.tex`, `eq:energy`, lines 517–522. -/
theorem sqrt_mul_chainOptimum_succ_le_quadratic (D : ℕ → Finset V) (hD : ∀ i j, i ≤ j → D i ⊆ D j)
    (f a : ℕ → ℝ) (hf : ∀ j, 0 < f j) (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2)
    (hcard : ∀ j, Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1)
    {ι : Type*} [Fintype ι] (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (S i))
        (hherm : ∀ i, (h i).IsHermitian)
    {c₀ : ℝ} (hnorm : ∀ i, ‖h i‖ ≤ c₀)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ D j) ∧ ∃ v ∈ S i, v ∉ D j) →
      ((∃ v ∈ S i, v ∈ D j') ∧ ∃ v ∈ S i, v ∉ D j') → j = j')
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {E : ℝ} (hE : ∑ j ∈ Finset.range (k + 1),
      κ * a j ^ 2 * ∑ i ∈ Theory.Sites.crossingTerms S (D j), supportDim n (S i) ^ 2 * c₀ ≤ E)
    {x : ℝ}
    (hx : ∀ L, IsFeasibleFilter (f k) (a k) L → ‖toEuclideanLin (Theory.Sites.place (D k) L) Ω‖ ≤ x) :
    √(1 - E / Δ) * chainOptimum D f a (k + 1) Ω ≤ x * chainOptimum D f a k Ω := by
  refine sqrt_mul_chainOptimum_succ_le_of_max_energy D f a hf (fun j ↦ (ha j).le)
    hcard hΩ hΔ hgap ?_ hx
  intro K hK hmax
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hcoord : WithLp.ofLp Ω ≠ 0 :=
    fun h0 ↦ hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp hcoord
  have hsingle' : ∀ i, ∀ j ∈ splitIndices (S i) D (k + 1),
      ∀ j' ∈ splitIndices (S i) D (k + 1), j = j' :=
    fun i j hj j' hj' ↦
      Fin.ext (hsingle i j j' (mem_splitIndices.mp hj) (mem_splitIndices.mp hj'))
  have hen := re_inner_sub_le_of_max_sharp D (fun i j hij ↦ hD i j hij)
    (fun j ↦ f j) (fun j ↦ a j) (fun j ↦ hf j) (fun j ↦ ha j)
    (fun j ↦ by linarith [ha2 j]) (fun j ↦ hcard j) K hK hΩ0 σ₀ hmax
    h S hsupp hherm hnorm hsingle' heig
  have hn : ∀ v, 1 ≤ n v := fun v ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hv := σ₀ v
    rw [h0] at hv
    exact hv.elim0
  suffices hbound :
      (∑ j : Fin (k + 1), a j ^ 2 *
        ∑ i ∈ Theory.Sites.crossingTerms S (D j),
          Fintype.card (Theory.Sites.InnerConfig n (D j) (S i)) ^ 2 * c₀) ≤
      ∑ j : Fin (k + 1), κ * a j ^ 2 *
        ∑ i ∈ Theory.Sites.crossingTerms S (D j), supportDim n (S i) ^ 2 * c₀ by
    have hen' := hen.trans hbound
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ κ * a j ^ 2 *
      ∑ i ∈ Theory.Sites.crossingTerms S (D j), supportDim n (S i) ^ 2 * c₀)] at hen'
    exact hen'.trans hE
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hc₀ : 0 ≤ c₀ := (norm_nonneg (h i)).trans (hnorm i)
  have hdim : (Fintype.card (Theory.Sites.InnerConfig n (D j) (S i)) : ℝ) ^ 2 ≤
      supportDim n (S i) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left (Theory.Sites.card_innerConfig_le (fun v _ ↦ hn v)) 2
  calc
    a j ^ 2 * (Fintype.card (Theory.Sites.InnerConfig n (D j) (S i)) ^ 2 * c₀)
      ≤ a j ^ 2 * (supportDim n (S i) ^ 2 * c₀) := by gcongr
    _ ≤ κ * a j ^ 2 * (supportDim n (S i) ^ 2 * c₀) := by
      simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hκ
        (mul_nonneg (sq_nonneg (a j)) (mul_nonneg (sq_nonneg (supportDim n (S i) : ℝ)) hc₀))

/-- A common quadratic energy budget with coefficient `κ ≥ 1` bounds every prefix.
Iterating the successor comparison gives `√(1 - E/Δ)^m N_m ≤ ∏_{j<m} x_j`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 443–495; TNLean
one-dimensional note, `part1_arealaw.tex`, `eq:energy`, lines 517–522. -/
theorem pow_sqrt_mul_chainOptimum_le_quadratic (D : ℕ → Finset V) (hD : ∀ i j, i ≤ j → D i ⊆ D j)
    (f a : ℕ → ℝ) (hf : ∀ j, 0 < f j) (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2)
    (hcard : ∀ j, Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1)
    {ι : Type*} [Fintype ι] (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (S i))
        (hherm : ∀ i, (h i).IsHermitian)
    {c₀ : ℝ} (hnorm : ∀ i, ‖h i‖ ≤ c₀)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ D j) ∧ ∃ v ∈ S i, v ∉ D j) →
      ((∃ v ∈ S i, v ∈ D j') ∧ ∃ v ∈ S i, v ∉ D j') → j = j')
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {m : ℕ} {E : ℝ} (hE : ∑ j ∈ Finset.range m,
      κ * a j ^ 2 * ∑ i ∈ Theory.Sites.crossingTerms S (D j), supportDim n (S i) ^ 2 * c₀ ≤ E)
    {x : ℕ → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx : ∀ k < m, ∀ L, IsFeasibleFilter (f k) (a k) L →
      ‖toEuclideanLin (Theory.Sites.place (D k) L) Ω‖ ≤ x k) :
    √(1 - E / Δ) ^ m * chainOptimum D f a m Ω ≤ ∏ k ∈ Finset.range m, x k := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hterm : ∀ j, 0 ≤ κ * a j ^ 2 *
      ∑ i ∈ Theory.Sites.crossingTerms S (D j), supportDim n (S i) ^ 2 * c₀ := fun j ↦ by
    have : ∀ i, 0 ≤ (supportDim n (S i) : ℝ) ^ 2 * c₀ := fun i ↦
      mul_nonneg (by positivity) ((norm_nonneg _).trans (hnorm i))
    have := Finset.sum_nonneg fun i (_ : i ∈ Theory.Sites.crossingTerms S (D j)) ↦ this i
    positivity
  have h := pow_mul_le_prod_of_step (N := fun k ↦ chainOptimum D f a k Ω) (Real.sqrt_nonneg _)
    hx0 (m := m) fun k hk ↦ sqrt_mul_chainOptimum_succ_le_quadratic D hD f a hf ha ha2 hcard hΩ
      h S hsupp hherm hnorm hsingle hΔ heig hgap hκ
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk)
        fun j _ _ ↦ hterm j).trans hE) (hx k hk)
  simpa [chainOptimum_zero, hΩ] using h

/-- The eigenvalues of a feasible filter at a positive floor are nonnegative and their
`2/a`-th powers sum to one. -/
theorem IsFeasibleFilter.eigenvalues {m : Type*} [Fintype m] [DecidableEq m] {f a : ℝ}
    (hf : 0 < f) (ha : 0 < a) {L : Matrix m m ℂ} (hL : IsFeasibleFilter f a L)
    (hH : L.IsHermitian) :
    (∀ j, 0 ≤ hH.eigenvalues j) ∧ ∑ j, hH.eigenvalues j ^ (2 / a) = 1 := by
  set W : Matrix m m ℂ := ↑hH.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hLeq : L = W * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Wᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [W, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  obtain ⟨x, hx, hxs, hkx⟩ := hL.of_common_basis hf ha hW hLeq
  have hxpos : ∀ i, 0 < x i := fun i ↦ hf.trans_le (hx i)
  refine ⟨fun j ↦ hkx j ▸ Real.rpow_nonneg (hxpos j).le _, ?_⟩
  rw [← hxs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hkx, ← Real.rpow_mul (hxpos j).le, show a / 2 * (2 / a) = 1 by field_simp, Real.rpow_one]

/-- Applying an operator commutes with passing to cut coordinates. -/
theorem cutVector_toEuclideanLin (B : Finset V) (Y : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (Ψ : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    Theory.Sites.cutVector B (toEuclideanLin Y Ψ) = toEuclideanLin (Theory.Sites.cutOperator B Y)
        (Theory.Sites.cutVector B Ψ) := by
  ext x
  simp only [toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
  exact (Equiv.sum_comp (Theory.Sites.cutEquiv (fun v ↦ Fin (n v)) B).symm _).symm

/-- **The filter norm bound on a region.** Let `H = ∑_i h_i` and `Ψ` be as in Lemma 3.1, and let
`L` be a feasible filter on a region `B` with floor `f > 0` and weight `0 < a ≤ 1/2` such that
`a/(1-a)` is admissible for the cut `B`. Then
`‖L Ψ‖² ≤ exp (-a S(ρ_{Ψ,B}) + 1024 e ϑ ℬ_B a²)`, `ϑ = c₀/g₀`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 476–487. -/
theorem norm_localLift_sq_le_exp {ι : Type*} [Fintype ι]
    {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {D : ι → Finset V} {c₀ E₀ g₀ : ℝ}
    {Ψ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (D i))
    (hherm : ∀ i, (h i).IsHermitian) (hc₀ : 0 ≤ c₀) (hnorm : ∀ i, ‖h i‖ ≤ c₀) (hΨ : ‖Ψ‖ = 1)
    (hg₀ : 0 < g₀) (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (g₀ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef)
    {B : Finset V} {f a : ℝ} (hf : 0 < f) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    {L : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) B)
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) B) ℂ} (hL : IsFeasibleFilter f a L)
    (hu : a / (1 - a) ≤
      tailRadius (c₀ / g₀) (Theory.Sites.cutLogBudget D n B)) :
    ‖toEuclideanLin (Theory.Sites.place B L) Ψ‖ ^ 2 ≤
      Real.exp
          (-a * vonNeumannEntropy (Theory.Sites.regionState Ψ B)
          (Theory.Sites.regionState_isHermitian B Ψ) +
        1024 * Real.exp 1 * (c₀ / g₀) *
          Theory.Sites.cutLogBudget D n B * a ^ 2) := by
  have ha1 : a < 1 := by linarith
  have h1a : 0 < 1 - a := by linarith
  set ρ := Theory.Sites.regionState Ψ B
  have hρ := Theory.Sites.regionState_isHermitian B Ψ
  have hρdef : partialTraceRight (vecMulVec (WithLp.ofLp (Theory.Sites.cutVector B Ψ))
      (star (WithLp.ofLp (Theory.Sites.cutVector B Ψ)))) = ρ :=
    (Theory.Sites.regionState_eq_partialTraceRight_cutVector B Ψ).symm
  have hH : L.IsHermitian := (hL.posDef hf).1
  obtain ⟨hLnn, hL1⟩ := hL.eigenvalues hf ha hH
  have hnormeq : ‖toEuclideanLin (Theory.Sites.place B L) Ψ‖ =
      ‖toEuclideanLin (L ⊗ₖ (1 : Matrix ((v : {v // v ∉ B}) → Fin (n v))
        ((v : {v // v ∉ B}) → Fin (n v)) ℂ)) (Theory.Sites.cutVector B Ψ)‖ := by
    rw [← norm_cutVector B, cutVector_toEuclideanLin, Theory.Sites.cutOperator_place]
  have hΨ' : ‖Theory.Sites.cutVector B Ψ‖ = 1 := by rw [norm_cutVector, hΨ]
  have hp : ∀ i, 0 ≤ hρ.eigenvalues i := (Theory.Sites.regionState_posSemidef B Ψ).eigenvalues_nonneg
  have hs := sum_eigenvalues_partialTraceRight_eq_one hΨ' hρdef hρ
  have hM := surprisalMoment_pos hp hs (-a / (1 - a))
  have hrpow := norm_kronecker_one_apply_sq_le_rpow hH hLnn ha ha1 hL1 (Ψ := Theory.Sites.cutVector B Ψ)
    (ρ := ρ) hρdef hρ
  have hmom := log_surprisalMoment_cut_le hsupp hherm hc₀ hnorm hΨ hg₀ heig hgap
    (B := B) (ρ := ρ) hρdef hρ (u := -a / (1 - a)) (by
      rw [abs_div, abs_neg, abs_of_pos ha, abs_of_pos h1a]; exact hu)
  have hK : 0 ≤ Real.exp 1 * (c₀ / g₀) *
      Theory.Sites.cutLogBudget D n B := by
    have := one_le_cutLogBudget (Theory.Sites.crossingTerms D B) (supportDim n ∘ D)
    have : 0 ≤ c₀ / g₀ := div_nonneg hc₀ hg₀.le
    positivity
  rw [hnormeq]
  refine hrpow.trans ((rpow_one_sub_le_exp_of_log_le (S := vonNeumannEntropy ρ hρ) hM hK ha
    ha2 ?_).trans_eq ?_)
  · refine hmom.trans_eq ?_
    ring
  · congr 1
    ring

end Theory.Buffer

end

section

open Complex Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Theory.Buffer

section Pow

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The complex power `W diag(e^{z log l}) W*`. -/
noncomputable def specPow (W : Matrix m m ℂ) (l : m → ℝ) (z : ℂ) : Matrix m m ℂ :=
  W * diagonal (fun k ↦ Complex.exp (z * Real.log (l k))) * Wᴴ

theorem specPow_zero {W : Matrix m m ℂ} (hW' : W * Wᴴ = 1) (l : m → ℝ) :
    specPow W l 0 = 1 := by
  simp [specPow, hW']

theorem specPow_one (W : Matrix m m ℂ) {l : m → ℝ} (hl : ∀ k, 0 < l k) :
    specPow W l 1 = W * diagonal (fun k ↦ (l k : ℂ)) * Wᴴ := by
  have h : (fun k ↦ Complex.exp (1 * Real.log (l k))) = fun k ↦ (l k : ℂ) :=
    funext fun k ↦ by rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hl k)]
  simp only [specPow, h]

theorem specPow_add {W : Matrix m m ℂ} (hW : Wᴴ * W = 1) (l : m → ℝ) (z w : ℂ) :
    specPow W l (z + w) = specPow W l z * specPow W l w := by
  have hd : diagonal (fun k ↦ Complex.exp ((z + w) * Real.log (l k))) =
      diagonal (fun k ↦ Complex.exp (z * Real.log (l k))) *
        diagonal (fun k ↦ Complex.exp (w * Real.log (l k))) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    rw [← Complex.exp_add, add_mul]
  calc specPow W l (z + w)
      = W * (diagonal (fun k ↦ Complex.exp (z * Real.log (l k))) * (Wᴴ * W) *
          diagonal (fun k ↦ Complex.exp (w * Real.log (l k)))) * Wᴴ := by
        rw [hW, Matrix.mul_one, ← hd, specPow]
    _ = specPow W l z * specPow W l w := by simp only [specPow, Matrix.mul_assoc]

theorem specPow_conjTranspose (W : Matrix m m ℂ) (l : m → ℝ) (z : ℂ) :
    (specPow W l z)ᴴ = specPow W l (conj z) := by
  simp only [specPow, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 3
  funext k
  simp [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- The imaginary powers are unitary. -/
theorem specPow_conjTranspose_mul_self {W : Matrix m m ℂ} (hW : Wᴴ * W = 1)
    (hW' : W * Wᴴ = 1) (l : m → ℝ) (y : ℝ) :
    (specPow W l (y * I))ᴴ * specPow W l (y * I) = 1 := by
  rw [specPow_conjTranspose, ← specPow_add hW, map_mul, Complex.conj_ofReal, Complex.conj_I]
  convert specPow_zero hW' l using 2
  ring

/-- The complex power is differentiable, with derivative `W diag(log l · e^{z log l}) W*`. -/
theorem hasDerivAt_specPow (W : Matrix m m ℂ) (l : m → ℝ) (z : ℂ) :
    HasDerivAt (specPow W l)
      (W * diagonal (fun k ↦ (Real.log (l k) : ℂ) * Complex.exp (z * Real.log (l k))) * Wᴴ)
      z := by
  have hpi : HasDerivAt (fun z : ℂ ↦ fun k ↦ Complex.exp (z * Real.log (l k)))
      (fun k ↦ (Real.log (l k) : ℂ) * Complex.exp (z * Real.log (l k))) z := by
    rw [hasDerivAt_pi]
    intro k
    have h := ((hasDerivAt_id' z).mul_const ((Real.log (l k) : ℂ))).cexp
    convert h using 1
    ring
  set Φ : (m → ℂ) →L[ℂ] Matrix m m ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ W * diagonal v * Wᴴ
      map_add' := fun v w ↦ by
        rw [show diagonal (v + w) = diagonal v + diagonal w from (diagonal_add v w).symm,
          Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul] }
  exact Φ.hasFDerivAt.comp_hasDerivAt z hpi

theorem differentiable_specPow (W : Matrix m m ℂ) (l : m → ℝ) :
    Differentiable ℂ (specPow W l) := fun z ↦ (hasDerivAt_specPow W l z).differentiableAt

/-- On the strip `0 ≤ Re z ≤ 1` the complex powers are uniformly bounded. -/
theorem norm_specPow_le {W : Matrix m m ℂ} (hW : Wᴴ * W = 1) (l : m → ℝ) {z : ℂ}
    (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖specPow W l z‖ ≤ Real.exp ‖fun k ↦ Real.log (l k)‖ := by
  refine (norm_mul_mul_conjTranspose_le hW _).trans ?_
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun k ↦ ?_
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hk : |Real.log (l k)| ≤ ‖fun k ↦ Real.log (l k)‖ := by
    have := norm_le_pi_norm (fun k ↦ Real.log (l k)) k
    rwa [Real.norm_eq_abs] at this
  have : (z * (Real.log (l k) : ℂ)).re = z.re * Real.log (l k) := by simp
  rw [this]
  calc z.re * Real.log (l k) ≤ |z.re * Real.log (l k)| := le_abs_self _
    _ = |z.re| * |Real.log (l k)| := abs_mul _ _
    _ ≤ 1 * ‖fun k ↦ Real.log (l k)‖ := by
        gcongr
        rw [abs_of_nonneg hz0]; exact hz1
    _ = _ := one_mul _

end Pow

section Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

variable (T : ℕ → Finset V)
    (W : ∀ j, Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
    (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ)
  (l : ∀ j, (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) → ℝ)

/-- The nested product `M_{k-1}^z ⋯ M_0^z` of complex powers. -/
noncomputable def chainPow (k : ℕ) (z : ℂ) : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ :=
  liftProd (chainList T (fun i : Fin k ↦ specPow (W i) (l i) z) fun _ ↦ True)

theorem chainPow_zero_length (z : ℂ) : chainPow T W l 0 z = 1 := by
  simp [chainPow, chainList]

theorem chainPow_succ (k : ℕ) (z : ℂ) :
    chainPow T W l (k + 1) z = Theory.Sites.place (T k) (specPow (W k) (l k) z)
        * chainPow T W l k z := by
  rw [chainPow, liftProd_chainList_succ]
  rfl

variable {T W l}

theorem chainPow_zero (hW' : ∀ j, W j * (W j)ᴴ = 1) (k : ℕ) : chainPow T W l k 0 = 1 := by
  induction k with
  | zero => exact chainPow_zero_length T W l 0
  | succ k ih => rw [chainPow_succ, ih, specPow_zero (hW' k), Theory.Sites.place_one, Matrix.mul_one]

/-- The nested product of imaginary powers is unitary. -/
theorem chainPow_conjTranspose_mul_self (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hW' : ∀ j, W j * (W j)ᴴ = 1) (y : ℝ) (k : ℕ) :
    (chainPow T W l k (y * I))ᴴ * chainPow T W l k (y * I) = 1 := by
  induction k with
  | zero => simp [chainPow_zero_length]
  | succ k ih =>
    rw [chainPow_succ, conjTranspose_mul, ← Theory.Sites.place_conjTranspose]
    calc (chainPow T W l k (y * I))ᴴ * Theory.Sites.place (T k) (specPow (W k) (l k) (y * I))ᴴ *
          (Theory.Sites.place (T k) (specPow (W k) (l k) (y * I)) * chainPow T W l k (y * I))
        = (chainPow T W l k (y * I))ᴴ * Theory.Sites.place (T k) ((specPow (W k) (l k) (y * I))ᴴ *
            specPow (W k) (l k) (y * I)) * chainPow T W l k (y * I) := by
          rw [Theory.Sites.place_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [specPow_conjTranspose_mul_self (hW k) (hW' k), Theory.Sites.place_one, Matrix.mul_one, ih]

theorem chainPow_mul_conjTranspose_self (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hW' : ∀ j, W j * (W j)ᴴ = 1) (y : ℝ) (k : ℕ) :
    chainPow T W l k (y * I) * (chainPow T W l k (y * I))ᴴ = 1 :=
  mul_eq_one_comm.mp (chainPow_conjTranspose_mul_self hW hW' y k)

theorem differentiable_chainPow (k : ℕ) : Differentiable ℂ (chainPow T W l k) := by
  induction k with
  | zero =>
    have : chainPow T W l 0 = fun _ ↦ 1 := funext fun z ↦ chainPow_zero_length T W l z
    rw [this]
    exact differentiable_const _
  | succ k ih =>
    let φ := (Theory.Sites.placeHom (X := fun v ↦ Fin (n v)) (T k)).toLinearMap.toContinuousLinearMap
    have h1 : Differentiable ℂ fun z ↦ Theory.Sites.place (T k) (specPow (W k) (l k) z) :=
      φ.differentiable.comp (differentiable_specPow (W k) (l k))
    have : chainPow T W l (k + 1) = fun z ↦
        Theory.Sites.place (T k) (specPow (W k) (l k) z) * chainPow T W l k z :=
      funext fun z ↦ chainPow_succ T W l k z
    rw [this]
    exact h1.mul ih

/-- The nested product of complex powers is bounded on the strip `0 ≤ Re z ≤ 1`. -/
theorem norm_chainPow_le (hW : ∀ j, (W j)ᴴ * W j = 1) (k : ℕ) {z : ℂ} (hz0 : 0 ≤ z.re)
    (hz1 : z.re ≤ 1) :
    ‖chainPow T W l k z‖ ≤ ∏ i ∈ Finset.range k, Real.exp ‖fun x ↦ Real.log (l i x)‖ := by
  induction k with
  | zero =>
    rw [chainPow_zero_length, Finset.prod_range_zero]
    exact norm_le_one_of_conjTranspose_mul_self (by simp)
  | succ k ih =>
    rw [chainPow_succ, Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range k, _)]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ih (norm_nonneg _) (by positivity))
    exact (Theory.Sites.norm_place_le _).trans (norm_specPow_le (hW k) (l k) hz0 hz1)

/-- The derivative at zero of the nested product is `∑_j log M_j`. -/
theorem hasDerivAt_chainPow_zero (hW' : ∀ j, W j * (W j)ᴴ = 1) (k : ℕ) :
    HasDerivAt (chainPow T W l k) (∑ i ∈ Finset.range k,
      Theory.Sites.place (T i) (W i * diagonal (fun x ↦ (Real.log (l i x) : ℂ)) * (W i)ᴴ)) 0 := by
  induction k with
  | zero =>
    have : chainPow T W l 0 = fun _ ↦ 1 := funext fun z ↦ chainPow_zero_length T W l z
    rw [this, Finset.sum_range_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have h1 : HasDerivAt (fun z ↦ Theory.Sites.place (T k) (specPow (W k) (l k) z))
        (Theory.Sites.place (T k) (W k * diagonal (fun x ↦ (Real.log (l k x) : ℂ)) * (W k)ᴴ)) 0 := by
      let φ := (Theory.Sites.placeHom (X := fun v ↦ Fin (n v)) (T k)).toLinearMap.toContinuousLinearMap
      have := φ.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hasDerivAt_specPow (W k) (l k) 0)
      convert this using 1
      · rfl
      · simp [φ]
    have : chainPow T W l (k + 1) = fun z ↦
        Theory.Sites.place (T k) (specPow (W k) (l k) z) * chainPow T W l k z :=
      funext fun z ↦ chainPow_succ T W l k z
    rw [this]
    convert h1.mul ih using 1
    rw [chainPow_zero hW', specPow_zero (hW' k), Theory.Sites.place_one, Matrix.mul_one,
      Matrix.one_mul, Finset.sum_range_succ, add_comm]

/-- **Moving the imaginary powers to the left.** On the line `Re z = 1`,
`F(1 + iy) = M^{iy}-product · ∏_j V_j* M_j V_j` for unitaries `V_j` on `T_j`. -/
theorem chainPow_one_add (σ₀ : (∀ v, Fin (n v))) (hT : ∀ i j, i ≤ j → T i ⊆ T j)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (hW' : ∀ j, W j * (W j)ᴴ = 1) (hl : ∀ j x, 0 < l j x)
    (y : ℝ) :
    ∃ Mc : ∀ j, Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, ∃ Vj : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
          (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ, Vjᴴ * Vj = 1 ∧
        Mc j = Vjᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vj) ∧
      ∀ k, chainPow T W l k (1 + y * I) =
        chainPow T W l k (y * I) * liftProd (chainList T (fun i : Fin k ↦ Mc i) fun _ ↦ True) := by
  have hsupp : ∀ j, Theory.Sites.IsSupportedOn (chainPow T W l j (y * I)) (T j) := fun j ↦ by
    refine isSupportedOn_liftProd σ₀ fun q hq ↦ ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact hT i j i.isLt.le
  choose Vt hVt using fun j ↦ Theory.Sites.exists_eq_place_of_mem_supportedOperators (hsupp j)
  have hVu : ∀ j, (Vt j)ᴴ * Vt j = 1 := fun j ↦ by
    have : ∀ v, Nonempty (Fin (n v)) := fun v ↦ ⟨σ₀ v⟩
    refine Theory.Sites.place_injective (T j) ?_
    rw [Theory.Sites.place_mul, Theory.Sites.place_conjTranspose, ← hVt, Theory.Sites.place_one,
      chainPow_conjTranspose_mul_self hW hW' y j]
  refine ⟨fun j ↦ (Vt j)ᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vt j,
    fun j ↦ ⟨Vt j, hVu j, rfl⟩, fun k ↦ ?_⟩
  induction k with
  | zero => simp [chainPow_zero_length, chainList]
  | succ k ih =>
    set Mk := W k * diagonal (fun x ↦ (l k x : ℂ)) * (W k)ᴴ
    set Q := liftProd (chainList T (fun i : Fin k ↦ (Vt i)ᴴ *
      (W i * diagonal (fun x ↦ (l i x : ℂ)) * (W i)ᴴ) * Vt i) fun _ ↦ True)
    have hMc : Theory.Sites.place (T k) ((Vt k)ᴴ * Mk * Vt k) =
        (chainPow T W l k (y * I))ᴴ * Theory.Sites.place (T k) Mk * chainPow T W l k (y * I) := by
      rw [Theory.Sites.place_mul, Theory.Sites.place_mul, Theory.Sites.place_conjTranspose, ← hVt]
    have hsp : specPow (W k) (l k) (1 + y * I) = specPow (W k) (l k) (y * I) * Mk := by
      rw [add_comm, specPow_add (hW k), specPow_one (W k) (hl k)]
    have hu := chainPow_mul_conjTranspose_self (T := T) (l := l) hW hW' y k
    rw [chainPow_succ, ih, chainPow_succ, liftProd_chainList_succ]
    change Theory.Sites.place (T k) (specPow (W k) (l k) (1 + y * I)) * (chainPow T W l k (y * I) * Q) =
      Theory.Sites.place (T k) (specPow (W k) (l k) (y * I)) * chainPow T W l k (y * I) *
        (Theory.Sites.place (T k) ((Vt k)ᴴ * Mk * Vt k) * Q)
    rw [hMc, hsp, Theory.Sites.place_mul]
    calc Theory.Sites.place (T k) (specPow (W k) (l k) (y * I)) * Theory.Sites.place (T k) Mk *
          (chainPow T W l k (y * I) * Q)
        = Theory.Sites.place (T k) (specPow (W k) (l k) (y * I)) *
          (chainPow T W l k (y * I) * (chainPow T W l k (y * I))ᴴ) * Theory.Sites.place (T k) Mk *
          (chainPow T W l k (y * I) * Q) := by rw [hu, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Evaluation of a matrix at a fixed vector, as a continuous linear map. -/
noncomputable def applyCLM {k : Type*} [Fintype k] [DecidableEq k] (ξ : EuclideanSpace ℂ k) :
    Matrix k k ℂ →L[ℂ] EuclideanSpace ℂ k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ toEuclideanLin A ξ
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp }

omit [Fintype V] in
@[simp] theorem applyCLM_apply {k : Type*} [Fintype k] [DecidableEq k] (ξ : EuclideanSpace ℂ k)
    (A : Matrix k k ℂ) : applyCLM ξ A = toEuclideanLin A ξ := rfl

/-- **The three-lines bound.** If every nested product of unitary conjugates of the `M_j`
has output norm at most `B` on the unit vector `ξ`, then `‖M_{k-1}^x ⋯ M_0^x ξ‖ ≤ B^x` for
`0 ≤ x ≤ 1`. Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 521–539. -/
theorem norm_toEuclideanLin_chainPow_le_rpow (σ₀ : (∀ v, Fin (n v)))
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hW' : ∀ j, W j * (W j)ᴴ = 1) (hl : ∀ j x, 0 < l j x) (k : ℕ)
    {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hξ : ‖ξ‖ = 1) {B : ℝ}
    (hB : ∀ M : ∀ j, Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, ∃ Vj : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
          (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ, Vjᴴ * Vj = 1 ∧
        M j = Vjᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vj) →
      ‖toEuclideanLin (liftProd (chainList T (fun i : Fin k ↦ M i) fun _ ↦ True)) ξ‖ ≤ B)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖toEuclideanLin (chainPow T W l k x) ξ‖ ≤ B ^ x := by
  set f : ℂ → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun z ↦ toEuclideanLin (chainPow T W l k z) ξ
  have hf : Differentiable ℂ f := (applyCLM ξ).differentiable.comp (differentiable_chainPow k)
  set C := ∏ i ∈ Finset.range k, Real.exp ‖fun x ↦ Real.log (l i x)‖
  have hbdd : BddAbove ((norm ∘ f) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
    calc ‖f z‖ ≤ ‖chainPow T W l k z‖ * ‖ξ‖ := norm_toEuclideanLin_le _ _
      _ ≤ C * 1 := by rw [hξ]; gcongr; exact norm_chainPow_le hW k hz.1 hz.2
      _ = C := mul_one C
  have h0 : ∀ z ∈ re ⁻¹' {0}, ‖f z‖ ≤ 1 := by
    intro z hz
    have hz' : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [show z.re = 0 from hz]
    simp only [f]
    rw [hz', norm_toEuclideanLin_of_conjTranspose_mul_self
      (chainPow_conjTranspose_mul_self hW hW' z.im k), hξ]
  have h1 : ∀ z ∈ re ⁻¹' {1}, ‖f z‖ ≤ B := by
    intro z hz
    have hz' : z = 1 + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [show z.re = 1 from hz]
    obtain ⟨Mc, hMc, heq⟩ := chainPow_one_add σ₀ hT hW hW' hl z.im
    simp only [f]
    rw [hz', heq k, toEuclideanLin_mul_apply, norm_toEuclideanLin_of_conjTranspose_mul_self
      (chainPow_conjTranspose_mul_self hW hW' z.im k)]
    exact hB Mc hMc
  have hmem : (x : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [HadamardThreeLines.verticalClosedStrip, hx0, hx1]
  have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f hmem
    hf.diffContOnCl hbdd h0 h1
  simpa using h

/-- **Differentiating the three-lines bound.** Under the hypotheses of
`norm_toEuclideanLin_chainPow_le_rpow` with `B > 0`,
`∑_{j<k} Re ⟨ξ, log M_j ξ⟩ ≤ log B`, where `log M_j = W_j diag(log l_j) W_j*` acts on `T_j`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 540–544. -/
theorem sum_re_inner_log_le (σ₀ : (∀ v, Fin (n v))) (hT : ∀ i j, i ≤ j → T i ⊆ T j)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (hW' : ∀ j, W j * (W j)ᴴ = 1) (hl : ∀ j x, 0 < l j x)
    (k : ℕ) {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hξ : ‖ξ‖ = 1) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ M : ∀ j, Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, ∃ Vj : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
          (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ, Vjᴴ * Vj = 1 ∧
        M j = Vjᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vj) →
      ‖toEuclideanLin (liftProd (chainList T (fun i : Fin k ↦ M i) fun _ ↦ True)) ξ‖ ≤ B) :
    ∑ i ∈ Finset.range k, (⟪ξ, toEuclideanLin (Theory.Sites.place (T i)
      (W i * diagonal (fun x ↦ (Real.log (l i x) : ℂ)) * (W i)ᴴ)) ξ⟫_ℂ).re ≤ Real.log B := by
  set G := ∑ i ∈ Finset.range k,
    Theory.Sites.place (T i) (W i * diagonal (fun x ↦ (Real.log (l i x) : ℂ)) * (W i)ᴴ)
  -- the curve `x ↦ F(x)` and its derivative at `0`
  have hF : HasDerivAt (fun x : ℝ ↦ toEuclideanLin (chainPow T W l k x) ξ)
      (toEuclideanLin G ξ) 0 := by
    have h := (applyCLM ξ).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hasDerivAt_chainPow_zero (T := T) (l := l) hW' k)
    have hMF : HasFDerivAt (⇑(applyCLM ξ) ∘ chainPow T W l k)
        ((ContinuousLinearMap.toSpanSingleton ℂ (applyCLM ξ G)).restrictScalars ℝ)
        ((fun t : ℝ ↦ (t : ℂ)) 0) := by
      exact h.hasFDerivAt.restrictScalars ℝ
    have h2 := hMF.comp_hasDerivAt (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := 0))
    have hval : ((ContinuousLinearMap.toSpanSingleton ℂ (applyCLM ξ G)).restrictScalars ℝ)
        (Complex.ofRealCLM 1) = toEuclideanLin G ξ := by
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, applyCLM_apply]
    rw [hval] at h2
    exact h2
  have hFF := hF.inner ℂ hF
  have hre := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hFF
  have hF0 : toEuclideanLin (chainPow T W l k ((0 : ℝ) : ℂ)) ξ = ξ := by
    rw [Complex.ofReal_zero, chainPow_zero hW', toLpLin_one, LinearMap.id_apply]
  set g : ℝ → ℝ := fun x ↦ ‖toEuclideanLin (chainPow T W l k x) ξ‖ ^ 2
  have hg : HasDerivAt g (2 * (⟪ξ, toEuclideanLin G ξ⟫_ℂ).re) 0 := by
    have hfun : (⇑Complex.reCLM ∘ fun x : ℝ ↦ ⟪toEuclideanLin (chainPow T W l k x) ξ,
        toEuclideanLin (chainPow T W l k x) ξ⟫_ℂ) = g := by
      funext x
      simp only [Function.comp_apply, Complex.reCLM_apply, g]
      rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
    rw [hfun] at hre
    convert hre using 1
    simp only [Complex.reCLM_apply, hF0, Complex.add_re]
    rw [← inner_conj_symm (toEuclideanLin G ξ) ξ, Complex.conj_re]
    ring
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x * Real.log B)) (2 * Real.log B) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.log B)).exp
    convert this using 1
    · funext x; simp only [id]; ring_nf
    · simp
  have hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (fun x ↦ g x - Real.exp (2 * x * Real.log B)) x ≤
      (fun x ↦ g x - Real.exp (2 * x * Real.log B)) 0 := by
    intro x hx
    have h3 := norm_toEuclideanLin_chainPow_le_rpow σ₀ hT hW hW' hl k hξ hB hx.1.le hx.2.le
    have hg0 : g 0 = 1 := by simp only [g]; rw [hF0, hξ, one_pow]
    simp only [hg0, mul_zero, zero_mul, Real.exp_zero, sub_self]
    have h4 : g x ≤ (B ^ x) ^ 2 := by
      simp only [g]
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 : (B ^ x) ^ 2 = Real.exp (2 * x * Real.log B) := by
      rw [Real.rpow_def_of_pos hB0, ← Real.exp_natCast_mul]
      ring_nf
    linarith
  have hd := deriv_nonpos_of_le_right (hg.sub he) one_pos hle
  have hsum : (⟪ξ, toEuclideanLin G ξ⟫_ℂ).re = ∑ i ∈ Finset.range k,
      (⟪ξ, toEuclideanLin (Theory.Sites.place (T i)
        (W i * diagonal (fun x ↦ (Real.log (l i x) : ℂ)) * (W i)ᴴ)) ξ⟫_ℂ).re := by
    simp only [G, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  linarith

end Chain

end Theory.Buffer

end

section

open Complex Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace Theory.Buffer

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {k : ℕ}

/-- The floor-raised version of a zero-floor feasible filter is feasible at floor `δ/d`. -/
theorem isFeasibleFilter_floorRaise {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {a δ : ℝ} (hδ1 : δ ≤ 1) {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) {y : m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i = 1) :
    IsFeasibleFilter (δ / Fintype.card m) a
      (U * diagonal (fun i ↦ ((((1 - δ) * y i + δ / Fintype.card m) ^ (a / 2) : ℝ) : ℂ)) *
        Uᴴ) := by
  have hd : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  refine ⟨U, fun i ↦ (1 - δ) * y i + δ / Fintype.card m, hU, fun i ↦ ?_, ?_, rfl⟩
  · have : 0 ≤ (1 - δ) * y i := mul_nonneg (by linarith) (hy i)
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring

/-- **Passage to floor zero.** If every family of filters feasible at the floors `δ/d_j`,
`0 < δ < 1`, has output norm at most `B`, then so does every family feasible at floor zero.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 497–505. -/
theorem norm_le_of_forall_floor (D : ℕ → Finset V) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hne : ∀ j : Fin k, Nonempty (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)))
        (Ω : EuclideanSpace ℂ (∀ v, Fin (n v)))
    {B : ℝ}
    (hB : ∀ δ, 0 < δ → δ < 1 →
      ∀ K : (i : Fin k) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
          (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
        (∀ j : Fin k, IsFeasibleFilter
            (δ / Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j))) (a j) (K j)) →
        ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤ B)
    {K : (i : Fin k) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ}
    (hK : ∀ j : Fin k, IsFeasibleFilter 0 (a j) (K j)) :
    ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤ B := by
  choose U y hU hy hs hKeq using hK
  set R : ℝ → (i : Fin k) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ :=
    fun δ j ↦ U j * diagonal (fun i ↦ ((((1 - δ) * y j i +
      δ / Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j))) ^ (a j / 2) : ℝ) : ℂ)) *
          (U j)ᴴ
  have hR0 : R 0 = K := by
    funext j
    simp only [R, sub_zero, one_mul, zero_div, add_zero]
    exact (hKeq j).symm
  have hRc : Continuous R := by
    refine continuous_pi fun j ↦ ?_
    refine (continuous_const.matrix_mul (continuous_id.matrix_diagonal.comp
      (continuous_pi fun i ↦ ?_))).matrix_mul continuous_const
    exact Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by linarith [ha j])).comp
      (by fun_prop))
  have hlim : Tendsto (fun δ ↦ ‖toEuclideanLin (liftProd (chainList D (R δ) fun _ ↦ True)) Ω‖)
      (𝓝[>] 0) (𝓝 ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖) := by
    rw [← hR0]
    exact (((continuous_norm_liftProd_chainList D (fun _ ↦ True) Ω).comp hRc).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
  refine hB δ hδ.1 hδ.2 (R δ) fun j ↦ ?_
  have := hne j
  have hy0 : ∀ i, 0 ≤ y j i := fun i ↦ by simpa using hy j i
  exact isFeasibleFilter_floorRaise hδ.2.le (hU j) hy0 (hs j)

/-- The quadratic norm comparison with coefficient `κ ≥ 1` extends to filters at floor
zero, provided the common energy budget satisfies `E < Δ`. The passage to zero uses
bounds uniform in all positive floors.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 443–505; TNLean
one-dimensional note, `part1_arealaw.tex`, `eq:energy`, lines 517–522. -/
theorem pow_sqrt_mul_norm_le_of_zero_floor_quadratic (D : ℕ → Finset V)
    (hD : ∀ i j, i ≤ j → D i ⊆ D j) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1)
    {ι : Type*} [Fintype ι] (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (S i))
        (hherm : ∀ i, (h i).IsHermitian)
    {c₀ : ℝ} (hnorm : ∀ i, ‖h i‖ ≤ c₀)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ D j) ∧ ∃ v ∈ S i, v ∉ D j) →
      ((∃ v ∈ S i, v ∈ D j') ∧ ∃ v ∈ S i, v ∉ D j') → j = j')
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {m : ℕ} {E : ℝ} (hEΔ : E < Δ) (hE : ∑ j ∈ Finset.range m,
      κ * a j ^ 2 * ∑ i ∈ Theory.Sites.crossingTerms S (D j), supportDim n (S i) ^ 2 * c₀ ≤ E)
    {x : ℕ → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx : ∀ k < m, ∀ f, 0 < f → ∀ L, IsFeasibleFilter f (a k) L →
      ‖toEuclideanLin (Theory.Sites.place (D k) L) Ω‖ ≤ x k)
    {K : (i : Fin m) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ}
    (hK : ∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j)) :
    √(1 - E / Δ) ^ m * ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤
      ∏ k ∈ Finset.range m, x k := by
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hcoord : WithLp.ofLp Ω ≠ 0 :=
    fun h0 ↦ hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp hcoord
  have hne : ∀ j : ℕ, Nonempty (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) := fun j ↦
      ⟨fun v ↦ σ₀ v⟩
  have hcardpos : ∀ j, (0 : ℝ) < Fintype.card
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) := fun j ↦ by
    have := hne j
    exact_mod_cast Fintype.card_pos
  have hs : 0 < √(1 - E / Δ) := Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hΔ]; exact hEΔ)
  have hsm : 0 < √(1 - E / Δ) ^ m := pow_pos hs m
  rw [mul_comm, ← le_div_iff₀ hsm]
  refine norm_le_of_forall_floor D a (fun j ↦ (ha j).le) (fun j ↦ hne j) Ω
    (fun δ hδ0 hδ1 K' hK' ↦ ?_) hK
  set f : ℕ → ℝ := fun j ↦ δ / Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j))
  have hf : ∀ j, 0 < f j := fun j ↦ div_pos hδ0 (hcardpos j)
  have hcard : ∀ j, Fintype.card
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1 := fun j ↦ by
    simp only [f]
    rw [mul_div_cancel₀ _ (hcardpos j).ne']
    exact hδ1
  have hopt := pow_sqrt_mul_chainOptimum_le_quadratic D hD f a hf ha ha2 hcard hΩ
    h S hsupp hherm hnorm hsingle hΔ heig hgap hκ hE hx0 fun k hk L hL ↦ hx k hk (f k) (hf k) L hL
  rw [le_div_iff₀ hsm, mul_comm]
  refine (mul_le_mul_of_nonneg_left (norm_le_chainOptimum D f a (fun j ↦ (hf j).le)
    (fun j ↦ (ha j).le) (fun j ↦ hne j) (fun j ↦ (hcard j).le) Ω hK') hsm.le).trans hopt

end Theory.Buffer

end

section

open Complex Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator
open Theory.Sites (regionUnionEquiv)

namespace Theory.Buffer

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- Feasibility at a floor implies feasibility at every lower floor. -/
theorem IsFeasibleFilter.mono_floor {m : Type*} [Fintype m] [DecidableEq m] {f f' a : ℝ}
    {K : Matrix m m ℂ} (hK : IsFeasibleFilter f a K) (hff : f' ≤ f) :
    IsFeasibleFilter f' a K := by
  obtain ⟨U, y, hU, hy, hs, rfl⟩ := hK
  exact ⟨U, y, hU, fun i ↦ hff.trans (hy i), hs, rfl⟩

/-- **The trial filters of the Schmidt pinning argument.** For a unit vector `ξ`, a region `T`,
`a > 0` and `0 < δ < 1`, the filter `M = ((1-δ) ρ_{ξ,T} + δ/d)^{a/2}` is feasible at floor zero,
and `Re ⟨ξ, log M ξ⟩ ≥ (a/2) (log (1-δ) - S_ξ(T))`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 540–544. -/
theorem exists_trial_filter (T : Finset V) {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hξ : ‖ξ‖ = 1)
    {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃
        (W : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T)
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T) ℂ)
        (l : (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T) → ℝ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ (∀ x, 0 < l x) ∧
      IsFeasibleFilter 0 a (W * diagonal (fun x ↦ (l x : ℂ)) * Wᴴ) ∧
      a / 2 * (Real.log (1 - δ) - Theory.Sites.regionEntropy ξ T) ≤
        (⟪ξ, toEuclideanLin (Theory.Sites.place T
          (W * diagonal (fun x ↦ (Real.log (l x) : ℂ)) * Wᴴ)) ξ⟫_ℂ).re := by
  set ρ := Theory.Sites.regionState ξ T
  have hρ : ρ.IsHermitian := Theory.Sites.regionState_isHermitian T ξ
  set W : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T)
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T) ℂ := ↑hρ.eigenvectorUnitary
  set q := hρ.eigenvalues
  have hW : Wᴴ * W = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hW' : W * Wᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hρeq : ρ = W * diagonal (fun x ↦ (q x : ℂ)) * Wᴴ := by
    conv_lhs => rw [hρ.spectral_theorem]
    simp [W, q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have hq : ∀ x, 0 ≤ q x := (Theory.Sites.regionState_posSemidef T ξ).eigenvalues_nonneg
  have hqs : ∑ x, q x = 1 :=
    sum_eigenvalues_partialTraceRight_eq_one (by rw [norm_cutVector, hξ])
      (Theory.Sites.regionState_eq_partialTraceRight_cutVector T ξ).symm hρ
  have hne : Nonempty (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hqs
  have hd : (0 : ℝ) < Fintype.card
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T) := by exact_mod_cast Fintype.card_pos
  set y : (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T) → ℝ := fun x ↦
      (1 - δ) * q x + δ / Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T)
  have hy : ∀ x, 0 < y x := fun x ↦ by
    have : 0 ≤ (1 - δ) * q x := mul_nonneg (by linarith) (hq x)
    have : 0 < δ / Fintype.card (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) T) := div_pos hδ0 hd
    simp only [y]; linarith
  refine ⟨W, fun x ↦ y x ^ (a / 2), hW, hW', fun x ↦ Real.rpow_pos_of_pos (hy x) _,
    (isFeasibleFilter_floorRaise hδ1.le hW hq hqs).mono_floor (div_nonneg hδ0.le hd.le), ?_⟩
  -- the log-expectation
  rw [Theory.Sites.inner_place]
  change ((ρ * _).trace).re ≥ _
  rw [hρeq]
  have htr : (W * diagonal (fun x ↦ (q x : ℂ)) * Wᴴ *
      (W * diagonal (fun x ↦ (Real.log (y x ^ (a / 2)) : ℂ)) * Wᴴ)).trace =
      ∑ x, ((q x * (a / 2 * Real.log (y x)) : ℝ) : ℂ) := by
    calc _ = (W * (diagonal (fun x ↦ (q x : ℂ)) * (Wᴴ * W) *
          diagonal (fun x ↦ (Real.log (y x ^ (a / 2)) : ℂ))) * Wᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hW, Matrix.mul_one, trace_mul_cycle, hW, Matrix.one_mul, diagonal_mul_diagonal,
            trace_diagonal]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Real.log_rpow (hy x)]
          push_cast
          ring
  rw [htr, Complex.re_sum]
  simp only [Complex.ofReal_re]
  -- termwise comparison
  have hS : Theory.Sites.regionEntropy ξ T = ∑ x, Real.negMulLog (q x) := rfl
  have hrhs : a / 2 * (Real.log (1 - δ) - ∑ x, Real.negMulLog (q x)) =
      ∑ x, a / 2 * (q x * Real.log (1 - δ) - Real.negMulLog (q x)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hqs, one_mul]
  rw [ge_iff_le, hS, hrhs]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases (hq x).lt_or_eq with hqx | hqx
  · have hy' : (1 - δ) * q x ≤ y x := by
      simp only [y]; linarith [div_pos hδ0 hd]
    have hlog : Real.log ((1 - δ) * q x) ≤ Real.log (y x) :=
      Real.log_le_log (mul_pos (by linarith) hqx) hy'
    rw [Real.log_mul (by linarith) hqx.ne'] at hlog
    rw [Real.negMulLog]
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hqx)
    have ha2 : 0 ≤ a / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this ha2]
  · rw [← hqx]
    simp

/-- **The trial-norm lower bound.** Let `ξ` be a unit vector and `T_0 ⊆ T_1 ⊆ ⋯` nested
regions. If every nested product of nonnegative filters `M_j` on `T_j` with `Tr M_j^{2/a_j} = 1`
has output norm at most `B > 0` on `ξ`, then `-∑_{j<m} (a_j/2) S_ξ(T_j) ≤ log B`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 521–544,
`eq:initial-trial-norm`. -/
theorem neg_sum_le_log_of_trial (σ₀ : (∀ v, Fin (n v))) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hξ : ‖ξ‖ = 1)
    (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (m : ℕ) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ M : ∀ j, Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, IsFeasibleFilter 0 (a j) (M j)) →
      ‖toEuclideanLin (liftProd (chainList T (fun i : Fin m ↦ M i) fun _ ↦ True)) ξ‖ ≤ B) :
    -∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy ξ (T j) ≤ Real.log B := by
  -- for each `δ ∈ (0,1)` the trial filters give the bound up to `log (1 - δ)`
  have hδ : ∀ δ, 0 < δ → δ < 1 →
      (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
        ∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy ξ (T j) ≤ Real.log B := by
    intro δ hδ0 hδ1
    choose W l hW hW' hl hfeas hlow using fun j ↦ exists_trial_filter (T j) hξ (ha j) hδ0 hδ1
    have h := sum_re_inner_log_le (W := W) (l := l) σ₀ hT hW hW' hl m hξ hB0 fun M hM ↦ by
      refine hB M fun j ↦ ?_
      obtain ⟨Vj, hVj, hMj⟩ := hM j
      have hVj' : (Vjᴴ)ᴴ * Vjᴴ = 1 := by
        rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hVj
      have := (hfeas j).conj hVj'
      rwa [conjTranspose_conjTranspose, ← hMj] at this
    calc (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
          ∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy ξ (T j)
        = ∑ j ∈ Finset.range m, a j / 2 * (Real.log (1 - δ) - Theory.Sites.regionEntropy ξ (T j)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hlow j
      _ ≤ Real.log B := h
  -- let `δ ↓ 0`
  have hlim : Tendsto (fun δ : ℝ ↦ (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
      ∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy ξ (T j)) (𝓝[>] 0)
      (𝓝 (-∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy ξ (T j))) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
        ∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy ξ (T j)) 0 := by
      refine ContinuousAt.sub (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
      exact (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ'
  exact hδ δ hδ'.1 hδ'.2

/-- **Concavity of the regional entropy over a decomposition.** If the regional states of the
vectors `φ_i` on `T` sum to that of the unit vector `Ω`, then
`∑_i ‖φ_i‖² S(T; φ_i/‖φ_i‖) ≤ S(T; Ω)`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 545–552. -/
theorem sum_norm_sq_mul_regionEntropy_le {ι : Type*} [Fintype ι] (T : Finset V)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1)
        (φ : ι → EuclideanSpace ℂ (∀ v, Fin (n v)))
    (hsum : ∑ i, Theory.Sites.regionState (φ i) T = Theory.Sites.regionState Ω T) :
    ∑ i, ‖φ i‖ ^ 2 * Theory.Sites.regionEntropy (((‖φ i‖⁻¹ : ℝ) : ℂ) • φ i) T
        ≤ Theory.Sites.regionEntropy Ω T := by
  have hB : ∀ i,
      (Theory.Sites.regionState (φ i) T).PosSemidef := fun i ↦ Theory.Sites.regionState_posSemidef T (φ i)
  have h := sum_vonNeumannEntropy_sub_negMulLog_le (fun i ↦ Theory.Sites.regionState (φ i) T) hB
  have hR : vonNeumannEntropy (∑ i, Theory.Sites.regionState (φ i) T)
      (posSemidef_sum _ fun i _ ↦ hB i).isHermitian = Theory.Sites.regionEntropy Ω T :=
    vonNeumannEntropy_congr hsum _ _
  have htr : (∑ i, Theory.Sites.regionState (φ i) T).trace.re = 1 := by
    rw [hsum, Theory.Sites.trace_regionState, hΩ]; simp
  rw [hR, htr, Real.negMulLog_one, sub_zero] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) h
  rw [Theory.Sites.trace_regionState, Complex.ofReal_re]
  rcases eq_or_ne (φ i) 0 with h0 | h0
  · have hz : Theory.Sites.regionState (φ i) T = 0 := by
      rw [h0]; ext a b; simp [Theory.Sites.regionState, Theory.Sites.regionMatrix_apply]
    have hn : ‖φ i‖ = 0 := by rw [h0, norm_zero]
    rw [hn, vonNeumannEntropy_congr hz _ isHermitian_zero, vonNeumannEntropy_zero]
    simp
  · have hpos : 0 < ‖φ i‖ := norm_pos_iff.mpr h0
    set ξ := ((‖φ i‖⁻¹ : ℝ) : ℂ) • φ i
    have hφ : φ i = ((‖φ i‖ : ℝ) : ℂ) • ξ := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
        one_smul]
    have hξ : ‖ξ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hpos.ne']
    have hst : Theory.Sites.regionState (φ i) T = (‖φ i‖ ^ 2 : ℝ) • Theory.Sites.regionState ξ T := by
      conv_lhs => rw [hφ]
      rw [regionState_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    have hS := vonNeumannEntropy_real_smul (‖φ i‖ ^ 2) (Theory.Sites.regionState_isHermitian T ξ)
      (hst ▸ Theory.Sites.regionState_isHermitian T (φ i))
    rw [vonNeumannEntropy_congr hst _ (hst ▸ Theory.Sites.regionState_isHermitian T (φ i)), hS,
      Theory.Sites.trace_regionState, hξ]
    simp [Theory.Sites.regionEntropy, Theory.Sites.regionEntropy]

/-- **The opposite norm comparison by Schmidt pinning.** Let `X` be a region and
`T_0 ⊆ T_1 ⊆ ⋯` regions disjoint from `X`, with weights `a_j > 0`. If every nested product of
nonnegative filters `L_j` on `X ∪ T_j` with `Tr L_j^{2/a_j} = 1` has output norm at most
`B > 0` on the unit vector `Ω`, then `-2 log B ≤ S(X) + ∑_{j<m} a_j S(T_j)`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 507–556,
`eq:initial-norm-upper`. -/
theorem neg_two_mul_log_le_entropy (σ₀ : (∀ v, Fin (n v))) (X : Finset V) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hXT : ∀ j, Disjoint X (T j)) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (m : ℕ) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1)
    {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ K : (i : Fin m) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (X ∪ T i))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (X ∪ T i)) ℂ,
      (∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j)) →
      ‖toEuclideanLin (liftProd (chainList (fun j ↦ X ∪ T j) K fun _ ↦ True)) Ω‖ ≤ B) :
    -2 * Real.log B ≤ Theory.Sites.regionEntropy Ω X + ∑ j ∈ Finset.range m, a j
        * Theory.Sites.regionEntropy Ω (T j) := by
  set ρ := Theory.Sites.regionState Ω X
  have hρ : ρ.IsHermitian := Theory.Sites.regionState_isHermitian X Ω
  set U : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) X)
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) X) ℂ := ↑hρ.eigenvectorUnitary
  set p := hρ.eigenvalues
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU' : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hρeq : ρ = U * diagonal (fun x ↦ (p x : ℂ)) * Uᴴ := by
    conv_lhs => rw [hρ.spectral_theorem]
    simp [U, p, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have hps : ∑ i, p i = 1 :=
    sum_eigenvalues_partialTraceRight_eq_one (by rw [norm_cutVector, hΩ])
      (Theory.Sites.regionState_eq_partialTraceRight_cutVector X Ω).symm hρ
  set φ : (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) X) → EuclideanSpace ℂ (∀ v, Fin (n v)) :=
    fun i ↦ toEuclideanLin (Theory.Sites.place X (pinProj U i)) Ω
  have hφp : ∀ i, ‖φ i‖ ^ 2 = p i := fun i ↦ norm_sq_localLift_pinProj hU hρeq i
  set ξ : (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) X) → EuclideanSpace ℂ (∀ v, Fin (n v)) :=
    fun i ↦ ((‖φ i‖⁻¹ : ℝ) : ℂ) • φ i
  -- the bound for one Schmidt index
  have hone : ∀ i, ‖φ i‖ ^ 2 * -(∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy (ξ i)
      (T j)) ≤
      ‖φ i‖ ^ 2 * Real.log B + Real.negMulLog (‖φ i‖ ^ 2) / 2 := by
    intro i
    rcases eq_or_ne (φ i) 0 with h0 | h0
    · simp [h0]
    have hpos : 0 < ‖φ i‖ := norm_pos_iff.mpr h0
    have hξ : ‖ξ i‖ = 1 := by
      simp only [ξ]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hpos.ne']
    have hBi : ∀ M : ∀ j, Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j))
        (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
        (∀ j, IsFeasibleFilter 0 (a j) (M j)) →
        ‖toEuclideanLin (liftProd (chainList T (fun k : Fin m ↦ M k) fun _ ↦ True)) (ξ i)‖ ≤
          B / ‖φ i‖ := by
      intro M hM
      have htrial := norm_liftProd_trial_ge T hXT hU i (fun k : Fin m ↦ M k) Ω
      have hfeas := hB (fun j : Fin m ↦ reindex (regionUnionEquiv (hXT j)).symm
        (regionUnionEquiv (hXT j)).symm (pinProj U i ⊗ₖ M j)) fun j ↦
          isFeasibleFilter_union_kronecker (hXT j) (ha j) hU i (hM j)
      have h1 : ‖toEuclideanLin (liftProd (chainList T (fun k : Fin m ↦ M k) fun _ ↦ True))
          (φ i)‖ ≤ B := htrial.trans hfeas
      simp only [ξ, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      rw [le_div_iff₀ hpos, mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      exact h1
    have hlog := neg_sum_le_log_of_trial σ₀ T hT hξ a ha m (div_pos hB0 hpos) hBi
    rw [Real.log_div hB0.ne' hpos.ne'] at hlog
    have hη : Real.negMulLog (‖φ i‖ ^ 2) / 2 = -(‖φ i‖ ^ 2 * Real.log ‖φ i‖) := by
      rw [Real.negMulLog, Real.log_pow]; push_cast; ring
    rw [hη]
    have := mul_le_mul_of_nonneg_left hlog (sq_nonneg ‖φ i‖)
    linarith
  -- concavity on each `T_j`
  have hconc : ∀ j, ∑ i, ‖φ i‖ ^ 2 * Theory.Sites.regionEntropy (ξ i) (T j) ≤ Theory.Sites.regionEntropy Ω
      (T j) :=
    fun j ↦ sum_norm_sq_mul_regionEntropy_le (T j) hΩ φ
      (regionState_eq_sum_pinProj (hXT j) hU hU' Ω).symm
  -- sum over the Schmidt index
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hone i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  simp only [hφp, hps, one_mul] at hsum
  have hSX : Theory.Sites.regionEntropy Ω X = ∑ i, Real.negMulLog (p i) := rfl
  rw [← hSX] at hsum
  have hswap : ∑ i, p i * -(∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy (ξ i) (T j)) =
      -∑ j ∈ Finset.range m, a j / 2 * ∑ i, p i * Theory.Sites.regionEntropy (ξ i) (T j) := by
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hswap] at hsum
  have hconc' : ∑ j ∈ Finset.range m, a j / 2 * ∑ i, p i * Theory.Sites.regionEntropy (ξ i) (T j) ≤
      ∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy Ω (T j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
      simpa only [hφp] using hconc j) (by linarith [ha j])
  have h2 : ∑ j ∈ Finset.range m, a j * Theory.Sites.regionEntropy Ω (T j) =
      2 * ∑ j ∈ Finset.range m, a j / 2 * Theory.Sites.regionEntropy Ω (T j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2]
  linarith

/-- Combine a uniform norm comparison with the supported one-filter entropy bounds.
Area-law manuscript, `02-initial.tex`, lines 443–585, including the final
strong-subadditivity comparison at lines 579–581. -/
private theorem sum_mul_condEntropy_le_of_norm_comparison (X : Finset V) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hXT : ∀ j, Disjoint X (T j)) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : ‖Ω‖ = 1) {ι : Type*} [Fintype ι] (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (S i))
        (hherm : ∀ i, (h i).IsHermitian)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hnorm : ∀ i, ‖h i‖ ≤ c₀)
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    {m : ℕ} {E : ℝ} (hEΔ : E < Δ)
    (hu : ∀ j < m, a j / (1 - a j) ≤
      tailRadius (c₀ / Δ) (Theory.Sites.cutLogBudget S n (X ∪ T j)))
    (hcompare :
      ∀ x : ℕ → ℝ, (∀ k, 0 ≤ x k) →
        (∀ k < m, ∀ f : ℝ, 0 < f →
          ∀ L : Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (X ∪ T k))
              (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (X ∪ T k)) ℂ,
            IsFeasibleFilter f (a k) L →
              ‖toEuclideanLin (Theory.Sites.place (X ∪ T k) L) Ω‖ ≤ x k) →
        ∀ K : (i : Fin m) →
          Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (X ∪ T i))
              (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (X ∪ T i)) ℂ,
          (∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j)) →
          √(1 - E / Δ) ^ m *
              ‖toEuclideanLin
                (liftProd (chainList (fun j ↦ X ∪ T j) K fun _ ↦ True)) Ω‖ ≤
            ∏ k ∈ Finset.range m, x k) :
    ∑ j ∈ Finset.range m, a j *
        (Theory.Sites.regionEntropy Ω (X ∪ T j) - Theory.Sites.regionEntropy Ω (T j)) ≤
      Theory.Sites.regionEntropy Ω X + ∑ j ∈ Finset.range m, 1024 * Real.exp 1 * (c₀ / Δ) *
        Theory.Sites.cutLogBudget S n (X ∪ T j) * a j ^ 2 -
        m * Real.log (1 - E / Δ) := by
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hcoord : WithLp.ofLp Ω ≠ 0 :=
    fun h0 ↦ hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp hcoord
  set D : ℕ → Finset V := fun j ↦ X ∪ T j
  set c : ℕ → ℝ := fun k ↦ -a k * Theory.Sites.regionEntropy Ω (D k) + 1024 * Real.exp 1 * (c₀ / Δ) *
    Theory.Sites.cutLogBudget S n (D k) * a k ^ 2
  set x : ℕ → ℝ := fun k ↦ Real.exp (c k / 2)
  have hx0 : ∀ k, 0 < x k := fun k ↦ Real.exp_pos _
  have hx : ∀ k < m, ∀ f, 0 < f → ∀ L, IsFeasibleFilter f (a k) L →
      ‖toEuclideanLin (Theory.Sites.place (D k) L) Ω‖ ≤ x k := by
    intro k hk f hf L hL
    have h2 := norm_localLift_sq_le_exp hsupp hherm hc₀ hnorm hΩ hΔ heig hgap hf (ha k) (ha2 k) hL
      (hu k hk)
    have hxk : x k ^ 2 = Real.exp (c k) := by
      simp only [x]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have : ‖toEuclideanLin (Theory.Sites.place (D k) L) Ω‖ ^ 2 ≤ x k ^ 2 := by
      rw [hxk]; exact h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (hx0 k).le two_ne_zero).mp this
  have hs : 0 < √(1 - E / Δ) := Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hΔ]; exact hEΔ)
  set B := (∏ k ∈ Finset.range m, x k) / √(1 - E / Δ) ^ m
  have hB0 : 0 < B := div_pos (Finset.prod_pos fun k _ ↦ hx0 k) (pow_pos hs m)
  have hB : ∀ K : (i : Fin m) → Matrix (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i))
      (Theory.Sites.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j)) →
      ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤ B := by
    intro K hK
    have h1 := hcompare x (fun k ↦ (hx0 k).le) hx K hK
    rw [le_div_iff₀ (pow_pos hs m), mul_comm]
    exact h1
  have hup := neg_two_mul_log_le_entropy σ₀ X T hT hXT a ha m hΩ hB0 hB
  -- evaluate `log B`
  have hlogB : Real.log B = ∑ k ∈ Finset.range m, c k / 2 - m * (Real.log (1 - E / Δ) / 2) := by
    simp only [B, x]
    rw [Real.log_div (Finset.prod_pos fun k _ ↦ hx0 k).ne' (pow_pos hs m).ne',
      Real.log_prod (fun k _ ↦ (Real.exp_pos _).ne'), Real.log_pow, Real.log_sqrt
        (by rw [sub_nonneg, div_le_one hΔ]; exact hEΔ.le)]
    simp only [Real.log_exp]
  rw [hlogB] at hup
  have hsplit : ∑ k ∈ Finset.range m, c k = -∑ k ∈ Finset.range m, a k * Theory.Sites.regionEntropy Ω
      (D k) +
      ∑ k ∈ Finset.range m, 1024 * Real.exp 1 * (c₀ / Δ) *
        Theory.Sites.cutLogBudget S n (D k) * a k ^ 2 := by
    simp only [c, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  have hdiv : ∑ k ∈ Finset.range m, c k / 2 = (∑ k ∈ Finset.range m, c k) / 2 := by
    rw [Finset.sum_div]
  rw [hdiv, hsplit] at hup
  have hlhs : ∑ j ∈ Finset.range m, a j *
      (Theory.Sites.regionEntropy Ω (X ∪ T j) - Theory.Sites.regionEntropy Ω (T j)) =
      ∑ k ∈ Finset.range m, a k * Theory.Sites.regionEntropy Ω (D k) -
        ∑ j ∈ Finset.range m, a j * Theory.Sites.regionEntropy Ω (T j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs]
  linarith

/-- Combining the two norm comparisons with a quadratic energy budget of coefficient
`κ ≥ 1` gives the weighted conditional-entropy bound, with loss `-m log (1 - E/Δ)`.
The norm comparison is derived for the same zero-floor family used in the entropy
argument.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 443–556; TNLean
one-dimensional note, `part1_arealaw.tex`, `eq:energy`, lines 517–522. -/
theorem sum_mul_condEntropy_le_quadratic (X : Finset V) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hXT : ∀ j, Disjoint X (T j)) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : ‖Ω‖ = 1) {ι : Type*} [Fintype ι] (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (S i))
        (hherm : ∀ i, (h i).IsHermitian)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hnorm : ∀ i, ‖h i‖ ≤ c₀)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ X ∪ T j) ∧ ∃ v ∈ S i, v ∉ X ∪ T j) →
      ((∃ v ∈ S i, v ∈ X ∪ T j') ∧ ∃ v ∈ S i, v ∉ X ∪ T j') → j = j')
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {m : ℕ} {E : ℝ} (hEΔ : E < Δ) (hE : ∑ j ∈ Finset.range m,
      κ * a j ^ 2 * ∑ i ∈ Theory.Sites.crossingTerms S (X ∪ T j), supportDim n (S i) ^ 2 * c₀ ≤ E)
    (hu : ∀ j < m, a j / (1 - a j) ≤
      tailRadius (c₀ / Δ) (Theory.Sites.cutLogBudget S n (X ∪ T j))) :
    ∑ j ∈ Finset.range m, a j *
        (Theory.Sites.regionEntropy Ω (X ∪ T j) - Theory.Sites.regionEntropy Ω (T j)) ≤
      Theory.Sites.regionEntropy Ω X + ∑ j ∈ Finset.range m, 1024 * Real.exp 1 * (c₀ / Δ) *
        Theory.Sites.cutLogBudget S n (X ∪ T j) * a j ^ 2 -
        m * Real.log (1 - E / Δ) := by
  refine sum_mul_condEntropy_le_of_norm_comparison X T hT hXT a ha ha2 hΩ
    h S hsupp hherm hc₀ hnorm hΔ heig hgap hEΔ hu ?_
  intro x hx0 hx K hK
  exact pow_sqrt_mul_norm_le_of_zero_floor_quadratic (fun j ↦ X ∪ T j)
    (fun i j hij ↦ Finset.union_subset_union le_rfl (hT i j hij)) a ha ha2 hΩ
    h S hsupp hherm hnorm hsingle hΔ heig hgap hκ hEΔ hE hx0 hx hK

/-- If the weights sum to two, strong subadditivity turns the quadratic weighted bound
with coefficient `κ ≥ 1` into the buffer inequality
`2 S(X | T′) ≤ S(X) + ∑_{j<m} 1024 e (c₀/Δ) ℬ_j a_j² - m log (1 - E/Δ)`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 556–568,
`eq:initial-buffer-discount`; TNLean one-dimensional note, `part1_arealaw.tex`,
`eq:energy`, lines 517–522. -/
theorem two_mul_condEntropy_le_quadratic (X : Finset V) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hXT : ∀ j, Disjoint X (T j)) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : ‖Ω‖ = 1) {ι : Type*} [Fintype ι] (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (S i))
        (hherm : ∀ i, (h i).IsHermitian)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hnorm : ∀ i, ‖h i‖ ≤ c₀)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ X ∪ T j) ∧ ∃ v ∈ S i, v ∉ X ∪ T j) →
      ((∃ v ∈ S i, v ∈ X ∪ T j') ∧ ∃ v ∈ S i, v ∉ X ∪ T j') → j = j')
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {m : ℕ} {E : ℝ} (hEΔ : E < Δ) (hE : ∑ j ∈ Finset.range m,
      κ * a j ^ 2 * ∑ i ∈ Theory.Sites.crossingTerms S (X ∪ T j), supportDim n (S i) ^ 2 * c₀ ≤ E)
    (hu : ∀ j < m, a j / (1 - a j) ≤
      tailRadius (c₀ / Δ) (Theory.Sites.cutLogBudget S n (X ∪ T j)))
    (hmass : ∑ j ∈ Finset.range m, a j = 2) {T' : Finset V} (hXT' : Disjoint X T')
    (hTT' : ∀ j < m, T j ⊆ T') :
    2 * (Theory.Sites.regionEntropy Ω (X ∪ T') - Theory.Sites.regionEntropy Ω T') ≤
      Theory.Sites.regionEntropy Ω X + ∑ j ∈ Finset.range m, 1024 * Real.exp 1 * (c₀ / Δ) *
        Theory.Sites.cutLogBudget S n (X ∪ T j) * a j ^ 2 -
        m * Real.log (1 - E / Δ) := by
  have hmain := sum_mul_condEntropy_le_quadratic X T hT hXT a ha ha2 hΩ
    h S hsupp hherm hc₀ hnorm hsingle hΔ heig hgap hκ hEΔ hE hu
  refine le_trans ?_ hmain
  rw [← hmass, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (ha j).le
  exact regionEntropy_cond_anti hXT' (hTT' j (Finset.mem_range.mp hj)) Ω

/-- **The entropy discount from a buffer.** Under the hypotheses of `sum_mul_condEntropy_le`,
if the weights have total mass `∑_{j<m} a_j = 2` and every `T_j` lies in a region `T` disjoint
from `X`, then
`2 S(X | T) ≤ S(X) + ∑_{j<m} 1024 e ϑ ℬ_j a_j² - m log (1 - E/Δ)`,
where `S(X | T) = S(X ∪ T) - S(T)`.
Area-law manuscript, proof of Lemma 3.2, `02-initial.tex`, lines 556–568, the step to
`eq:initial-buffer-discount` by strong subadditivity. -/
theorem two_mul_condEntropy_le (X : Finset V) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hXT : ∀ j, Disjoint X (T j)) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : ‖Ω‖ = 1) {ι : Type*} [Fintype ι] (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (hsupp : ∀ i, Theory.Sites.IsSupportedOn (h i) (S i))
        (hherm : ∀ i, (h i).IsHermitian)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hnorm : ∀ i, ‖h i‖ ≤ c₀)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ X ∪ T j) ∧ ∃ v ∈ S i, v ∉ X ∪ T j) →
      ((∃ v ∈ S i, v ∈ X ∪ T j') ∧ ∃ v ∈ S i, v ∉ X ∪ T j') → j = j')
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    {m : ℕ} {E : ℝ} (hEΔ : E < Δ) (hE : ∑ j ∈ Finset.range m,
      4 * a j ^ 2 * ∑ i ∈ Theory.Sites.crossingTerms S (X ∪ T j), supportDim n (S i) ^ 2 * c₀ ≤ E)
    (hu : ∀ j < m, a j / (1 - a j) ≤
      tailRadius (c₀ / Δ) (Theory.Sites.cutLogBudget S n (X ∪ T j)))
    (hmass : ∑ j ∈ Finset.range m, a j = 2) {T' : Finset V} (hXT' : Disjoint X T')
    (hTT' : ∀ j < m, T j ⊆ T') :
    2 * (Theory.Sites.regionEntropy Ω (X ∪ T') - Theory.Sites.regionEntropy Ω T') ≤
      Theory.Sites.regionEntropy Ω X + ∑ j ∈ Finset.range m, 1024 * Real.exp 1 * (c₀ / Δ) *
        Theory.Sites.cutLogBudget S n (X ∪ T j) * a j ^ 2 -
        m * Real.log (1 - E / Δ) := by
  exact two_mul_condEntropy_le_quadratic (κ := 4) X T hT hXT a ha ha2 hΩ h S hsupp hherm hc₀
    hnorm hsingle hΔ heig hgap (by norm_num) hEΔ hE hu hmass hXT' hTT'

end Theory.Buffer

end
