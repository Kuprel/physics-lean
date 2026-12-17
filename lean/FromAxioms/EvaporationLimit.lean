import FromAxioms.EvaporationEndpoint

/-!
# Removing a regulator in the evaporation test

All matrix elements refer to fixed input and output Hilbert spaces.
The filter L may describe a joint limit or an order of limits. Its
choice and the common identification of states are physical inputs.

A finite sum of output matrix elements passes to the limit. An infinite
trace needs an additional check. We give an exact criterion and an example
in which every regulated map is isometric but all probability escapes.
-/

namespace FromAxioms.EvaporationEndpoint
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι α : Type} (b : HilbertBasis ι ℂ K)
    (L : Filter α) (F : α → H → H → K → K → ℂ)
    (Φ : H → H → K → K → ℂ)

def MatrixLimit : Prop :=
  ∀ ψ χ x y, Tendsto (fun n => F n ψ χ x y) L (𝓝 (Φ ψ χ x y))

/-- Fix a sufficiently large finite set of outgoing modes before taking
the limit. The required regulator accuracy can depend on that finite set. -/
def TraceWindows : Prop :=
  ∀ ψ χ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset ι in atTop, ∀ᶠ n in L,
    dist (∑ i ∈ s, F n ψ χ (b i) (b i)) ⟪χ, ψ⟫_ℂ < ε

variable {L F Φ} [L.NeBot]

theorem trace_windows (h : MatrixLimit L F Φ) :
    CompleteTrace b Φ ↔ TraceWindows b L F := by
  classical
  have hd (ψ χ : H) (s : Finset ι) :
      Tendsto (fun n => dist (∑ i ∈ s, F n ψ χ (b i) (b i)) ⟪χ, ψ⟫_ℂ)
        L (𝓝 (dist (∑ i ∈ s, Φ ψ χ (b i) (b i)) ⟪χ, ψ⟫_ℂ)) := by
    have ht : Tendsto (fun n => ∑ i ∈ s, F n ψ χ (b i) (b i))
        L (𝓝 (∑ i ∈ s, Φ ψ χ (b i) (b i))) :=
      tendsto_finsetSum _ (fun i _ => h ψ χ (b i) (b i))
    exact ht.dist tendsto_const_nhds
  constructor
  · intro ht ψ χ ε hε
    have hs := ht ψ χ
    rw [HasSum, Metric.tendsto_nhds] at hs
    filter_upwards [hs ε hε] with s h'
    exact (hd ψ χ s).eventually (gt_mem_nhds h')
  · intro hw ψ χ
    rw [HasSum, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hw ψ χ (ε / 2) (half_pos hε)] with s hs
    exact lt_of_le_of_lt (le_of_tendsto (hd ψ χ s) (hs.mono fun _ h' => h'.le))
      (half_lt_self hε)

omit [L.NeBot] in
/-- A sufficient estimate for the trace test. A weight w with finite
sublevel sets controls modes that can escape any given finite set.
No summable envelope independent of the regulator is needed. -/
theorem windows_of_moment (w : ι → ℝ)
    (proper : ∀ a : ℝ, ∃ s : Finset ι, ∀ i ∉ s, a ≤ w i)
    (ht : ∀ᶠ n in L, CompleteTrace b (F n))
    (hb : ∀ ψ χ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in L, ∀ s : Finset ι,
      ∑ i ∈ s, w i * ‖F n ψ χ (b i) (b i)‖ ≤ C) :
    TraceWindows b L F := by
  classical
  intro ψ χ ε hε
  obtain ⟨C, hC, bound⟩ := hb ψ χ
  obtain ⟨s₀, h₀⟩ := proper (C / (ε / 2))
  filter_upwards [eventually_ge_atTop s₀] with s hs
  filter_upwards [ht, bound] with n hn hbound
  let f (i : ι) := F n ψ χ (b i) (b i)
  have hlim : Tendsto (fun t : Finset ι => ∑ i ∈ t, f i) atTop
      (𝓝 ⟪χ, ψ⟫_ℂ) := hn ψ χ
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto (tendsto_const_nhds.dist hlim)
  filter_upwards [eventually_ge_atTop s] with t hst
  change dist (∑ i ∈ s, f i) (∑ i ∈ t, f i) ≤ ε / 2
  rw [dist_eq_norm, norm_sub_rev, ← Finset.sum_sdiff_eq_sub hst]
  refine (norm_sum_le _ _).trans ?_
  apply le_of_mul_le_mul_left _ (div_pos hC (half_pos hε))
  rw [Finset.mul_sum, div_mul_cancel₀ _ (half_pos hε).ne']
  refine (Finset.sum_le_sum ?_).trans (hbound (t \ s))
  intro i hi
  exact mul_le_mul_of_nonneg_right
    (h₀ i (fun h => (Finset.mem_sdiff.mp hi).2 (hs h))) (norm_nonneg _)

private theorem agree {f g : α → ℂ} {a c : ℂ}
    (hf : Tendsto f L (𝓝 a)) (hg : Tendsto g L (𝓝 c)) :
    a = c ↔ Tendsto (fun n => f n - g n) L (𝓝 0) := by
  constructor
  · rintro rfl
    simpa using hf.sub hg
  · exact fun hz => sub_eq_zero.mp (tendsto_nhds_unique (hf.sub hg) hz)

/-- With convergent matrix elements and remnant probabilities, the
remaining tests can all be made on regulated data. There is no hypothesis
that the regulated maps themselves are isometries. -/
theorem limit_criterion [Nontrivial H]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)
    {r : α → H → ℝ} {remnant : H → ℝ}
    (h : MatrixLimit L F Φ) (hc : Channel Φ)
    (hr : ∀ ψ, Tendsto (fun n => r n ψ) L (𝓝 (remnant ψ))) :
    Scatters U W remnant Φ ↔
      (∀ ψ, ‖ψ‖ = 1 → Tendsto (fun n => r n ψ) L (𝓝 0)) ∧
      TraceWindows b L F ∧
      (∀ ψ χ x y a z, Tendsto (fun n =>
        F n ψ χ x y * F n a a z z - F n ψ a x z * F n a χ z y) L (𝓝 0)) ∧
      (∀ t ψ χ x y, Tendsto (fun n =>
        F n (U t ψ) χ (W t x) y - F n ψ χ x y) L (𝓝 0)) := by
  have h0 (ψ : H) : remnant ψ = 0 ↔ Tendsto (fun n => r n ψ) L (𝓝 0) :=
    ⟨fun hz => hz ▸ hr ψ, tendsto_nhds_unique (hr ψ)⟩
  have hm (ψ χ : H) (x y : K) (a : H) (z : K) :=
    agree ((h ψ χ x y).mul (h a a z z)) ((h ψ a x z).mul (h a χ z y))
  have he (t : ℝ) (ψ χ : H) (x y : K) :=
    agree (h (U t ψ) χ (W t x) y) (h ψ χ x y)
  simp only [criterion b U W remnant Φ hc, trace_windows b h, Minors, Energy, h0, hm, he]

section Escape
variable (e : HilbertBasis ℕ ℂ K)

/-- Move the entire input into the nth basis mode of the same space. -/
def moving (n : ℕ) : ℂ →ₗᵢ[ℂ] K where
  toLinearMap := LinearMap.toSpanSingleton ℂ K (e n)
  norm_map' z := by
    change ‖z • e n‖ = ‖z‖
    rw [norm_smul, e.orthonormal.1 n, mul_one]

def escaping (n : ℕ) (ψ χ : ℂ) (x y : K) :=
  ⟪x, moving e n ψ⟫_ℂ * ⟪moving e n χ, y⟫_ℂ

theorem escaping_scatters (n : ℕ) :
    Scatters (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
      (fun _ => LinearIsometryEquiv.refl ℂ K) (fun _ => 0) (escaping e n) :=
  ⟨fun _ _ => rfl, moving e n, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem escaping_limit : MatrixLimit atTop (escaping e) (fun _ _ _ _ => 0) := by
  intro ψ χ x y
  have h := (e.summable_inner_mul_inner x y).tendsto_atTop_zero
  have he (n : ℕ) : escaping e n ψ χ x y =
      (ψ * conj χ) * (⟪x, e n⟫_ℂ * ⟪e n, y⟫_ℂ) := by
    change ⟪x, ψ • e n⟫_ℂ * ⟪χ • e n, y⟫_ℂ = _
    rw [inner_smul_right, inner_smul_left, mul_mul_mul_comm]
  simp_rw [he]
  simpa using h.const_mul (ψ * conj χ)

theorem escaping_fails_windows : ¬ TraceWindows e atTop (escaping e) := by
  intro hw
  have ht := ((trace_windows e (escaping_limit e)).2 hw (1 : ℂ) 1).tsum_eq
  simp at ht

end Escape
end
end FromAxioms.EvaporationEndpoint
