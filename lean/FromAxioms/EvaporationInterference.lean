import FromAxioms.EvaporationFresh

/-!
# Interference against a single fixed radiation mode

Choose any one trial and a basis mode with positive limiting probability.
At fixed output modes the two-arm determinant is nonnegative. Given
the physical tests, energy control and trace retention, vanishing of
these determinants on fresh trials plus one mass and one flag test is
equivalent to recovery. The window version also proves trace retention.
-/

namespace FromAxioms.EvaporationInterference
open Filter EvaporationAnchor EvaporationCollapse EvaporationOrder EvaporationProblem
open EvaporationIncoming EvaporationDynamics EvaporationAccounting EvaporationTests
open EvaporationRadiation EvaporationVerdict EvaporationRecords
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {D : Theory H K J}
    {S : Setup H K J} {e : Evidence S}

omit [CompleteSpace H] [CompleteSpace K] in
/-- The determinant for a pair of input/output tests. All three
entries are matrix elements for two coherent arms with
a reference qubit. -/
def gap (F : H → H → K → K → ℂ) (ψ a : H) (x y : K) : ℝ :=
  (F ψ ψ x x).re * (F a a y y).re - ‖F ψ a x y‖ ^ 2

omit [CompleteSpace H] [CompleteSpace K] in
theorem gap_nonneg {I : Type} [Fintype I] (T : Emission H K I) (ψ a : H) (x y : K) :
    0 ≤ gap T.radiation ψ a x y := by
  rw [gap,← T.gram,← T.gram,← T.gram]
  have he (v : H) (w : K) : (⟪T.slice v w,T.slice v w⟫_ℂ).re = ‖T.slice v w‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [he,he,mul_comm,← mul_pow]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (norm_inner_le_norm _ _))

theorem gap_limit (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission)
    (ψ a : H) (x y : K) :
    Tendsto (fun z => gap (D.emission z).radiation ψ a x y)
      Procedure.cutoffFirst.tail (𝓝 (gap (late D) ψ a x y)) := by
  have hf := matrix _ hc
  exact (((Complex.continuous_re.tendsto _).comp (hf ψ ψ x x)).mul
    ((Complex.continuous_re.tendsto _).comp (hf a a y y))).sub ((hf ψ a x y).norm.pow 2)

theorem diagonal (h : Valid e) (v : Trial S.F) :
    HasSum (fun i => (late S.D v.ψ v.ψ (e.basis i) (e.basis i)).re) 1 := by
  have ht := (h.limits.tracked_first.trace v.ψ v.ψ).map Complex.reCLM Complex.continuous_re
  have he : (⟪v.ψ,v.ψ⟫_ℂ).re = ‖v.ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [v.unit,one_pow] at he
  rw [← he]
  exact ht

/-- For every choice of trial at least one fixed basis detector
has a strictly positive limiting probability on it. -/
theorem detector (h : Valid e) (v : Trial S.F) :
    ∃ j, 0 < (late S.D v.ψ v.ψ (e.basis j) (e.basis j)).re := by
  by_contra! hn
  have hh (j : e.modes) : (late S.D v.ψ v.ψ (e.basis j) (e.basis j)).re = 0 :=
    (hn j).antisymm ((EvaporationAnchor.channel h.limits.tracked_first.matrix_cauchy).positive _ _)
  have ht := (diagonal h v).tsum_eq
  simp only [hh,tsum_zero] at ht
  exact zero_ne_one ht

/-- Equality of the squared column norm with a positive diagonal
probability gives a unit detector with unit response. The limiting
channel need not have been assumed pure. -/
theorem hit_of_saturated (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission)
    {a : H} (ha : ‖a‖ = 1) {y : K} (hp : 0 < (late D a a y y).re)
    {A : H →L[ℂ] K} (hA : ∀ ψ z, late D ψ a z y = ⟪z,A ψ⟫_ℂ)
    (hs : ‖A a‖ ^ 2 = (late D a a y y).re) :
    ∃ x : K, Nonempty (Column D a x) := by
  have hn : ‖A a‖ ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 2 ≠ 0)] at hs; exact hp.ne hs
  let x := ((‖A a‖ : ℂ)⁻¹) • A a
  have hx : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hn
  have hh : ‖late D a a x y‖ = ‖A a‖ := by
    have he : A a = (‖A a‖ : ℂ) • x := by
      dsimp only [x]
      rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn),one_smul]
    rw [hA]
    nth_rw 1 [he]
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hx,RCLike.ofReal_one,
      one_pow,mul_one,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hb : (late D a a x x).re ≤ 1 := by
    have ht : ‖late D a a x x‖ ≤ ‖a‖ * (‖a‖ * ‖x‖) * ‖x‖ :=
      le_of_tendsto (matrix _ hc a a x x).norm (.of_forall fun z =>
        (D.emission z).radiation_bound _ _ _ _)
    rw [ha,hx,one_mul,one_mul,one_mul] at ht
    exact (Complex.re_le_norm _).trans ht
  have hl : 1 ≤ (late D a a x x).re := by
    have ht := ge_of_tendsto (gap_limit hc a a x y)
      (.of_forall fun z => gap_nonneg (D.emission z) _ _ _ _)
    rw [gap,hh,hs,sub_nonneg] at ht
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hp
  refine ⟨x,Column.exists_of_hit hc ha hx (Complex.ext (hb.antisymm hl) ?_)⟩
  have he := congrArg Complex.im ((EvaporationAnchor.channel hc).adjoint a a x x)
  rw [Complex.conj_im] at he
  rw [Complex.one_im]
  linarith

/-- Every column with this anchor is a known scalar times the one
reconstructed from the unit response. -/
theorem column_eq {a : H} {x : K} (C : Column D a x) {y : K}
    {A : H →L[ℂ] K} (hA : ∀ ψ z, late D ψ a z y = ⟪z,A ψ⟫_ℂ) (ψ : H) :
    A ψ = ⟪x,y⟫_ℂ • C.V ψ := by
  refine ext_inner_left ℂ fun z => ?_
  rw [← hA,(EvaporationAnchor.channel C.cauchy).adjoint,C.anchored,
    map_mul,inner_conj_symm,inner_conj_symm,inner_smul_right]

theorem gap_zero (h : Valid e) (hu : Unitary S e.order) (ψ a : H) (x y : K) :
    gap (late S.D) ψ a x y = 0 := by
  let _ := h.physical.setup.nontrivial
  obtain ⟨_,V,_,hV⟩ := (endpoint _ _ h.limits.tracked_first).mp (h.order.mp hu)
  rw [gap,late,hV,hV,hV,← inner_conj_symm (V ψ) x,← inner_conj_symm (V a) y,
    Complex.mul_conj,Complex.mul_conj,Complex.ofReal_re,Complex.ofReal_re,
    norm_mul,Complex.norm_conj,mul_pow,Complex.sq_norm,Complex.sq_norm,sub_self]

theorem column_sum (h : Valid e) (v w : Trial S.F) {y : K}
    (hg : ∀ i, gap (late S.D) w.ψ v.ψ (e.basis i) y = 0) :
    HasSum (fun i => ‖late S.D w.ψ v.ψ (e.basis i) y‖ ^ 2) (late S.D v.ψ v.ψ y y).re := by
  have ht := (diagonal h w).mul_right (late S.D v.ψ v.ψ y y).re
  rw [one_mul] at ht
  convert! ht using 1
  funext i
  exact (sub_eq_zero.mp (hg i)).symm

variable {ι : Type}

/-- A column is measured using finite windows. The physical
limits are taken on each fixed finite set of output modes. -/
theorem window_sum (hk : KernelCauchy Procedure.cutoffFirst.tail D.emission)
    (b : HilbertBasis ι ℂ K) (ψ a : H) (y : K) (p : ℝ) :
    Windows Procedure.cutoffFirst.tail
      (fun s z => ∑ i ∈ s, ‖(D.emission z).radiation ψ a (b i) y‖ ^ 2) p ↔
      HasSum (fun i => ‖late D ψ a (b i) y‖ ^ 2) p := by
  have ht (s : Finset ι) : Tendsto
      (fun z => ∑ i ∈ s, ‖(D.emission z).radiation ψ a (b i) y‖ ^ 2)
      Procedure.cutoffFirst.tail (𝓝 (∑ i ∈ s, ‖late D ψ a (b i) y‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (matrix _ hk ψ a (b i) y).norm.pow 2
  exact windows_iff ht

/-- A positive fixed detector and equality of its interference sums
for all fresh trials yield a common response column, without an
assumption on the trace of the limiting radiation. -/
theorem saturated (hk : KernelCauchy Procedure.cutoffFirst.tail S.D.emission)
    (b : HilbertBasis ι ℂ K) (v : Trial S.F) {y : K}
    (hp : 0 < (late S.D v.ψ v.ψ y y).re)
    (hs : ∀ w : Trial S.F,
      HasSum (fun i => ‖late S.D w.ψ v.ψ (b i) y‖ ^ 2) (late S.D v.ψ v.ψ y y).re) :
    ∃ (x : K) (C : Column S.D v.ψ x), ∀ w : Trial S.F, ‖C.V w.ψ‖ = 1 := by
  obtain ⟨A,hA⟩ := column hk v.ψ y
  have hn (w : Trial S.F) : ‖A w.ψ‖ ^ 2 = (late S.D v.ψ v.ψ y y).re := by
    have he := hs w
    simp only [hA] at he ⊢
    exact (EvaporationDensity.parseval b (A w.ψ)).unique he
  obtain ⟨x,⟨C⟩⟩ := hit_of_saturated hk v.unit hp hA (hn v)
  have ht := hn v
  rw [column_eq C hA,C.maps,norm_smul,C.normalized,mul_one] at ht
  refine ⟨x,C,fun w => ?_⟩
  have hu := hn w
  rw [column_eq C hA,norm_smul,mul_pow,ht] at hu
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact mul_left_cancel₀ hp.ne' (by rwa [mul_one])

/-- With a certified trace, saturation can be checked one entry
at a time. The reference detector only has to click with positive
limiting probability on the chosen trial. -/
theorem fixed (h : Valid e) (hc : EnergyTight S) (v : Trial S.F)
    {y : K} (hp : 0 < (late S.D v.ψ v.ψ y y).re) :
    Unitary S e.order ↔
      Tendsto (e.calibration.scene v).mass atTop (𝓝 0) ∧
      Tendsto (fun z => (S.D.emission z).remnant v.ψ) Procedure.cutoffFirst.tail (𝓝 0) ∧
      ∀ (w : Trial S.F) (i : e.modes),
        Tendsto (fun z => gap (S.D.emission z).radiation w.ψ v.ψ (e.basis i) y)
          Procedure.cutoffFirst.tail (𝓝 0) := by
  have hk := h.limits.tracked_first.matrix_cauchy
  constructor
  · intro hu
    obtain ⟨hm,hr,_⟩ := (EvaporationFresh.criterion h hc v).mp hu
    refine ⟨hm,hr,fun w i => ?_⟩
    have ht := gap_limit hk w.ψ v.ψ (e.basis i) y
    rwa [gap_zero h hu] at ht
  · rintro ⟨hm,hr,hg⟩
    have hs (w : Trial S.F) := column_sum h v w (y := y) fun i =>
      tendsto_nhds_unique (gap_limit hk _ _ _ _) (hg w i)
    obtain ⟨_,C,hh⟩ := saturated hk e.basis v hp hs
    exact h.order.mpr (recovery_fixed.mp
      (EvaporationFresh.reconstruct h.physical hc h.limits.continuum v C hm hr hh)).2

/-- A persistent positive reading at late samples. -/
def Persistent {α : Type} (L : Filter α) (f : α → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in L, δ ≤ f z

private theorem persists {α : Type} {L : Filter α} [L.NeBot] {f : α → ℝ} {m : ℝ}
    (ht : Tendsto f L (𝓝 m)) (hm : 0 ≤ m) :
    (¬ Tendsto f L (𝓝 0)) ↔ Persistent L f := by
  constructor
  · intro h
    have hp : 0 < m := lt_of_le_of_ne hm (by rintro rfl; exact h ht)
    exact ⟨_, half_pos hp,
      (ht.eventually (lt_mem_nhds (half_lt_self hp))).mono fun _ hδ => hδ.le⟩
  · rintro ⟨δ,hδ,hd⟩ hz
    exact hδ.not_ge (ge_of_tendsto hz hd)

/-- Any failure is visible at a fixed trial and fixed modes, with
a nonvanishing margin. No cutoff-dependent output vector is needed. -/
theorem negative (h : Valid e) (hc : EnergyTight S) (v : Trial S.F)
    {y : K} (hp : 0 < (late S.D v.ψ v.ψ y y).re) :
    ¬ Unitary S e.order ↔
      Persistent atTop (e.calibration.scene v).mass ∨
      Persistent Procedure.cutoffFirst.tail (fun z => (S.D.emission z).remnant v.ψ) ∨
      ∃ (w : Trial S.F) (i : e.modes), Persistent Procedure.cutoffFirst.tail
        (fun z => gap (S.D.emission z).radiation w.ψ v.ψ (e.basis i) y) := by
  have ht := h.limits.tracked_first
  rw [fixed h hc v hp,not_and_or,not_and_or,
    persists (hc.bondi h v).1 (hc.final h (h.physical.setup.domain v)).nonnegative.1,
    persists (ht.remnant_limit v.ψ v.unit) (ht.probability v.ψ v.unit).1]
  simp only [not_forall]
  refine or_congr Iff.rfl (or_congr Iff.rfl
    (exists_congr fun w => exists_congr fun i => ?_))
  have hg := gap_limit ht.matrix_cauchy w.ψ v.ψ (e.basis i) y
  exact persists hg (ge_of_tendsto hg (.of_forall fun z => gap_nonneg (S.D.emission z) _ _ _ _))

/-- A version of the positive target with no late trace or late
remnant convergence premise for arbitrary inputs. Only one column
of interference measurements on fresh trials is required. -/
theorem positive (v : Trial S.F) :
    EvaporationQuestion.Positive S ↔
      EvaporationInput.Visible S ∧ EnergyTight S ∧
      ∃ (E : Comparison S) (ι : Type) (b : HilbertBasis ι ℂ K), E.Physical ∧
        FirstStage (I := J) b .cutoffFirst S.D.emission ∧
        KernelCauchy Procedure.cutoffFirst.tail S.D.emission ∧
        Tendsto (E.scene v).mass atTop (𝓝 0) ∧
        Tendsto (fun z => (S.D.emission z).remnant v.ψ) Procedure.cutoffFirst.tail (𝓝 0) ∧
        ∃ j, 0 < (late S.D v.ψ v.ψ (b j) (b j)).re ∧ ∀ w : Trial S.F,
          Windows Procedure.cutoffFirst.tail
            (fun s z => ∑ i ∈ s, ‖(S.D.emission z).radiation w.ψ v.ψ (b i) (b j)‖ ^ 2)
            (late S.D v.ψ v.ψ (b j) (b j)).re := by
  constructor
  · rintro ⟨hi,hc,e,h,hu⟩
    have hk := h.limits.tracked_first.matrix_cauchy
    obtain ⟨j,hp⟩ := detector h v
    obtain ⟨hm,hr,_⟩ := (EvaporationFresh.criterion h hc v).mp hu
    refine ⟨hi,hc,e.calibration,e.modes,e.basis,h.physical,h.limits.continuum,hk,
      hm,hr,j,hp,fun w => ?_⟩
    exact (window_sum hk e.basis _ _ _ _).mpr
      (column_sum h v w (fun _ => gap_zero h hu _ _ _ _))
  · rintro ⟨hi,hc,E,ι,b,h,hf,hk,hm,hr,j,hp,hs⟩
    obtain ⟨_,C,hh⟩ := saturated hk b v hp (fun w => (window_sum hk b _ _ _ _).mp (hs w))
    exact ⟨hi,hc,EvaporationFresh.reconstruct h hc hf v C hm hr hh⟩

end
end FromAxioms.EvaporationInterference
