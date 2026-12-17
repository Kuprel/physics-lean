import FromAxioms.TranslatedPreparation
import FromAxioms.CutStateInvariance

/-!
# Reduction to bounded preparations with finite translation energy

A one-sided average stays on the complementary side of the earliest
cut. Normalizing costs at most a factor two for small averaging times.
The bound is uniform in the averaging time for each fixed preparation.
The outer graph truncation does not need a uniform bound.
-/

namespace FromAxioms.RelativeGraph
noncomputable section
open scoped InnerProductSpace ClosedSubmodule
open Filter Topology CutEntropy MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : Motion H} {a : H}

theorem smooth_sequence (cont : ∀ x, Continuous (fun t => A.Z t x))
    (fix : ∀ t, A.Z t a = a) (back : A.Backward M)
    (x : States H) (T : M.toStarSubalgebra) (e : x.val = T.val a) :
    ∃ y : ℕ → States H, Tendsto y atTop (𝓝 x) ∧
      ∀ n, (∃ B : M.toStarSubalgebra, (y n).val = B.val a ∧ ‖B.val‖ ≤ 2*‖T.val‖) ∧
        Differentiable ℝ (fun t => A.Z t (y n).val) ∧ ∃ E, Energy A.Z (y n).val E := by
  obtain ⟨δ,_,pos,hδ⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have lim := (A.past_limit cont x.val).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hδ,Eventually.of_forall pos⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (lim.norm.eventually (lt_mem_nhds (show (1:ℝ)/2 < ‖x.val‖ by rw [x.property];norm_num)))
  let v := fun n => A.past x.val (δ (n+N))
  have lo (n) : 1/2 < ‖v n‖ := hN _ (Nat.le_add_left N n)
  have hp (n) : 0 < ‖v n‖ := lt_trans (by norm_num) (lo n)
  let y : ℕ → States H := fun n => ⟨‖v n‖⁻¹ • v n,by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le,inv_mul_cancel₀ (hp n).ne']⟩
  refine ⟨y,tendsto_subtype_rng.mpr ?_,fun n => ⟨?_,?_⟩⟩
  · have l : Tendsto v atTop (𝓝 x.val) := lim.comp (tendsto_add_atTop_nat N)
    simpa only [x.property,inv_one,one_smul] using!
      (l.norm.inv₀ (by rw [x.property]; norm_num)).smul l
  · obtain ⟨B,hb,w⟩ := A.past_prepared cont back fix T (pos (n+N))
    have eq : v n = B.val a := by unfold v; rw [e,w]
    refine ⟨⟨(↑(‖v n‖⁻¹):ℂ) • B.val,
      M.toStarSubalgebra.toSubalgebra.toSubmodule.smul_mem _ B.property⟩,?_,?_⟩
    · change ‖v n‖⁻¹ • v n = (↑(‖v n‖⁻¹):ℂ) • B.val a
      rw [Complex.coe_smul,← eq]
    change ‖(↑(‖v n‖⁻¹):ℂ) • B.val‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le]
    exact mul_le_mul (by rw [inv_le_iff_one_le_mul₀ (hp n)];linarith [lo n])
      hb (norm_nonneg _) (by norm_num)
  have d : Differentiable ℝ (fun t => A.Z t (y n).val) := by
    change Differentiable ℝ (fun t => A.Z t (‖v n‖⁻¹ • v n))
    simp only [← Complex.coe_smul (‖v n‖⁻¹),map_smul]
    exact (A.smooth_past cont x.val (δ (n+N))).const_smul _
  exact ⟨d,A.energy_of_smooth (d 0)⟩

variable {N : ℝ → VonNeumannAlgebra H}
    (inc : Monotone (fun t => (N t).toStarSubalgebra))
    (a : H) (ha : ‖a‖ = 1) (cyc : ∀ t, Cyclic (N t).toStarSubalgebra a)

/-- The regular representative need only induce the smoothed state on
the right at the earliest cut. In particular no finiteness of the left
entropy of the original preparation is required. -/
theorem smooth_reduction (cont : ∀ x, Continuous (fun t => A.Z t x))
    (fix : ∀ t, A.Z t a = a) (x : States H) {h : ℝ} (hh : 0 ≤ h)
    (back : A.Backward (N (-h)))
    (i : Integrable ((family inc a ha cyc).deficit x (-h)) spectralMeasure)
    (reg : ∀ y : States H, (∃ B : (N (-h)).toStarSubalgebra, y.val = B.val a) →
      Differentiable ℝ (fun t => A.Z t y.val) → ∀ E, Energy A.Z y.val E →
      ∃ (w : States H) (L : ℝ → ℝ), Same (N (-h)).commutant w.val y.val ∧
        Nonempty (Motion.Regular A w.val ((family inc a ha cyc).entropy spectralMeasure w) L h)) :
    Approximable H ((family inc a ha cyc).entropy spectralMeasure x) h := by
  apply finite_reduction inc a ha cyc x hh i
  rintro z ⟨T,e⟩
  obtain ⟨y,lim,p⟩ := smooth_sequence cont fix back z T e
  choose B rep norm using fun n => (p n).1
  let G := family inc a ha cyc
  have conv (t : ℝ) (ht : -h ≤ t) :
      Tendsto (fun n => G.entropy spectralMeasure (y n) t) atTop
        (𝓝 (G.entropy spectralMeasure z t)) := by
    let B' : ℕ → (N t).toStarSubalgebra := fun n => ⟨(B n).val,inc ht (B n).property⟩
    exact recover inc a ha cyc continuous_subtype_val (fun z : States H => z.property) lim
      (le_max_left 1 ((2*‖T.val‖)^2)) B' rep
      (fun n => (pow_le_pow_left₀ (norm_nonneg _) (norm n) 2).trans (le_max_right _ _))
  refine Approximable.limit (R:=fun n => G.entropy spectralMeasure (y n))
    (conv _ le_rfl) (conv _ (neg_nonpos.mpr hh)) (conv _ (neg_le_self hh)) ?_
  intro n ε he
  obtain ⟨_,d,E,hE⟩ := p n
  obtain ⟨w,L,eq,hw⟩ := reg _ ⟨B n,rep n⟩ d E hE
  have same (t : ℝ) (ht : -h ≤ t) : G.entropy spectralMeasure w t =
      G.entropy spectralMeasure (y n) t := entropy_congr inc a ha cyc eq ht
  refine ⟨A,w.val,G.entropy spectralMeasure w,L,hw,?_,?_,?_⟩
  · rw [same _ le_rfl]; exact le_add_of_nonneg_right he.le
  · rw [same _ (neg_nonpos.mpr hh)]; exact le_add_of_nonneg_right he.le
  rw [same _ le_rfl,same _ (neg_le_self hh)]
  exact le_add_of_nonneg_right he.le

end
end FromAxioms.RelativeGraph
