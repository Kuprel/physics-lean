import FromAxioms.BoostPreparation

/-!
# Simultaneous regularization in the two affine parameters

Smooth once under translations and then under vacuum boosts. At
each stage the averaging operators stay in the early algebra with a
uniform norm bound, so the three entropies converge.
-/

namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x u v : H} {M : VonNeumannAlgebra H} {A : Motion H}

open Stone

theorem boost_sequence {l : ℝ} (F : Flow H) (f : ∀ s, F.U s = A.about l s)
    (fix : ∀ s, F.U s a = a) (pres : ∀ s, carries (F.U s) M M)
    (y : States H) (T : M.toStarSubalgebra) (e : y.val = T.val a) (b : LinearOrbit A.Z y.val) :
    ∃ z : ℕ → States H, Tendsto z atTop (𝓝 y) ∧
      ∀ n, (∃ B : M.toStarSubalgebra, (z n).val = B.val a ∧ ‖B.val‖ ≤ 2*‖T.val‖) ∧
        LinearOrbit A.Z (z n).val ∧ ∃ E, Energy (A.about l) (z n).val E := by
  obtain ⟨δ,_,pos,hδ⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have lim := (average_limit F y.val).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hδ,Eventually.of_forall pos⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (lim.norm.eventually (lt_mem_nhds (show (1:ℝ)/2 < ‖y.val‖ by rw [y.property];norm_num)))
  let v := fun n => average F y.val (δ (n+N))
  have lo (n) : 1/2 < ‖v n‖ := hN _ (Nat.le_add_left N n)
  have hp (n) : 0 < ‖v n‖ := lt_trans (by norm_num) (lo n)
  let z : ℕ → States H := fun n => ⟨‖v n‖⁻¹ • v n,by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le,inv_mul_cancel₀ (hp n).ne']⟩
  refine ⟨z,tendsto_subtype_rng.mpr ?_,fun n => ⟨?_,?_,?_⟩⟩
  · have L : Tendsto v atTop (𝓝 y.val) := lim.comp (tendsto_add_atTop_nat N)
    simpa only [y.property,inv_one,one_smul] using!
      (L.norm.inv₀ (by rw [y.property];norm_num)).smul L
  · obtain ⟨B,hb,w⟩ := average_prepared F fix pres T (pos (n+N))
    have eq : v n = B.val a := by unfold v;rw [e,w]
    refine ⟨⟨(↑(‖v n‖⁻¹):ℂ) • B.val,
      M.toStarSubalgebra.toSubalgebra.toSubmodule.smul_mem _ B.property⟩,?_,?_⟩
    · change ‖v n‖⁻¹ • v n = (↑(‖v n‖⁻¹):ℂ) • B.val a
      rw [Complex.coe_smul,← eq]
    change ‖(↑(‖v n‖⁻¹):ℂ) • B.val‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le]
    exact mul_le_mul (by rw [inv_le_iff_one_le_mul₀ (hp n)];linarith [lo n])
      hb (norm_nonneg _) (by norm_num)
  · exact linear_smul (average_linear F (pos (n+N)) f b) _
  rw [← funext f]
  have d : DifferentiableAt ℝ (fun t => F.U t (z n).val) 0 := by
    change DifferentiableAt ℝ (fun t => F.U t (‖v n‖⁻¹ • v n)) 0
    simp only [← Complex.coe_smul (‖v n‖⁻¹),map_smul]
    exact (average_diff F y.val (δ (n+N))).const_smul _
  have g : DifferentiableAt ℝ (fun t => amp (F.U t) (z n).val) 0 :=
    DifferentiableAt.inner ℂ (differentiableAt_const _) d
  have re := (Complex.reCLM.differentiableAt.comp _ g).hasDerivAt
  have im := (Complex.imCLM.differentiableAt.comp _ g).hasDerivAt
  have peak : IsLocalMax (fun t => (amp (F.U t) (z n).val).re) 0 := by
    apply Eventually.of_forall
    intro t
    change (amp (F.U t) (z n).val).re ≤ (amp (F.U 0) (z n).val).re
    rw [amp,amp,F.zero,inner_self_eq_norm_sq_to_K]
    simpa [pow_two] using (Complex.re_le_norm _).trans
      (norm_inner_le_norm (𝕜:=ℂ) (z n).val (F.U t (z n).val))
  rw [peak.hasDerivAt_eq_zero re] at re
  exact ⟨_,re,im⟩

variable {N : ℝ → VonNeumannAlgebra H}
    (inc : Monotone (fun t => (N t).toStarSubalgebra))
    (a : H) (ha : ‖a‖ = 1) (cyc : ∀ t, Cyclic (N t).toStarSubalgebra a)

theorem bounded_limit (y : States H) {h : ℝ} (hh : 0 ≤ h)
    {C : ℝ} {z : ℕ → States H} (lim : Tendsto z atTop (𝓝 y))
    (b : ∀ n, ∃ B : (N (-h)).toStarSubalgebra, (z n).val = B.val a ∧ ‖B.val‖ ≤ C)
    (ap : ∀ n, Approximable H ((family inc a ha cyc).entropy spectralMeasure (z n)) h) :
    Approximable H ((family inc a ha cyc).entropy spectralMeasure y) h := by
  choose B rep norm using b
  let G := family inc a ha cyc
  have conv (t : ℝ) (ht : -h ≤ t) :
      Tendsto (fun n => G.entropy spectralMeasure (z n) t) atTop
        (𝓝 (G.entropy spectralMeasure y t)) := by
    let B' : ℕ → (N t).toStarSubalgebra := fun n => ⟨(B n).val,inc ht (B n).property⟩
    exact recover inc a ha cyc continuous_subtype_val (fun z : States H => z.property) lim
      (le_max_left 1 (C^2)) B' rep
      (fun n => (pow_le_pow_left₀ (norm_nonneg _) (norm n) 2).trans (le_max_right _ _))
  exact Approximable.limit (R:=fun n => G.entropy spectralMeasure (z n))
    (conv _ le_rfl) (conv _ (neg_nonpos.mpr hh)) (conv _ (neg_le_self hh)) ap

theorem boost_reduction (cont : ∀ x, Continuous (fun t => A.Z t x))
    (vac : ∀ t, A.Z t a = a) (x : States H) {h : ℝ} (hh : 0 ≤ h)
    (back : A.Backward (N (-h))) (F : Flow H) (f : ∀ s, F.U s = A.about (-h) s)
    (fix : ∀ s, F.U s a = a) (pres : ∀ s, carries (F.U s) (N (-h)) (N (-h)))
    (i : Integrable ((family inc a ha cyc).deficit x (-h)) spectralMeasure)
    (reg : ∀ y : States H, (∃ B : (N (-h)).toStarSubalgebra, y.val = B.val a) →
      LinearOrbit A.Z y.val → ∀ e, Energy (A.about (-h)) y.val e →
      ∃ L, Nonempty (Motion.Regular A y.val ((family inc a ha cyc).entropy spectralMeasure y) L h)) :
    Approximable H ((family inc a ha cyc).entropy spectralMeasure x) h := by
  apply finite_reduction inc a ha cyc x hh i
  rintro y ⟨T,e⟩
  obtain ⟨v,lim,p⟩ := smooth_sequence cont vac back y T e
  apply bounded_limit inc a ha cyc y hh lim (fun n => (p n).1)
  intro n
  obtain ⟨⟨B,w,_⟩,d,_⟩ := p n
  obtain ⟨z,l,q⟩ := boost_sequence F f fix pres (v n) B w (linear_of_smooth cont d)
  apply bounded_limit inc a ha cyc (v n) hh l (fun j => (q j).1)
  intro j ε hε
  obtain ⟨⟨D,r,_⟩,b,k,g⟩ := q j
  obtain ⟨L,good⟩ := reg (z j) ⟨D,r⟩ b k g
  exact ⟨A,(z j).val,_,L,good,le_add_of_nonneg_right hε.le,le_add_of_nonneg_right hε.le,
    le_add_of_nonneg_right hε.le⟩

end
end FromAxioms.RelativeGraph
