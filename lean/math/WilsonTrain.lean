import math.WilsonOneStep
import math.WilsonSandwich

/-!
# Products of noisy blocks

Let V be a matrix valued function of the matrices of finitely many spatial links of a block, affine
in every one of them. The product over M translates of the block is again affine in all links. The
noise in different blocks is independent, so the mean of the noisy product is the M-th power of one
transport, X ↦ E V(z₀+ω) X V(z₁+ω)* (`chain_mean`). With `Limit.noise_step` this gives

  2 E ‖U^(M)‖² ≤ (1, B̃^M 1) + (1, B^M 1)

for the transports B without noise and B̃ with noise (`Limit.chain_step`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud
open Theory.WilsonWords Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## The noise of M blocks -/

section
variable {κ : Type} {W : Type}

/-- The coordinates of the first block and of the other blocks. -/
def glue (M : ℕ) (p : (κ → W) × (Fin M × κ → W)) : Fin (M+1) × κ → W :=
  fun q => Fin.cases (p.1 q.2) (fun j => p.2 (j,q.2)) q.1

theorem glue_zero (M : ℕ) (p : (κ → W) × (Fin M × κ → W)) (e : κ) : glue M p (0,e) = p.1 e := rfl

theorem glue_succ (M : ℕ) (p : (κ → W) × (Fin M × κ → W)) (j : Fin M) (e : κ) :
    glue M p (j.succ,e) = p.2 (j,e) := rfl

variable [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {b : ℝ}

theorem glue_law (hb : 0 < b) (M : ℕ) : MeasurePreserving (glue (κ := κ) (W := W) M)
    ((cloudy κ W b).prod (cloudy (Fin M × κ) W b)) (cloudy (Fin (M+1) × κ) W b) := by
  have := cloud_prob (V := W) hb
  have := cloudy_prob (ι := κ) (V := W) hb
  have := cloudy_prob (ι := Fin M × κ) (V := W) hb
  have m : Measurable (glue (κ := κ) (W := W) M) := by
    refine measurable_pi_iff.mpr fun q => ?_
    obtain ⟨j,e⟩ := q
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (measurable_pi_apply e).comp measurable_fst
    exact (measurable_pi_apply (j,e)).comp measurable_snd
  refine ⟨m,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have e : glue (κ := κ) (W := W) M ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun e => s (0,e)) ×ˢ Set.univ.pi fun q : Fin M × κ => s (q.1.succ,q.2) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    constructor
    · exact fun h => ⟨fun e => h (0,e),fun q => h (q.1.succ,q.2)⟩
    rintro ⟨h,k⟩ ⟨j,e⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · exact h e
    exact k (j,e)
  rw [e,Measure.prod_prod,cloudy,cloudy,Measure.pi_pi,Measure.pi_pi,Fintype.prod_prod_type,
    Fintype.prod_prod_type,Fin.prod_univ_succ]

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem glue_sum (M : ℕ) (m : Fin (M+1) × κ → W) : ∑ p, ‖m p‖ =
    ∑ e, ‖m (0,e)‖ + ∑ p : Fin M × κ, ‖m (p.1.succ,p.2)‖ := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ]

end

/-! ## The product of blocks -/

section
variable {κ N I : Type} [Fintype κ] [DecidableEq κ] [Fintype N] [DecidableEq N] [Fintype I]
  [DecidableEq I] {V : (κ → Matrix N N ℂ) → Matrix I I ℂ} {b : ℝ}

/-- The product of the values at M blocks. -/
def chain (V : (κ → Matrix N N ℂ) → Matrix I I ℂ) :
    (M : ℕ) → (Fin M × κ → Matrix N N ℂ) → Matrix I I ℂ
  | 0, _ => 1
  | M+1, m => V (fun e => m (0,e)) * chain V M fun p => m (p.1.succ,p.2)

theorem ofMat_mul (A B : Matrix I I ℂ) : ‖ofMat (A * B)‖ ≤ ‖ofMat A‖ * ‖ofMat B‖ :=
  norm_mul_le (α := Matrix I I ℂ) A B

theorem sand_norm (A B : Matrix I I ℂ) : ‖sand A B‖ ≤ ‖ofMat A‖ * ‖ofMat B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  have s : ‖ofMat Bᴴ‖ = ‖ofMat B‖ := Matrix.frobenius_norm_conjTranspose B
  rw [sand_apply,← s]
  refine (ofMat_mul _ _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (ofMat_mul _ _) (norm_nonneg _)

omit [DecidableEq κ] in
theorem chain_mild (h : Mild fun m => ofMat (V m)) (M : ℕ) : Mild fun m => ofMat (chain V M m) := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  have cV : Continuous V := toMat_cont.comp c
  have cc (M : ℕ) : Continuous (chain V M) := by
    induction M with
    | zero => exact continuous_const
    | succ M ih =>
      exact (cV.comp (continuous_pi fun e => continuous_apply _)).mul
        (ih.comp (continuous_pi fun p => continuous_apply _))
  suffices s : ∃ D : ℝ, 0 ≤ D ∧ ∀ m, ‖ofMat (chain V M m)‖ ≤ D * Real.exp (a * ∑ p, ‖m p‖) by
    obtain ⟨D,hD,q⟩ := s
    exact ⟨ofMat_cont.comp (cc M),D,a,hD,ha,q⟩
  induction M with
  | zero =>
    exact ⟨‖ofMat (1 : Matrix I I ℂ)‖,norm_nonneg _,fun m => by simp [chain]⟩
  | succ M ih =>
    obtain ⟨D,hD,q⟩ := ih
    refine ⟨C*D,by positivity,fun m => (ofMat_mul _ _).trans ?_⟩
    refine (mul_le_mul (k _) (q _) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [glue_sum,mul_add,Real.exp_add]
    ring

omit [Fintype κ] in
theorem chain_lines (h : Lines fun m => ofMat (V m)) (M : ℕ) :
    Lines fun m => ofMat (chain V M m) := by
  induction M with
  | zero => exact fun i => i.1.elim0
  | succ M ih =>
    rintro ⟨j,e⟩ m
    induction j using Fin.cases with
    | zero =>
      obtain ⟨c,L,k⟩ := h e fun e => m (0,e)
      let C := chain V M fun p => m (p.1.succ,p.2)
      let T : Frob I →ₗ[ℝ] Frob I := ofMat ∘ₗ LinearMap.mulRight ℝ C ∘ₗ toMat
      refine ⟨T c,T ∘ₗ L,fun z => ?_⟩
      have e1 : (fun i => Function.update m (0,e) z (0,i)) = Function.update (fun e => m (0,e)) e z :=
        funext fun i => by
          by_cases q : i = e
          · subst q; simp
          simp [q]
      have e2 : (fun p : Fin M × κ => Function.update m (0,e) z (p.1.succ,p.2)) =
          fun p => m (p.1.succ,p.2) :=
        funext fun p => Function.update_of_ne (fun q => Fin.succ_ne_zero _ (congrArg Prod.fst q)) _ _
      change ofMat (V _ * chain V M _) = _
      rw [e1,e2]
      exact (congrArg T (k z)).trans (map_add T _ _)
    | succ j =>
      obtain ⟨c,L,k⟩ := ih (j,e) fun p => m (p.1.succ,p.2)
      let C := V fun e => m (0,e)
      let T : Frob I →ₗ[ℝ] Frob I := ofMat ∘ₗ LinearMap.mulLeft ℝ C ∘ₗ toMat
      refine ⟨T c,T ∘ₗ L,fun z => ?_⟩
      have e1 : (fun i => Function.update m (j.succ,e) z (0,i)) = fun e => m (0,e) :=
        funext fun i => Function.update_of_ne
          (fun q => Fin.succ_ne_zero _ (congrArg Prod.fst q).symm) _ _
      have e2 : (fun p : Fin M × κ => Function.update m (j.succ,e) z (p.1.succ,p.2)) =
          Function.update (fun p => m (p.1.succ,p.2)) (j,e) z :=
        funext fun p => by
          by_cases q : p = (j,e)
          · subst q; simp
          rw [Function.update_of_ne q,Function.update_of_ne fun s => q ?_]
          exact Prod.ext (Fin.succ_injective _ (congrArg (fun q : Fin (M+1) × κ => q.1) s))
            (congrArg (fun q : Fin (M+1) × κ => q.2) s)
      change ofMat (V _ * chain V M _) = _
      rw [e1,e2]
      exact (congrArg T (k z)).trans (map_add T _ _)

/-- The transport with noise. -/
def smear (b : ℝ) (A B : (κ → Matrix N N ℂ) → Matrix I I ℂ) (u v : κ → Matrix N N ℂ) :
    Frob I →L[ℝ] Frob I :=
  ∫ x, sand (A (u + x)) (B (v + x)) ∂cloudy κ (Matrix N N ℂ) b

omit [DecidableEq N] in
theorem sand_mild {ι : Type} [Fintype ι] {A B : (ι → Matrix N N ℂ) → Matrix I I ℂ}
    (hA : Mild fun m => ofMat (A m)) (hB : Mild fun m => ofMat (B m)) :
    Mild fun m => sand (A m) (B m) := by
  obtain ⟨c,C,a,hC,ha,k⟩ := hA
  obtain ⟨d,C',a',hC',ha',k'⟩ := hB
  refine ⟨sand_cont (toMat_cont.comp c) (toMat_cont.comp d),C*C',a+a',by positivity,by positivity,
    fun m => (sand_norm _ _).trans ((mul_le_mul (k m) (k' m) (norm_nonneg _) (by positivity)).trans_eq
      ?_)⟩
  rw [add_mul,Real.exp_add]
  ring

omit [DecidableEq κ] in
/-- **The mean over independent blocks is a product of operators.** -/
theorem chain_mean (hb : 0 < b) (h : Mild fun m => ofMat (V m)) (M : ℕ)
    (u v : Fin (M+1) × κ → Matrix N N ℂ) :
    smear b (chain V (M+1)) (chain V (M+1)) u v =
      (smear b V V (fun e => u (0,e)) fun e => v (0,e)).comp
        (smear b (chain V M) (chain V M) (fun p => u (p.1.succ,p.2))
          fun p => v (p.1.succ,p.2)) := by
  have := cloudy_prob (ι := κ) (V := Matrix N N ℂ) hb
  have := cloudy_prob (ι := Fin M × κ) (V := Matrix N N ℂ) hb
  let u0 (e : κ) := u (0,e)
  let v0 (e : κ) := v (0,e)
  let u' (p : Fin M × κ) := u (p.1.succ,p.2)
  let v' (p : Fin M × κ) := v (p.1.succ,p.2)
  let A (x : κ → Matrix N N ℂ) := sand (V (u0 + x)) (V (v0 + x))
  let B (x : Fin M × κ → Matrix N N ℂ) := sand (chain V M (u' + x)) (chain V M (v' + x))
  have iA : Integrable A (cloudy κ (Matrix N N ℂ) b) := (sand_mild (h.shift _) (h.shift _)).int hb
  have mc := chain_mild h M
  have iB : Integrable B (cloudy (Fin M × κ) (Matrix N N ℂ) b) :=
    (sand_mild (mc.shift _) (mc.shift _)).int hb
  have ms := chain_mild h (M+1)
  have iC := (sand_mild (ms.shift u) (ms.shift v)).int hb
  have gl := glue_law (κ := κ) (W := Matrix N N ℂ) hb M
  have e (p : (κ → Matrix N N ℂ) × (Fin M × κ → Matrix N N ℂ)) :
      sand (chain V (M+1) (u + glue M p)) (chain V (M+1) (v + glue M p)) = (A p.1).comp (B p.2) := by
    rw [sand_mul]
    rfl
  have iC' : Integrable (fun p : (κ → Matrix N N ℂ) × (Fin M × κ → Matrix N N ℂ) =>
      (A p.1).comp (B p.2)) ((cloudy κ _ b).prod (cloudy (Fin M × κ) _ b)) := by
    simp only [← e]
    exact gl.integrable_comp_of_integrable iC
  have s : smear b (chain V (M+1)) (chain V (M+1)) u v = ∫ p, (A p.1).comp (B p.2)
      ∂(cloudy κ (Matrix N N ℂ) b).prod (cloudy (Fin M × κ) (Matrix N N ℂ) b) := by
    rw [smear,← gl.map_eq,integral_map gl.measurable.aemeasurable
      (gl.map_eq.symm ▸ iC.aestronglyMeasurable)]
    exact integral_congr_ae (Eventually.of_forall e)
  rw [s,integral_prod _ iC']
  have in1 (x : κ → Matrix N N ℂ) : ∫ y, (A x).comp (B y) ∂cloudy (Fin M × κ) (Matrix N N ℂ) b =
      (A x).comp (∫ y, B y ∂cloudy (Fin M × κ) (Matrix N N ℂ) b) :=
    (ContinuousLinearMap.compL ℝ (Frob I) (Frob I) (Frob I) (A x)).integral_comp_comm iB
  simp only [in1]
  exact ((ContinuousLinearMap.compL ℝ (Frob I) (Frob I) (Frob I)).flip
    (∫ y, B y ∂cloudy (Fin M × κ) (Matrix N N ℂ) b)).integral_comp_comm iA

omit [DecidableEq κ] in
theorem chain_none (b : ℝ) (hb : 0 < b) (u v : Fin 0 × κ → Matrix N N ℂ) :
    smear b (chain V 0) (chain V 0) u v = ContinuousLinearMap.id ℝ (Frob I) := by
  have := cloudy_prob (ι := Fin 0 × κ) (V := Matrix N N ℂ) hb
  change ∫ _, sand (1 : Matrix I I ℂ) 1 ∂cloudy (Fin 0 × κ) (Matrix N N ℂ) b = _
  rw [integral_const,probReal_univ,one_smul,sand_one]

theorem echo_smear {ι : Type} [Fintype ι] [DecidableEq ι] (hb : 0 < b)
    {A : (ι → Matrix N N ℂ) → Matrix I I ℂ} (h : Mild fun m => ofMat (A m))
    (u v : ι → Matrix N N ℂ) : echo b (fun m => ofMat (A m)) u v =
      ⟪ofMat (1 : Matrix I I ℂ),smear b A A v u (ofMat 1)⟫_ℝ := by
  have i := (sand_mild (h.shift v) (h.shift u)).int hb
  have i' : Integrable (fun x => sand (A (v + x)) (A (u + x)) (ofMat 1))
      (cloudy ι (Matrix N N ℂ) b) := i.apply_continuousLinearMap _
  rw [smear,ContinuousLinearMap.integral_apply i,← integral_inner i']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [sand_apply,inner_mat,inner_mat]
  simp only [toMat_ofMat]
  rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.trace_mul_comm]

end

end
end Theory.WilsonLoom
