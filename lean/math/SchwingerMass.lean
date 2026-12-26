import math.SchwingerSpectrum
import math.EuclideanGap

/-!
# Exponential clustering of ordered tests gives a massive reconstruction

Subtract the vacuum term before applying reflection positivity. The
prefactor may depend arbitrarily on the word. Extend the improved bound
to the packet space, differentiate it at the boundary, then use the
graph core to obtain a bounded resolvent throughout the gap.
-/
namespace Theory.SchwingerMass
open SchwingerData SchwingerTime SchwingerSpectrum GramCompletion Filter Topology Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]
  [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]
  {D : Data V B P Q} (L : Regular D) (M : Model D.core)

def cov (f : V) (t : ℝ) :=
  (D.W (D.pair f (L.damp t f))).re - ‖D.W (D.pair D.empty.val f)‖^2

def Decay (Δ : ℝ) : Prop :=
  ∀ f : D.words, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → cov L f.val t ≤ C * Real.exp (-Δ*t)

omit [IsUniformAddGroup B] [ContinuousConstSMul ℂ B] in
theorem zero (f : V) : L.damp 0 f = f := by
  apply D.distinguish
  funext p
  simp [L.imaginary _ le_rfl]

theorem rest (f : V) {t : ℝ} (ht : 0 ≤ t) :
    ⟪M.j D.empty.val, M.j (L.damp t f)⟫_ℂ = ⟪M.j D.empty.val, M.j f⟫_ℂ := by
  rw [D.gram,D.gram]
  apply congrArg D.W
  apply D.determine
  funext q
  rw [D.sew,D.sew,L.imaginary _ ht]
  by_cases h : D.energy (D.left q) = 0
  · simp [← D.shared q,h]
  · simp [D.rest _ h]

theorem midpoint (f : V) {t : ℝ} (ht : 0 ≤ t) :
    cov L f (t+t) = ‖M.j (L.damp t f)‖^2 - ‖⟪M.j D.empty.val,M.j f⟫_ℂ‖^2 := by
  have e : D.pair f (L.damp (t+t) f) = D.pair (L.damp t f) (L.damp t f) := by
    apply D.determine
    funext q
    rw [D.sew,D.sew,L.imaginary _ (add_nonneg ht ht),L.imaginary _ ht,L.imaginary _ ht,
      map_mul,conj_ofReal,D.shared,neg_add,add_mul,Real.exp_add,ofReal_mul]
    ring
  rw [cov,e,← D.gram M,inner_self_eq_norm_sq_to_K,D.gram]
  simp [← Complex.ofReal_pow]

section Vector
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem remove (x y Ω : H) (a : ℂ) (unit : ⟪Ω,Ω⟫_ℂ = 1)
    (hx : ⟪Ω,x⟫_ℂ = a) (hy : ⟪Ω,y⟫_ℂ = a) :
    (⟪x - a • Ω,y - a • Ω⟫_ℂ).re = (⟪x,y⟫_ℂ).re - ‖a‖^2 := by
  have h : ⟪x,Ω⟫_ℂ = conj a := by rw [← hx,inner_conj_symm]
  rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,inner_sub_right,
    inner_smul_right,h,hy,unit,mul_one,sub_self,mul_zero,sub_zero,Complex.mul_conj]
  rw [Complex.sub_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem remove_norm (x Ω : H) (a : ℂ) (unit : ⟪Ω,Ω⟫_ℂ = 1) (hx : ⟪Ω,x⟫_ℂ = a) :
    ‖x - a • Ω‖^2 = ‖x‖^2 - ‖a‖^2 := by
  simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
    using remove x x Ω a unit hx hx
end Vector

theorem initial (f : V) :
    cov L f 0 = ‖M.j f‖^2 - ‖⟪M.j D.empty.val,M.j f⟫_ℂ‖^2 := by
  simpa only [zero_add,zero L] using midpoint L M f le_rfl

include M in
theorem doubling (f : V) (t : ℝ) (ht : 0 ≤ t) :
    cov L f t ^ 2 ≤ cov L f 0 * cov L f (t+t) := by
  let Ω := M.j D.empty.val
  let x := M.j f
  let y := M.j (L.damp t f)
  let a := ⟪Ω,x⟫_ℂ
  have hx : ⟪Ω,x⟫_ℂ = a := rfl
  have hy : ⟪Ω,y⟫_ℂ = a := rest L M f ht
  have e : cov L f t = (⟪x - a • Ω,y - a • Ω⟫_ℂ).re := by
    rw [remove _ _ _ _ (D.unit M) hx hy]
    simp only [cov,x,y,a,Ω,D.gram]
  rw [e,initial L M,midpoint L M _ ht,← remove_norm x Ω a (D.unit M) hx,
    ← remove_norm y Ω a (D.unit M) hy,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) _

variable {Δ : ℝ}

/-- Continuity and a right derivative of the Euclidean test multiplier. -/
structure Boundary : Prop where
  cont : ∀ t : ℝ, 0 ≤ t → Continuous (L.damp t)
  slope : ∀ f, Tendsto (fun s : ℝ => (s:ℂ)⁻¹ • (L.damp s f - f))
    (𝓝[>] (0:ℝ)) (𝓝 (-(L.H f)))

variable (b : Boundary L) (d : Decay L Δ)

include b d M in
theorem sharp (t : ℝ) (ht : 0 ≤ t) (f : V) :
    cov L f t ≤ cov L f 0 * Real.exp (-Δ*t) := by
  have c (u : ℝ) (hu : 0 ≤ u) : Continuous (fun v => cov L v u) := by
    unfold cov
    exact (Complex.continuous_re.comp (D.W.continuous.comp
      (D.continuous.comp (continuous_id.prodMk (b.cont u hu))))).sub
      ((D.W.continuous.comp (D.continuous.comp (continuous_const.prodMk continuous_id))).norm.pow 2)
  refine D.dense_words.induction_on
    (p := fun v => cov L v t ≤ cov L v 0 * Real.exp (-Δ*t)) f
    (isClosed_le (c t ht) ((c 0 le_rfl).mul continuous_const)) ?_
  intro g
  obtain ⟨C,hC⟩ := d g
  have nn : 0 ≤ cov L g.val 0 := by
    rw [initial L M,← remove_norm _ _ _ (D.unit M) rfl]
    exact sq_nonneg _
  exact EuclideanDecay.sharpen _ nn _ (doubling L M g.val) C Δ hC t ht

variable [IsTopologicalAddGroup V]

include b in
theorem velocity (f : V) :
    HasDerivWithinAt (fun t => M.j (L.damp t f)) (-M.j (L.H f)) (Set.Ici 0) 0 := by
  have h := ((D.continuous_embedding M).tendsto _).comp (b.slope f)
  have e : Set.Ici (0:ℝ) \ {0} = Set.Ioi 0 := by ext; simp
  rw [hasDerivWithinAt_iff_tendsto_slope,e]
  simp only [Function.comp_def,map_smul,map_sub,map_neg] at h
  rw [show slope (fun s => M.j (L.damp s f)) 0 =
      fun s => s⁻¹ • (M.j (L.damp s f) - M.j f) by
        ext1 s; rw [slope_def_module,sub_zero,zero L]]
  simpa only [← ofReal_inv,coe_smul] using! h

include b d in
theorem packet_bound (f : V) :
    Δ * (‖M.j f‖^2 - ‖⟪M.j D.empty.val,M.j f⟫_ℂ‖^2) ≤
      (⟪M.j f,M.j (L.H f)⟫_ℂ).re := by
  let A := Complex.reCLM.comp ((innerSL ℂ (M.j f)).restrictScalars ℝ)
  have v : HasDerivWithinAt (cov L f) (-(⟪M.j f,M.j (L.H f)⟫_ℂ).re) (Set.Ici 0) 0 := by
    have hv := A.hasFDerivAt.comp_hasDerivWithinAt 0 (velocity L M b f)
    rw [map_neg] at hv
    change HasDerivWithinAt (fun t => (⟪M.j f,M.j (L.damp t f)⟫_ℂ).re)
      (-(⟪M.j f,M.j (L.H f)⟫_ℂ).re) (Set.Ici 0) 0 at hv
    simp only [D.gram] at hv ⊢
    exact hv.sub_const _
  have e : HasDerivWithinAt (fun t => cov L f 0 * Real.exp (-Δ*t)) (cov L f 0 * -Δ)
      (Set.Ici 0) 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).const_mul (-Δ)).exp).const_mul
      (cov L f 0)).hasDerivWithinAt (s := Set.Ici 0)
  have eq : Set.Ici (0:ℝ) \ {0} = Set.Ioi 0 := by ext; simp
  rw [hasDerivWithinAt_iff_tendsto_slope,eq] at v e
  have hv : -(⟪M.j f,M.j (L.H f)⟫_ℂ).re ≤ cov L f 0 * -Δ := by
    apply le_of_tendsto_of_tendsto v e
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h : 0 < s := hs
    rw [slope_def_field,slope_def_field]
    simp only [mul_zero,Real.exp_zero,mul_one,sub_zero]
    exact div_le_div_of_nonneg_right (sub_le_sub (sharp L M b d s h.le f) le_rfl) h.le
  rw [initial L M] at hv
  linarith only [hv]

variable {F : Stone.Flow M.F} (hu : ∀ t f, F.U t (M.j f) = M.j (L.shift t f))

include b d hu in
theorem form {x y : M.F} (hp : (x,y) ∈ (Stone.generator F).graph) :
    Δ * (‖x‖^2 - ‖⟪M.j D.empty.val,x⟫_ℂ‖^2) ≤ (⟪x,y⟫_ℂ).re := by
  let A := Stone.generator F
  have hA := Stone.self_adjoint F
  let e := StoneCayley.solve hA I (.inl rfl)
  have hc : Continuous e.symm :=
    ((StoneCayley.lower hA I (.inl rfl)).to_rightInverse
      (g := e.symm) (fun y => e.apply_symm_apply y)).continuous
  let Ω := M.j D.empty.val
  have h (w : M.F) :
      Δ * (‖(e.symm w).val.1‖^2 - ‖⟪Ω,(e.symm w).val.1⟫_ℂ‖^2) ≤
        (⟪(e.symm w).val.1,(e.symm w).val.2⟫_ℂ).re := by
    refine M.dense.induction_on (p := fun z =>
      Δ * (‖(e.symm z).val.1‖^2 - ‖⟪Ω,(e.symm z).val.1⟫_ℂ‖^2) ≤
        (⟪(e.symm z).val.1,(e.symm z).val.2⟫_ℂ).re) w ?_ ?_
    · have ht := continuous_subtypeVal.comp hc
      exact isClosed_le (continuous_const.fun_mul ((ht.fst.norm.fun_pow 2).fun_sub
        ((continuous_const.inner ht.fst).norm.fun_pow 2))) (Complex.continuous_re.comp
        (ht.fst.inner ht.snd))
    · intro f
      obtain ⟨g,hg⟩ := resolve L f
      let p : A.graph := ⟨_,graph L M hu g⟩
      have he : e p = M.j f := by
        change M.j (L.H g) + I • M.j g = _
        rw [← map_smul,← map_add,hg]
      rw [← he,e.symm_apply_apply]
      exact packet_bound L M b d g
  let p : A.graph := ⟨(x,y),hp⟩
  have ht := h (e p)
  rw [e.symm_apply_apply] at ht
  exact ht

include b d hu in
theorem gap {r : ℝ} (hr : r ∈ Set.Ioo 0 Δ) :
    (r:ℂ) ∉ EuclideanGap.spectrum (Stone.generator F) := by
  have pos := hr.1
  have diff := sub_pos.mpr hr.2
  have mass := pos.trans hr.2
  let Ω := M.j D.empty.val
  let H := Stone.generator F
  have h := Stone.self_adjoint F
  have unit : ‖Ω‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),D.unit]
    simp
  have vac : (Ω,0) ∈ H.graph := by
    have eq : L.H D.empty.val = 0 := by
      apply D.distinguish
      funext p
      rw [L.frequency,map_zero,Pi.zero_apply]
      by_cases v : D.energy p = 0
      · simp [v]
      · simp [D.rest _ v]
    simpa [Ω,eq] using graph L M hu D.empty.val
  apply not_not.mpr
  apply EuclideanGap.invert h (k := (Δ-r)⁻¹ * (1 + Δ*r⁻¹)) (by positivity)
  intro x y hp
  let z := y - (r:ℂ) • x
  let a := ⟪Ω,x⟫_ℂ
  have orth : ⟪Ω,y⟫_ℂ = 0 := by
    have adj := LinearPMap.adjoint_graph_eq_graph_adjoint h.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp h] at adj
    have ha := (Submodule.mem_adjoint_iff _ _).mp
      (adj ▸ hp : (x,y) ∈ H.graph.adjoint) Ω 0 vac
    simpa using ha
  have av : ‖a‖ ≤ ‖x‖ := by
    simpa [unit,a] using norm_inner_le_norm (𝕜 := ℂ) Ω x
  have az : ‖a‖ ≤ r⁻¹ * ‖z‖ := by
    have hz := norm_inner_le_norm (𝕜 := ℂ) Ω z
    rw [show ⟪Ω,z⟫_ℂ = -(r:ℂ)*a by
      simp only [z,a,inner_sub_right,inner_smul_right,orth]; ring,norm_mul,norm_neg,
      norm_real,Real.norm_eq_abs,abs_of_pos pos,unit,one_mul] at hz
    exact (le_inv_mul_iff₀ pos).mpr hz
  have xz := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x z)
  rw [show (⟪x,z⟫_ℂ).re = (⟪x,y⟫_ℂ).re - r*‖x‖^2 by
    unfold z
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]] at xz
  change ‖x‖ ≤ _ * ‖z‖
  rw [mul_assoc,le_inv_mul_iff₀ diff]
  rcases (norm_nonneg x).eq_or_lt with hx|hx
  · rw [← hx,mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ hx
  have p : Δ * (‖x‖^2 - ‖a‖^2) ≤ (⟪x,y⟫_ℂ).re := form L M b d hu hp
  have q := mul_le_mul_of_nonneg_left (mul_le_mul av az (norm_nonneg _) hx.le) mass.le
  linarith only [p,q,xz]

end
end Theory.SchwingerMass
