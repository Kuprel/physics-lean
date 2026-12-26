import math.WilsonTwoPoint

/-!
# Bounds in the norms of natural order

`Small μ q f A` says that the norm of f in L^q(μ) is at most A. The bounds are closed under sums and
products. The steps of a sum over independent symmetric variables are bounded in `Small.step`: let
the involution T preserve μ and let X be invariant under T. Then the norm of X + h in L^(2k) is at
most the sum in quadrature of ‖X‖ + ‖v‖ and √(4k+1)‖u‖, where v and u are the even and the odd part
of h. In a sum of many steps the drifts add up, and the fluctuations add up in quadrature
(`Small.walk`).
-/

set_option autoImplicit false

namespace Theory.WilsonSize
open Finset MeasureTheory Theory.WilsonTwoPoint
open scoped InnerProductSpace ENNReal BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The norm of f in L^q is at most A. -/
structure Small (μ : Measure Ω) (q : ℕ) (f : Ω → E) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  meas : AEStronglyMeasurable f μ
  le : eLpNorm f q μ ≤ ENNReal.ofReal A

namespace Small
variable {p q : ℕ} {f g : Ω → E} {A B : ℝ}

theorem mem (hq : 1 ≤ q) (h : Small μ q f A) : MemLp f q μ :=
  (memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast (by omega : q ≠ 0))).mpr
    (h.le.trans_lt ENNReal.ofReal_lt_top)

theorem mono (h : Small μ q f A) (k : A ≤ B) : Small μ q f B :=
  ⟨h.nonneg.trans k,h.meas,h.le.trans (ENNReal.ofReal_le_ofReal k)⟩

theorem of_norm_le {g : Ω → F} (h : Small μ q g A) (m : AEStronglyMeasurable f μ)
    (k : ∀ x, ‖f x‖ ≤ ‖g x‖) : Small μ q f A := ⟨h.nonneg,m,(eLpNorm_mono m k).trans h.le⟩

theorem of_le {g : Ω → ℝ} (h : Small μ q g A) (m : AEStronglyMeasurable f μ)
    (k : ∀ x, ‖f x‖ ≤ g x) : Small μ q f A :=
  h.of_norm_le m fun x => (k x).trans (le_abs_self _)

theorem of_eq (h : Small μ q f A) (k : ∀ x, g x = f x) : Small μ q g A :=
  (funext k : g = f) ▸ h

theorem norm (h : Small μ q f A) : Small μ q (fun x => ‖f x‖) A :=
  h.of_norm_le h.meas.norm fun _ => (norm_norm _).le

theorem zero : Small μ q (fun _ => (0:E)) 0 := ⟨le_rfl,aestronglyMeasurable_const,by
  have e : (fun _ : Ω => (0:E)) = 0 := rfl
  rw [e,eLpNorm_zero]
  exact zero_le⟩

theorem add (hq : 1 ≤ q) (h : Small μ q f A) (k : Small μ q g B) :
    Small μ q (fun x => f x + g x) (A+B) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,h.meas.add k.meas,?_⟩
  have a := eLpNorm_add_le (f := f) (g := g) (μ := μ) (p := q) (by exact_mod_cast hq)
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact a.trans (add_le_add h.le k.le)

theorem neg (h : Small μ q f A) : Small μ q (fun x => -f x) A :=
  h.of_norm_le h.meas.neg fun _ => (norm_neg _).le

theorem sub (hq : 1 ≤ q) (h : Small μ q f A) (k : Small μ q g B) :
    Small μ q (fun x => f x - g x) (A+B) := by
  simpa only [sub_eq_add_neg] using h.add hq k.neg

theorem sum {ι : Type*} (hq : 1 ≤ q) {s : Finset ι} {f : ι → Ω → E} {A : ι → ℝ}
    (h : ∀ i ∈ s, Small μ q (f i) (A i)) :
    Small μ q (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).add hq (ih fun j hj => h j (mem_insert_of_mem hj))

theorem lower [IsProbabilityMeasure μ] (h : Small μ q f A) (k : p ≤ q) : Small μ p f A :=
  ⟨h.nonneg,h.meas,
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast k)).trans h.le⟩

theorem bounded [IsProbabilityMeasure μ] (hA : 0 ≤ A) (m : AEStronglyMeasurable f μ)
    (k : ∀ x, ‖f x‖ ≤ A) : Small μ q f A := by
  refine ⟨hA,m,?_⟩
  have a := eLpNorm_le_of_ae_bound (p := q) m (Filter.Eventually.of_forall k)
  simpa using a

theorem comp {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {T : Ω' → Ω}
    (h : Small μ q f A) (hT : MeasurePreserving T μ' μ) : Small μ' q (fun x => f (T x)) A :=
  ⟨h.nonneg,h.meas.comp_measurePreserving hT,
    (eLpNorm_comp_measurePreserving h.meas hT).trans_le h.le⟩

theorem smul [NormedSpace ℝ E] (h : Small μ q f A) (c : ℝ) :
    Small μ q (fun x => c • f x) (|c| * A) := by
  refine ⟨mul_nonneg (abs_nonneg c) h.nonneg,h.meas.const_smul c,?_⟩
  have a := eLpNorm_const_smul c f (q : ℝ≥0∞) μ
  change eLpNorm (c • f) q μ ≤ _
  rw [a,ENNReal.ofReal_mul (abs_nonneg c),← Real.eNorm_eq_ofReal_abs]
  exact mul_le_mul_right h.le _

theorem const_mul {f : Ω → ℝ} (h : Small μ q f A) {c : ℝ} (hc : 0 ≤ c) :
    Small μ q (fun x => c * f x) (c * A) := by
  have a := h.smul c
  rw [abs_of_nonneg hc] at a
  exact a

theorem expect {ι : Type*} [NormedSpace ℝ E] [Module ℚ≥0 E] (hq : 1 ≤ q) {s : Finset ι}
    {f : ι → Ω → E} (hA : 0 ≤ A) (h : ∀ i ∈ s, Small μ q (f i) A) :
    Small μ q (fun x => 𝔼 i ∈ s, f i x) A := by
  have a := (Small.sum hq h).smul (s.card : ℝ)⁻¹
  rw [abs_of_nonneg (by positivity),sum_const,nsmul_eq_mul] at a
  refine (a.mono ?_).of_eq fun x => ?_
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hA
    have c : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    rw [inv_mul_cancel_left₀ c]
  · rw [Finset.expect,← NNRat.cast_smul_eq_nnqsmul ℝ]
    simp

theorem triple (q : ℕ) : ENNReal.HolderTriple ((2*q : ℕ) : ℝ≥0∞) ((2*q : ℕ) : ℝ≥0∞) (q : ℝ≥0∞) :=
  ⟨by
    push_cast
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),← add_mul,
      ENNReal.inv_two_add_inv_two,one_mul]⟩

theorem mul {f g : Ω → ℝ} (h : Small μ (2*q) f A) (k : Small μ (2*q) g B) :
    Small μ q (fun x => f x * g x) (A * B) := by
  have := triple q
  refine ⟨mul_nonneg h.nonneg k.nonneg,h.meas.mul k.meas,?_⟩
  have a := eLpNorm_smul_le_mul_eLpNorm (p := ((2*q : ℕ) : ℝ≥0∞)) (q := ((2*q : ℕ) : ℝ≥0∞))
    (r := (q : ℝ≥0∞)) h.meas k.meas
  rw [ENNReal.ofReal_mul h.nonneg]
  exact a.trans (mul_le_mul' h.le k.le)

theorem sq (h : Small μ (2*q) f A) : Small μ q (fun x => ‖f x‖^2) (A^2) := by
  simpa only [← pow_two] using h.norm.mul h.norm

/-- The bound as a bound of the integral. -/
theorem iff_integral (hq : 1 ≤ q) : Small μ q f A ↔ 0 ≤ A ∧ AEStronglyMeasurable f μ ∧
    Integrable (fun x => ‖f x‖^q) μ ∧ ∫ x, ‖f x‖^q ∂μ ≤ A^q := by
  have q0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have qt : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  have q1 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have key (m : MemLp f q μ) : eLpNorm f q μ = ENNReal.ofReal ((∫ x, ‖f x‖^q ∂μ)^(q:ℝ)⁻¹) := by
    rw [m.eLpNorm_eq_integral_rpow_norm q0 qt]
    simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  have i0 : 0 ≤ ∫ x, ‖f x‖^q ∂μ := integral_nonneg fun x => pow_nonneg (norm_nonneg _) q
  constructor
  · intro h
    refine ⟨h.nonneg,h.meas,(h.mem hq).integrable_norm_pow (by omega),?_⟩
    have a := h.le
    rw [key (h.mem hq),ENNReal.ofReal_le_ofReal_iff h.nonneg] at a
    have b := pow_le_pow_left₀ (Real.rpow_nonneg i0 _) a q
    rwa [← Real.rpow_natCast,← Real.rpow_mul i0,inv_mul_cancel₀ q1,Real.rpow_one] at b
  · rintro ⟨hA,m,i,b⟩
    have mem : MemLp f q μ := by
      refine (integrable_norm_rpow_iff m q0 qt).mp ?_
      simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using i
    refine ⟨hA,m,?_⟩
    rw [key mem]
    refine ENNReal.ofReal_le_ofReal ?_
    have c := Real.rpow_le_rpow i0 b (by positivity : 0 ≤ (q:ℝ)⁻¹)
    rwa [← Real.rpow_natCast,← Real.rpow_mul hA,mul_inv_cancel₀ q1,Real.rpow_one] at c

/-! ## Symmetric steps -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A step with a symmetric variable.** -/
theorem step {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {X h : Ω → E} (fix : ∀ x, X (T x) = X x)
    {k : ℕ} (hk : 1 ≤ k) {a b c : ℝ} (hX : Small μ (2*k) X a)
    (hv : Small μ (2*k) (fun x => (1/2 : ℝ) • (h x + h (T x))) b)
    (hu : Small μ (2*k) (fun x => (1/2 : ℝ) • (h x - h (T x))) c) :
    Small μ (2*k) (fun x => X x + h x) (√((a+b)^2 + (4*k+1) * c^2)) := by
  let u (x : Ω) : E := (1/2 : ℝ) • (h x - h (T x))
  let Y (x : Ω) : E := X x + (1/2 : ℝ) • (h x + h (T x))
  have k2 : 1 ≤ 2*k := by omega
  have eh (x : Ω) : X x + h x = Y x + u x := by
    simp only [Y,u]
    module
  have et (x : Ω) : X (T x) + h (T x) = Y x - u x := by
    rw [fix]
    simp only [Y,u]
    module
  have hY : Small μ (2*k) Y (a+b) := hX.add k2 hv
  have S : Small μ k (fun x => ‖Y x‖^2 + (4*k+1) * ‖u x‖^2) ((a+b)^2 + (4*k+1) * c^2) :=
    hY.sq.add hk (hu.sq.const_mul (by positivity))
  obtain ⟨D0,_,iS,bS⟩ := (iff_integral hk).mp S
  have pS (x : Ω) : ‖‖Y x‖^2 + (4*k+1) * ‖u x‖^2‖ = ‖Y x‖^2 + (4*k+1) * ‖u x‖^2 :=
    Real.norm_of_nonneg (by positivity)
  simp only [pS] at iS bS
  have H : Small μ (2*k) (fun x => X x + h x) (a+b+c) := (hY.add k2 hu).of_eq eh
  have iH := (H.mem k2).integrable_norm_pow (by omega)
  have i : ∫ x, ‖X (T x) + h (T x)‖^(2*k) ∂μ = ∫ x, ‖X x + h x‖^(2*k) ∂μ := by
    have m : AEStronglyMeasurable (fun x => ‖X x + h x‖^(2*k)) (μ.map T) := by
      rw [hT.map_eq]
      exact iH.aestronglyMeasurable
    have e := integral_map hT.measurable.aemeasurable m
    rw [hT.map_eq] at e
    exact e.symm
  have iT : Integrable (fun x => ‖X (T x) + h (T x)‖^(2*k)) μ :=
    ((H.comp hT).mem k2).integrable_norm_pow (by omega)
  refine (iff_integral k2).mpr ⟨Real.sqrt_nonneg _,H.meas,iH,?_⟩
  calc ∫ x, ‖X x + h x‖^(2*k) ∂μ
      = ∫ x, (‖X x + h x‖^(2*k) + ‖X (T x) + h (T x)‖^(2*k)) / 2 ∂μ := by
        rw [integral_div,integral_add iH iT,i]
        ring
    _ ≤ ∫ x, (‖Y x‖^2 + (4*k+1) * ‖u x‖^2)^k ∂μ := by
        refine integral_mono ((iH.add iT).div_const 2) iS fun x => ?_
        dsimp only
        rw [eh,et]
        exact two_point (Y x) (u x) k
    _ ≤ ((a+b)^2 + (4*k+1) * c^2)^k := bS
    _ = _ := by rw [pow_mul,Real.sq_sqrt D0]

/-- **Many steps with symmetric variables.** The even parts add up, and the odd parts add up in
quadrature. -/
theorem walk {ι : Type*} [DecidableEq ι] {T : ι → Ω → Ω} (hT : ∀ l, MeasurePreserving (T l) μ μ)
    {X : Finset ι → Ω → E} (start : ∀ x, X ∅ x = 0)
    (fix : ∀ S l, l ∉ S → ∀ x, X S (T l x) = X S x) {k : ℕ} (hk : 1 ≤ k) {b c : ι → ℝ}
    (hv : ∀ S l, l ∉ S → Small μ (2*k) (fun x => (1/2 : ℝ) •
      ((X (insert l S) x - X S x) + (X (insert l S) (T l x) - X S x))) (b l))
    (hu : ∀ S l, l ∉ S → Small μ (2*k) (fun x => (1/2 : ℝ) •
      (X (insert l S) x - X (insert l S) (T l x))) (c l)) (S : Finset ι) :
    Small μ (2*k) (X S) (∑ l ∈ S, b l + √((4*k+1) * ∑ l ∈ S, c l^2)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,mul_zero,Real.sqrt_zero,add_zero]
    exact zero.of_eq start
  | insert l S hl ih =>
    have s := step (hT l) (X := X S) (h := fun x => X (insert l S) x - X S x) (fix S l hl) hk ih
      ((hv S l hl).of_eq fun x => by rw [fix S l hl])
      ((hu S l hl).of_eq fun x => by
        rw [fix S l hl]
        congr 1
        abel)
    refine (s.mono ?_).of_eq fun x => (add_sub_cancel _ _).symm
    have B0 : 0 ≤ b l := (hv S l hl).nonneg
    have k0 : (0:ℝ) ≤ 4*k+1 := by positivity
    have V0 : 0 ≤ (4*k+1) * ∑ l ∈ S, c l^2 :=
      mul_nonneg k0 (sum_nonneg fun _ _ => sq_nonneg _)
    have U0 := Real.sqrt_nonneg ((4*k+1) * ∑ l ∈ S, c l^2)
    have U2 := Real.sq_sqrt V0
    rw [sum_insert hl,sum_insert hl]
    set U := √((4*k+1) * ∑ l ∈ S, c l^2) with hU
    have W0 : 0 ≤ (4*k+1) * (c l^2 + ∑ l ∈ S, c l^2) := by
      rw [mul_add]
      exact add_nonneg (mul_nonneg k0 (sq_nonneg _)) V0
    have Z0 := Real.sqrt_nonneg ((4*k+1) * (c l^2 + ∑ l ∈ S, c l^2))
    have Z2 := Real.sq_sqrt W0
    have UZ : U ≤ √((4*k+1) * (c l^2 + ∑ l ∈ S, c l^2)) := Real.sqrt_le_sqrt (by
      rw [mul_add]
      exact le_add_of_nonneg_left (mul_nonneg k0 (sq_nonneg _)))
    set Z := √((4*k+1) * (c l^2 + ∑ l ∈ S, c l^2)) with hZ
    have P0 : 0 ≤ ∑ l ∈ S, b l + b l :=
      add_nonneg (sum_nonneg fun j _ => (hv ∅ j (notMem_empty j)).nonneg) B0
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [P0,Z0],?_⟩
    nlinarith only [U2,Z2,UZ,P0,U0,Z0,mul_le_mul_of_nonneg_left UZ P0]

end

end Small

end
end Theory.WilsonSize
