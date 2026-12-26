import math.WilsonMidplane

/-!
# Terms of the series for the cut plaquettes

`WilsonMidplane` reflects a periodic lattice in planes which cut the time links. The cut
plaquettes enter through the exponential of a positive definite kernel, and every term of the
exponential series is positive definite as well. So the weight of finitely many cut plaquettes
may be replaced by one term of its series. The reflected form of an observable is then still
nonnegative, and it is at most a constant times the original form (`layer`). The constant
depends on the term and on β > 0, but not on the size of the lattice or on the observable.

For the plaquettes of D the variable is `align`, which is 1 plus the sum of 1 + Re tr / N. Its
powers are large where all these plaquettes are trivial. `math.WilsonKernel` uses this.
-/

set_option autoImplicit false

/-! ## Forms with a weight -/

namespace Theory.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {K V M : X → X → ℝ}

/-- A positive definite factor in front of the exponential keeps the form nonnegative. -/
theorem Squares.weighted (m : Squares M) (k : Squares K) {F : X → ℝ} (hf : Continuous F) :
    0 ≤ ∫ p : X × X, F p.1 * F p.2 * (M p.1 p.2 * exp (K p.1 p.2)) ∂μ.prod μ := by
  induction m with
  | basic f c =>
    refine (k.exponential μ (hf.mul c)).trans_eq
      (integral_congr_ae (Eventually.of_forall fun p => ?_))
    change F p.1 * f p.1 * (F p.2 * f p.2) * exp (K p.1 p.2) =
      F p.1 * F p.2 * (f p.1 * f p.2 * exp (K p.1 p.2))
    ring
  | @add A E a b ih ik =>
    have i {Q : X → X → ℝ} (q : Squares Q) :
        Integrable (fun p : X × X => F p.1 * F p.2 * (Q p.1 p.2 * exp (K p.1 p.2)))
          (μ.prod μ) :=
      (((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul
        (q.cont.mul k.cont.rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    refine (add_nonneg ih ik).trans_eq ?_
    rw [← integral_add (i a) (i b)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change _ + _ = F p.1 * F p.2 * ((A p.1 p.2 + E p.1 p.2) * exp (K p.1 p.2))
    ring

/-- As a form, one term of the exponential series is at most the exponential. -/
theorem Squares.term_le (v : Squares V) (k : Squares K) (n : ℕ) {F : X → ℝ}
    (hf : Continuous F) :
    ∫ p : X × X, F p.1 * F p.2 *
        (V p.1 p.2 ^ n / (Nat.factorial n : ℝ) * exp (K p.1 p.2)) ∂μ.prod μ ≤
      ∫ p : X × X, F p.1 * F p.2 * (exp (V p.1 p.2) * exp (K p.1 p.2)) ∂μ.prod μ := by
  let S (m : ℕ) (p : X × X) :=
    F p.1 * F p.2 * (WilsonTransfer.series m (V p.1 p.2) * exp (K p.1 p.2))
  let B := fun p : X × X => |F p.1 * F p.2| * (exp |V p.1 p.2| * exp (K p.1 p.2))
  have cF : Continuous fun p : X × X => F p.1 * F p.2 :=
    (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have int {f : X × X → ℝ} (h : Continuous f) : Integrable f (μ.prod μ) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have t : Tendsto (fun m => ∫ p, S m p ∂μ.prod μ) atTop
      (𝓝 (∫ p : X × X, F p.1 * F p.2 * (exp (V p.1 p.2) * exp (K p.1 p.2)) ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun m => (cF.mul ((v.series m).cont.mul k.cont.rexp)).aestronglyMeasurable)
      (int (cF.abs.mul (v.cont.abs.rexp.mul k.cont.rexp)))
      (fun m => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · dsimp only [S,B]
      rw [Real.norm_eq_abs,abs_mul (F p.1 * F p.2),abs_mul (WilsonTransfer.series m _),
        abs_of_pos (exp_pos (K p.1 p.2))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (series_le m _) (exp_pos _).le)
        (abs_nonneg _)
    exact (((series_exp _).tendsto_sum_nat).mul_const _).const_mul _
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_gt_atTop n] with m hm
  -- the other terms of the partial sum form a positive definite kernel
  have o : Squares fun x y => ∑ i ∈ (range m).erase n, V x y ^ i / (Nat.factorial i : ℝ) :=
    Squares.sum _ (fun i x y => V x y ^ i / (Nat.factorial i : ℝ)) fun i => by
      simp only [div_eq_inv_mul]
      exact (v.power i).scale (by positivity)
  have q := o.weighted μ k hf
  have e (p : X × X) : S m p =
      F p.1 * F p.2 * (V p.1 p.2 ^ n / (Nat.factorial n : ℝ) * exp (K p.1 p.2)) +
      F p.1 * F p.2 * ((∑ i ∈ (range m).erase n, V p.1 p.2 ^ i / (Nat.factorial i : ℝ)) *
        exp (K p.1 p.2)) := by
    dsimp only [S,WilsonTransfer.series]
    rw [← add_sum_erase (range m) _ (mem_range.mpr hm)]
    ring
  have i : Integrable (fun p : X × X => F p.1 * F p.2 *
      (V p.1 p.2 ^ n / (Nat.factorial n : ℝ) * exp (K p.1 p.2))) (μ.prod μ) :=
    int (cF.mul (((v.cont.pow n).div_const _).mul k.cont.rexp))
  have j : Integrable (fun p : X × X => F p.1 * F p.2 *
      ((∑ i ∈ (range m).erase n, V p.1 p.2 ^ i / (Nat.factorial i : ℝ)) * exp (K p.1 p.2)))
        (μ.prod μ) := int (cF.mul (o.cont.mul k.cont.rexp))
  simp only [e]
  rw [integral_add i j]
  exact le_add_of_nonneg_right q

end

end
end Theory.WilsonTransfer

/-! ## The cut plaquettes of a torus -/

namespace Theory.WilsonMidplane
open Theory.WilsonLocal Theory.WilsonTransfer Theory.WilsonMirror
open Set MeasureTheory WilsonResampling
noncomputable section

section
variable [Extra]
variable {L : ℕ}

/-- A plaquette which is cut by the plane between the times 0 and 1. -/
def Cut (p : Site L × Plane) : Prop := p.2.val.1 = 0 ∧ height p.1 = 0

variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- One plus the sum of 1 + Re tr / N over the plaquettes of D. -/
def align (D : Finset (Site L × Plane)) (x : Link L → G) : ℝ :=
  1 + ∑ p ∈ D, (1 + R.trace ((grid (side L)).face p x))

theorem align_cont [IsTopologicalGroup G] (D : Finset (Site L × Plane)) :
    Continuous (align (L := L) R D) := by
  refine continuous_const.add (continuous_finsetSum _ fun p _ =>
    continuous_const.add (R.cont_trace.comp ?_))
  unfold Sides.face
  fun_prop

/-- On a glued configuration `align` depends on the two sides through their factors. -/
theorem glue_align [NeZero L] [Nonempty N] {H : ℕ} (hL : L = 2*H)
    {D : Finset (Site L × Plane)} (hD : ∀ p ∈ D, Cut p) (x y : Link L → G) :
    align R D (glue H x (midway y)) =
      1 + ∑ p ∈ D, (1 + R.trace (wing H x p * (wing H y p)⁻¹)) := by
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun p hp => ?_)
  obtain ⟨a,b⟩ := hD p hp
  have h := glue_face R hL x y p
  rw [ite_eq_right fun k : Above H p => by have := k.1; omega,
    ite_eq_right fun k : Below H p => by
      simp only [Below,ite_eq_left a] at k
      omega,zero_add,zero_add] at h
  linarith only [h]

end

section
variable [Extra]
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- **One term of the series for the cut plaquettes.** Let D be a set of plaquettes which are
cut by the plane between the times 0 and 1. Replace their weight by a power of `align`. The
reflected form of an observable of the times 1, …, H is still nonnegative, and up to the
factor βⁿ/n! it is at most the form with the Wilson weight. -/
theorem layer {H : ℕ} (hL : L = 2*H) {β : ℝ} (hb : 0 ≤ β) {D : Finset (Site L × Plane)}
    (hD : ∀ p ∈ D, Cut p) (n : ℕ) (F : C(Link L → G,ℝ))
    (hF : ∀ x y : Link L → G, (∀ e, Upper H e → x e = y e) → F x = F y) :
    0 ≤ ∫ x, F (midway x) * F x *
        (align R D x ^ n * Real.exp (-β * align R D x)) ∂law R ν L β ∧
      β^n / (Nat.factorial n : ℝ) * ∫ x, F (midway x) * F x *
          (align R D x ^ n * Real.exp (-β * align R D x)) ∂law R ν L β ≤
        ∫ x, F (midway x) * F x ∂law R ν L β := by
  classical
  let X := Link L → G
  let μ : Measure X := Measure.pi fun _ => ν
  let d := density (energy (L := L) R β)
  have hd : ∀ x, 0 < d x := density_pos _
  let r (x y : X) (p : Site L × Plane) : ℝ := R.trace (wing H x p * (wing H y p)⁻¹)
  let A (x y : X) : ℝ := 1 + ∑ p ∈ D, (1 + r x y p)
  let K (x y : X) : ℝ := β * ∑ p ∈ Dᶜ, r x y p
  have sr (p : Site L × Plane) : Squares fun x y : X => r x y p :=
    R.squares ((continuous_apply p).comp (wing_cont H))
  have sA : Squares A := (Squares.constant zero_le_one).add
    (Squares.sum D (fun p x y => 1 + r x y p) fun p =>
      (Squares.constant zero_le_one).add (sr p))
  have sK : Squares K := (Squares.sum Dᶜ (fun p x y => r x y p) sr).scale hb
  let f (x : X) : ℝ := F x * Real.exp (-cost R H β x)
  have cf : Continuous f := F.continuous.mul (cost_cont R H β).neg.rexp
  let c : ℝ := Real.exp (-β * (Fintype.card (Site L × Plane) + 1 + D.card))
  have ker (x y : X) : R.kernel β (wing H x) (wing H y) =
      c * (Real.exp (β * A x y) * Real.exp (K x y)) := by
    have s : R.interaction (wing H x) (wing H y) = ∑ p ∈ D, r x y p + ∑ p ∈ Dᶜ, r x y p :=
      (Finset.sum_add_sum_compl D _).symm
    have u : A x y = 1 + D.card + ∑ p ∈ D, r x y p := by
      simp only [A,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
      ring
    rw [Colour.kernel,← Real.exp_add,← Real.exp_add,s,u]
    congr 1
    simp only [K]
    ring
  have claim (W : C(ℝ,ℝ)) : ∫ x, F (midway x) * F x * W (align R D x) ∂law R ν L β =
      c / (∫ x, d x ∂μ) * ∫ p : X × X, f p.1 * f p.2 *
        (W (A p.1 p.2) * (Real.exp (β * A p.1 p.2) * Real.exp (K p.1 p.2))) ∂μ.prod μ := by
    let E : C(X,ℝ) := F.comp ⟨midway,midway_cont⟩ * F * W.comp ⟨align R D,align_cont R D⟩
    have a : ∫ x, F (midway x) * F x * W (align R D x) ∂tilt μ d = mean μ d E :=
      integral_tilt μ d hd E
    have g : MeasurePreserving (fun p : X × X => glue H p.1 (midway p.2)) (μ.prod μ) μ :=
      (glue_prior ν H).comp ((MeasurePreserving.id μ).prod (midway_prior ν))
    have i := integral_map (μ := μ.prod μ) g.measurable.aemeasurable
      (f := fun x => (d*E) x) (d*E).continuous.aestronglyMeasurable
    rw [g.map_eq] at i
    rw [law_eq,a]
    change (∫ x, (d*E) x ∂μ) / (∫ x, d x ∂μ) = _
    rw [i,div_mul_eq_mul_div,← integral_const_mul]
    refine congrArg (· / ∫ x, d x ∂μ) (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
    change density (energy R β) (glue H p.1 (midway p.2)) *
      (F (midway (glue H p.1 (midway p.2))) * F (glue H p.1 (midway p.2)) *
        W (align R D (glue H p.1 (midway p.2)))) = _
    rw [hF _ _ fun e he => glue_midway hL p.1 p.2 he,hF _ _ fun e he => glue_upper p.1 _ he,
      glue_weight R hL,glue_align R hL hD,ker]
    simp only [f,A,r]
    ring
  have hc : 0 ≤ c / ∫ x, d x ∂μ := div_nonneg (Real.exp_pos _).le (partition_pos μ d hd).le
  have power := claim ⟨fun a => a^n * Real.exp (-β * a),by fun_prop⟩
  have full := claim 1
  have cancel (a : ℝ) : Real.exp (-β * a) * Real.exp (β * a) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  have e (x y : X) : A x y ^ n * Real.exp (-β * A x y) *
      (Real.exp (β * A x y) * Real.exp (K x y)) = A x y ^ n * Real.exp (K x y) := by
    rw [← mul_assoc,mul_assoc (A x y ^ n),cancel,mul_one]
  simp only [ContinuousMap.coe_mk,e] at power
  simp only [one_apply,mul_one,one_mul] at full
  rw [power,full]
  refine ⟨mul_nonneg hc ((sA.power n).weighted μ sK cf),?_⟩
  have t := (sA.scale hb).term_le μ sK n cf
  have s : β^n / (Nat.factorial n : ℝ) * ∫ p : X × X, f p.1 * f p.2 *
      (A p.1 p.2 ^ n * Real.exp (K p.1 p.2)) ∂μ.prod μ = ∫ p : X × X, f p.1 * f p.2 *
        ((β * A p.1 p.2)^n / (Nat.factorial n : ℝ) * Real.exp (K p.1 p.2)) ∂μ.prod μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change _ = f p.1 * f p.2 * ((β * A p.1 p.2)^n / _ * _)
    rw [mul_pow]
    ring
  rw [mul_left_comm,s]
  exact mul_le_mul_of_nonneg_left t hc

end

end
end Theory.WilsonMidplane
