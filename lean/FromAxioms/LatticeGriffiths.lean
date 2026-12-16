import FromAxioms.BoundedInteraction

/-!
# Recovering volume from a Gaussian translation identity

Multiplication by the exponential of the quadratic energy cancels
the translation factor. The resulting measure is a constant multiple
of Lebesgue measure. No determinant formula is needed.
-/
namespace FromAxioms.GaussianVolume
open MeasureTheory ProbabilityTheory GaussianVertex Real
open scoped ENNReal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsGaussian μ] {Q : E → ℝ}

def flat (μ : Measure E) (Q : E → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (exp (Q x)))

theorem invariant (z : Centered μ) (c : Continuous Q)
    (L : E → StrongDual ℝ E)
    (v : ∀ y (X : StrongDual ℝ E), X y = cov[L y,X; μ])
    (h : ∀ x y, Q (x-y) + (L y x - L y y / 2) = Q x) :
    (flat μ Q).IsAddLeftInvariant := by
  constructor
  intro y
  have r : μ.map (fun x => y+x) = μ.tilted (L y) := by
    simpa only [one_smul,one_mul,add_comm _ y] using
      GaussianDisplacement.translate z (L y) y (v y) 1
  have a : (∫ x, exp (L y x) ∂μ) = exp (L y y / 2) := by
    have t := GaussianDisplacement.moment z (L y) 1
    rw [v y (L y),covariance_self (L y).measurable.aemeasurable]
    simpa only [mgf,one_mul,one_pow,mul_one] using t
  apply Measure.ext_of_lintegral
  intro f hf
  let g := fun x => ENNReal.ofReal (exp (Q (x-y))) * f x
  have hg : Measurable g := by unfold g; fun_prop
  unfold flat
  rw [lintegral_map hf (by fun_prop),lintegral_withDensity_eq_lintegral_mul μ (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul μ (by fun_prop)]
  have l : (∫⁻ x, g x ∂μ.map (fun x => y+x)) =
      ∫⁻ x, ENNReal.ofReal (exp (Q x)) * f (y+x) ∂μ := by
    rw [lintegral_map hg (by fun_prop)]
    simp only [g,add_sub_cancel_left]
  simp only [Pi.mul_apply]
  rw [← l,r,Measure.tilted,a,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,g]
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← exp_sub,← exp_add,
    add_comm,h]
  all_goals fun_prop

omit [FiniteDimensional ℝ E] in
theorem finite (μ : Measure E) [IsGaussian μ] (c : Continuous Q) :
    IsFiniteMeasureOnCompacts (flat μ Q) := by
  constructor
  intro K hK
  obtain ⟨B,hb⟩ := hK.bddAbove_image c.continuousOn
  rw [flat,withDensity_apply _ hK.measurableSet]
  apply lt_of_le_of_lt (b := ∫⁻ _ in K, ENNReal.ofReal (exp B) ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hb (Set.mem_image_of_mem Q hx)))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem recover (μ : Measure E) (c : Continuous Q) :
    (flat μ Q).withDensity (fun x => ENNReal.ofReal (exp (-Q x))) = μ := by
  rw [flat,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  suffices (fun x => ENNReal.ofReal (exp (Q x))) *
      (fun x => ENNReal.ofReal (exp (-Q x))) = (1 : E → ℝ≥0∞) by
    rw [this,withDensity_one]
  ext1 x
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    add_neg_cancel,exp_zero,ENNReal.ofReal_one,Pi.one_apply]

theorem isometry (c : Continuous Q) (h : (flat μ Q).IsAddLeftInvariant) (f : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving f (flat μ Q) (flat μ Q) := by
  let : IsFiniteMeasureOnCompacts (flat μ Q) := finite μ c
  have e := Measure.isAddLeftInvariant_eq_smul_of_innerRegular (flat μ Q) volume
  rw [e]
  exact f.measurePreserving.smul_measure _

open QuarticLattice LocalQuartic
variable {n : ℕ} {m : ℝ}

def QF (m : ℝ) (x : Space n) : ℝ := probe n m x.ofLp x / 2

theorem cross (hm : 0 < m) (x y : Space n) :
    probe n m x.ofLp y = probe n m y.ofLp x := by
  have a := pairing hm x.ofLp (probe n m y.ofLp)
  have b := pairing hm y.ofLp (probe n m x.ofLp)
  rw [covariance_comm] at a
  exact b.trans a.symm

theorem translation (hm : 0 < m) (x y : Space n) :
    QF m (x-y) + (probe n m y.ofLp x - probe n m y.ofLp y / 2) = QF m x := by
  have e : probe n m (x-y).ofLp = probe n m x.ofLp - probe n m y.ofLp := by
    change probe n m (x.ofLp - y.ofLp) = _
    simp only [probe,Matrix.sub_vecMul,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  unfold QF
  rw [e,sub_apply,map_sub,map_sub,cross hm x y]
  ring

open Matrix MassiveGreen in
theorem energy (m : ℝ) (x : Space n) :
    QF m x = ((m * spacing n)^2 * ∑ i, x i * x i +
      ∑ e, diff x.ofLp e * diff x.ofLp e) / 2 := by
  have p : probe n m x.ofLp x = x.ofLp ⬝ᵥ (precision n m *ᵥ x.ofLp) := by
    rw [probe,_root_.sum_apply,Matrix.dotProduct_mulVec]
    rfl
  rw [QF,p,precision,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial,vecMul_transpose,gradient_eq]
  rfl

theorem cont (n : ℕ) (m : ℝ) : Continuous (QF m : Space n → ℝ) := by
  rw [show (QF m : Space n → ℝ) = _ from funext (fun x => energy m x)]
  unfold MassiveGreen.diff
  fun_prop

theorem haar (hm : 0 < m) :
    (flat (law n m) (QF m)).IsAddLeftInvariant :=
  invariant (centered n m) (cont n m) (fun x => probe n m x.ofLp)
    (fun y => pairing hm y.ofLp) (translation hm)

end
end FromAxioms.GaussianVolume

/-!
# Ferromagnetic sign averaging

At fixed absolute values the only sign-dependent terms in the action
are the positive nearest-neighbour couplings. Expanding one bond at a
time proves positivity for all sign characters.
-/
namespace FromAxioms.SpinSigns
open Real Finset MeasureTheory
noncomputable section
variable {ι α : Type} [Fintype ι]

abbrev Flips (ι : Type) := ι → ZMod 2
def bit (s : ZMod 2) : ℝ := if s = 0 then 1 else -1

theorem both (s : ZMod 2) : bit s = 1 ∨ bit s = -1 := by unfold bit; split <;> simp

theorem pair (s t : ZMod 2) : bit (s+t) = bit s * bit t := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have e : (2:ZMod 2)=0 := by decide
  rcases h s with rfl|rfl <;> rcases h t with rfl|rfl <;> norm_num [bit]
  exact e

theorem spin (s : ZMod 2) : bit s ^ 2 = 1 := by
  rcases both s with h|h <;> rw [h] <;> norm_num

def edge (i j : ι) (s : Flips ι) := bit (s i) * bit (s j)

omit [Fintype ι] in
theorem hom (i j : ι) (s t : Flips ι) :
    edge i j (s+t) = edge i j s * edge i j t := by
  simp only [edge,Pi.add_apply,pair]
  ring

omit [Fintype ι] in
theorem expansion (i j : ι) (s : Flips ι) (a : ℝ) :
    exp (a * edge i j s) = (exp a + exp (-a))/2 + (exp a - exp (-a))/2 * edge i j s := by
  unfold edge
  rcases both (s i) with u|u <;> rcases both (s j) with v|v <;>
    simp only [u,v,mul_one,mul_neg,neg_neg] <;> ring

theorem character [DecidableEq ι] (χ : Flips ι → ℝ) (h : ∀ s t, χ (s+t) = χ s * χ t) :
    0 ≤ ∑ s, χ s := by
  by_cases a : ∀ s, χ s = 1
  · simp [a]
  push Not at a
  obtain ⟨s,hs⟩ := a
  have e := Equiv.sum_comp (Equiv.addLeft s) χ
  change (∑ t, χ (s + t)) = _ at e
  simp_rw [h,← mul_sum] at e
  exact le_of_eq ((mul_eq_zero.mp (show (χ s - 1) * ∑ t, χ t = 0 by
    rw [sub_mul,one_mul,sub_eq_zero,e])).resolve_left (sub_ne_zero.mpr hs)).symm

theorem ising [DecidableEq ι] (l r : α → ι) (J : α → ℝ) (hj : ∀ a, 0 ≤ J a) (A : Finset α)
    (χ : Flips ι → ℝ) (h : ∀ s t, χ (s+t) = χ s * χ t) :
    0 ≤ ∑ s, χ s * exp (∑ a ∈ A, J a * edge (l a) (r a) s) := by
  classical
  induction A using Finset.induction_on generalizing χ with
  | empty => simpa using character χ h
  | @insert a A ha ih =>
    have z := ih (fun s => χ s * edge (l a) (r a) s) (fun s t => by
      rw [h,hom]; ring)
    have w := ih χ h
    let c := (exp (J a) + exp (-J a))/2
    let b := (exp (J a) - exp (-J a))/2
    have hc : 0 ≤ c := by unfold c; positivity
    have hb : 0 ≤ b := by
      unfold b
      exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith only [hj a]))) (by norm_num)
    apply le_trans (add_nonneg (mul_nonneg hc w) (mul_nonneg hb z))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    rw [sum_insert ha,exp_add,expansion]
    unfold c b
    exact le_of_eq (by ring)

abbrev Space (ι : Type) := EuclideanSpace ℝ ι

def turn (s : Flips ι) (x : Space ι) : Space ι := WithLp.toLp 2 fun i => bit (s i) * x i

omit [Fintype ι] in
theorem twice (s : Flips ι) (x : Space ι) : turn s (turn s x) = x := by
  ext i
  change bit (s i) * (bit (s i) * x i) = _
  rw [← mul_assoc,← sq,spin,one_mul]

def isometry (s : Flips ι) : Space ι ≃ₗᵢ[ℝ] Space ι where
  toFun := turn s
  invFun := turn s
  left_inv := twice s
  right_inv := twice s
  map_add' x y := by ext i; simp [turn,mul_add]
  map_smul' r x := by ext i; simp [turn]; ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    apply sum_congr rfl
    intro i _
    change ‖bit (s i) * x i‖ ^ 2 = _
    rw [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs,spin,one_mul]

omit [Fintype ι] in
theorem absolute (x : Space ι) : ∃ z : Space ι, (∀ i, 0 ≤ z i) ∧
    ∃ t : Flips ι, x = turn t z := by
  refine ⟨WithLp.toLp 2 (fun i => |x i|),fun i => abs_nonneg _,fun i =>
    if 0 ≤ x i then 0 else 1,?_⟩
  ext i
  by_cases h : 0 ≤ x i
  · simp [turn,h,bit,abs_of_nonneg h]
  · simp [turn,h,bit,abs_of_neg (lt_of_not_ge h)]

variable [DecidableEq ι]

theorem average {ν : Measure (Space ι)}
    (hν : ∀ s, MeasurePreserving (turn s) ν ν)
    {f : Space ι → ℝ} (hf : Continuous f) (hi : Integrable f ν)
    (h : ∀ x : Space ι, (∀ i, 0 ≤ x i) → 0 ≤ ∑ s, f (turn s x)) :
    0 ≤ ∫ x, f x ∂ν := by
  have a (x : Space ι) : 0 ≤ ∑ s, f (turn s x) := by
    obtain ⟨z,hz,t,rfl⟩ := absolute x
    have e (s) : turn s (turn t z) = turn (s+t) z := by
      ext i
      simp only [turn,WithLp.ofLp_toLp,Pi.add_apply,pair,mul_assoc]
    simp_rw [e]
    exact (h z hz).trans_eq (Equiv.sum_comp (Equiv.addRight t) (fun s => f (turn s z))).symm
  have b (s) : (∫ x, f (turn s x) ∂ν) = ∫ x, f x ∂ν := by
    rw [← integral_map (hν s).measurable.aemeasurable hf.aestronglyMeasurable,(hν s).map_eq]
  have r : 0 ≤ ∫ x, ∑ s, f (turn s x) ∂ν := integral_nonneg a
  rw [integral_finsetSum (f := fun s x => f (turn s x)) _ (fun s _ => ((hν s).integrable_comp hf.aestronglyMeasurable).mpr hi)] at r
  simp only [b,sum_const,card_univ,nsmul_eq_mul] at r
  exact nonneg_of_mul_nonneg_right r (by positivity)

end
end FromAxioms.SpinSigns

/-!
# The first Griffiths inequality for the lattice integral

No lower bound on the bare quadratic coefficient is used for the
sign argument. The local potential can vary over the lattice.
-/
namespace FromAxioms.LatticeGriffiths
open QuarticLattice MassiveGreen GaussianVolume MeasureTheory ProbabilityTheory
open StableTilt QuarticGibbs Real Finset
open SpinSigns (Flips bit turn edge)
noncomputable section
variable {n : ℕ} {m t : ℝ}
  {V F : Space n → ℝ}

def coupling (x : Space n) (b : Bond n) := x (nextSite b) * x b.1

theorem change (m : ℝ) (x : Space n) (s : Flips (Site n)) :
    -QF m (turn s x) = -QF m x - (∑ b, coupling x b) +
      ∑ b, coupling x b * edge (nextSite b) b.1 s := by
  have a (i : Site n) : turn s x i * turn s x i = x i * x i := by
    change bit (s i) * x i * (bit (s i) * x i) = _
    rw [mul_mul_mul_comm,← sq,SpinSigns.spin,one_mul]
  have b (e : Bond n) : diff (turn s x) e * diff (turn s x) e =
      diff x e * diff x e + 2*coupling x e - 2*(coupling x e * edge (nextSite e) e.1 s) := by
    have w (i j : Site n) : turn s x i * turn s x j =
        x i * x j * edge i j s := by simp only [turn,WithLp.ofLp_toLp,edge]; ring
    unfold diff coupling
    rw [← sq,sub_sq, sq (turn s x (nextSite e)),sq (turn s x e.1),a,a, mul_assoc 2,w]
    ring
  rw [GaussianVolume.energy,GaussianVolume.energy]
  simp only [a,b,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem first (hm : 0 < m) (ht : 0 ≤ t) (v : Stable (law n m) V)
    (sym : ∀ s x, V (turn s x) = V x) (f : Observable (law n m) F)
    (pos : ∀ x : Space n, (∀ i, 0 ≤ x i) → 0 ≤ F x)
    (χ : Flips (Site n) → ℝ) (h : ∀ s u, χ (s+u) = χ s * χ u)
    (act : ∀ s x, F (turn s x) = F x * χ s) :
    0 ≤ mean (law n m) V F t := by
  let ν := flat (law n m) (QF m)
  have p (s) : MeasurePreserving (turn s) ν ν :=
    GaussianVolume.isometry (cont n m) (haar hm) (SpinSigns.isometry s)
  let g := fun x => F x * exp (-t * V x)
  let w := fun x : Space n => ENNReal.ofReal (exp (-QF m x))
  have mw : Measurable w := by have := cont n m; unfold w; fun_prop
  have ew : ν.withDensity w = law n m := recover _ (cont n m)
  have fw : ∀ᵐ x ∂ν, w x < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let G := fun x => g x * exp (-QF m x)
  have ig : Integrable g (law n m) := v.weighted f ht
  have iG : Integrable G ν := by
    rw [← ew,integrable_withDensity_iff mw fw] at ig
    simpa only [w,ENNReal.toReal_ofReal (exp_pos _).le] using ig
  have e : raw (law n m) V F t = ∫ x, G x ∂ν := by
    change (∫ x, g x ∂law n m) = _
    rw [← ew,integral_withDensity_eq_integral_toReal_smul mw fw]
    simp only [w,smul_eq_mul,ENNReal.toReal_ofReal (exp_pos _).le,mul_comm _ (g _),G]
  have c : Continuous G := by
    have := cont n m
    have := v.cont
    have := f.cont
    unfold G g
    fun_prop
  unfold mean
  rw [e]
  apply div_nonneg _ (v.partition ht).le
  apply SpinSigns.average p c iG
  intro x hx
  let d := -QF m x - ∑ b, coupling x b
  have l (s : Flips (Site n)) : G (turn s x) =
      (F x * exp (-t*V x) * exp d) *
        (χ s * exp (∑ b, coupling x b * edge (nextSite b) b.1 s)) := by
    unfold G g d
    rw [act,sym,change,exp_add]
    ring
  simp_rw [l,← mul_sum]
  apply mul_nonneg (mul_nonneg (mul_nonneg (pos _ hx) (exp_pos _).le) (exp_pos _).le)
  exact SpinSigns.ising nextSite Prod.fst (coupling x)
    (fun _ => mul_nonneg (hx _) (hx _)) univ χ h

open NelsonStability

theorem even (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Flips (Site n)) (x : Space n) :
    (localGrid m w hw).action (turn s x) = (localGrid m w hw).action x := by
  apply sum_congr rfl
  intro i _
  have e (a b : ℝ) : GaussianVertex.wick a (bit (s i) * b) = GaussianVertex.wick a b := by
    unfold GaussianVertex.wick
    rcases SpinSigns.both (s i) with h|h <;> rw [h] <;> ring
  exact congrArg (w i * ·) (e _ (x i))

def two (m t : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :=
  mean (law n m) (localGrid m w hw).action (fun x => x i * x j) t

variable {w : Site n → ℝ}

theorem positive (hm : 0 < m) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :
    0 ≤ two m t w hw i j := by
  let g := grid n m
  apply first hm ht (localGrid m w hw).stable (even w hw)
    ((dual _ (g.field i)).mul (dual _ (g.field j)))
    (fun x h => mul_nonneg (h i) (h j)) (edge i j) (SpinSigns.hom i j)
  intro s x
  change bit (s i) * x i * (bit (s j) * x j) = x i * x j * (bit (s i)*bit (s j))
  ring

theorem cubic (hm : 0 < m) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :
    0 ≤ mean (law n m) (localGrid m w hw).action (fun x => (x i)^3 * x j) t := by
  let g := grid n m
  apply first hm ht (localGrid m w hw).stable (even w hw)
    (((dual _ (g.field i)).pow 3).mul (dual _ (g.field j)))
    (fun x h => mul_nonneg (pow_nonneg (h i) 3) (h j)) (edge i j) (SpinSigns.hom i j)
  intro s x
  change (bit (s i) * x i)^3 * (bit (s j) * x j) = x i ^ 3 * x j * (bit (s i)*bit (s j))
  rw [mul_pow,pow_succ (bit _),SpinSigns.spin]
  ring

end
end FromAxioms.LatticeGriffiths
