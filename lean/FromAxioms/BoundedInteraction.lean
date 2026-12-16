import FromAxioms.NelsonStability
import FromAxioms.LocalQuartic

/-!
# Cutoff-independent moments of local Wick powers

The variance uses a single covariance row bound. Higher moments need
no further lattice estimates. The interacting estimate is uniform for
bounded interaction area and bounded coupling.
-/
namespace FromAxioms.LocalWickMoments
open WickTail WickPolynomials WickEnergy StableTilt GaussianVertex MeasureTheory
open ProbabilityTheory Finset QuarticLattice NelsonStability Real
noncomputable section
variable {n : ℕ} {m L R t : ℝ} {a w : Site n → ℝ}

def rowBound (d : ℕ) := 1 + 4*GreenPowers.level d^(2*d+1)
def varBound (L R : ℝ) (d : ℕ) := R^2 * L * ((d+1).factorial * rowBound d)

theorem row (hm : 1 ≤ m) (hw : Local w L) (i : Site n) (d : ℕ) :
    (∑ k, w k * covar n m i k^(d+1)) ≤ rowBound d := by
  have hp := zero_lt_one.trans_le hm
  apply le_trans _ (UniformGreen.all_powers hp (UniformGreen.fits hm n) i d)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  change w k * MassiveGreen.green m k i ^ (d+1) ≤ _
  rw [GreenScales.symmetric hp i k]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (MassiveGreen.nonneg hp i k) _)
  rw [mul_pow]
  exact (hw.cell k).trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hm))

theorem variance (hm : 1 ≤ m) (hw : Local w L) (hr : 0 ≤ R)
    (ha : ∀ i, |a i| ≤ R * w i) (d : ℕ) :
    (∫ x, X (covar n m) (d+1) a x ∂law n m) ≤ varBound L R d := by
  have hp := zero_lt_one.trans_le hm
  have h := (positive n hp).inv.posSemidef
  let b := ((d+1).factorial : ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hrb : 0 ≤ rowBound d := by unfold rowBound GreenPowers.level; positivity
  change (∫ x, X _ _ _ x ∂WickPolynomials.dist (covar n m)) ≤ _
  rw [WickMoments.variance h]
  refine le_trans (b := ∑ i, R^2 * w i * b * rowBound d) (sum_le_sum fun i _ => ?_) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (row hm hw i d)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hw.nonneg i)) hb))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have p := (le_abs_self (a i * a j)).trans ((abs_mul _ _).le.trans
      (mul_le_mul (ha i) (ha j) (abs_nonneg _) (mul_nonneg hr (hw.nonneg i))))
    have z : 0 ≤ covar n m i j := MassiveGreen.nonneg hp j i
    convert mul_le_mul_of_nonneg_right p (mul_nonneg hb (pow_nonneg z (d+1))) using 1
    ring
  · rw [← sum_mul,← sum_mul,← mul_sum,mul_assoc (_ * _) b]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.area (sq_nonneg R))
      (mul_nonneg hb hrb)


def momentBound (L R : ℝ) (d p : ℕ) :=
  ((2*p+1:ℝ)^(d+1) * varBound L R d)^(p+1)

theorem free (hm : 1 ≤ m) (hw : Local w L) (hr : 0 ≤ R)
    (ha : ∀ i, |a i| ≤ R * w i) (d p : ℕ) :
    (∫ x, X (covar n m) (d+1) a x ^ (p+1) ∂law n m) ≤ momentBound L R d p := by
  have h : (covar n m).PosSemidef := (positive n (zero_lt_one.trans_le hm)).inv.posSemidef
  exact (WickMoments.hypercontractivity h a p (d+1)).trans
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (variance hm hw hr ha d) (by positivity)) _)

open QuarticGibbs

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Fintype ι] {μ : Measure E} [IsGaussian μ] {G : Grid μ ι}

theorem partition (h : Centered μ) (G : Grid μ ι) (ht : 0 ≤ t) :
    1 ≤ raw μ G.action (fun _ => 1) t := by
  have zero : (∫ x, G.action x ∂μ) = 0 := by
    unfold Grid.action
    rw [integral_finsetSum _ (fun i _ => (G.vertex_obs i).int.const_mul _)]
    apply sum_eq_zero
    intro i _
    have r := (insertion h (G.field i) (G.field i)).1
    simp only [pow_zero,one_mul] at r
    rw [integral_const_mul,show (∫ x, G.vertex i x ∂μ) = 0 from r,mul_zero]
  have i := G.stable.weighted (Observable.const μ 1) ht
  have c := integral_mono ((G.stable.toObservable.int.const_mul (-t)).add (integrable_const 1)) i
    (fun x => by simpa only [Pi.add_apply,one_mul] using Real.add_one_le_exp (-t*G.action x))
  change (∫ x, -t * G.action x + 1 ∂μ) ≤ raw μ G.action (fun _ => 1) t at c
  rw [integral_add (G.stable.toObservable.int.const_mul (-t)) (integrable_const 1),
    integral_const_mul,zero] at c
  simpa only [mul_zero,zero_add,integral_const,probReal_univ,one_smul] using c

theorem compare (h : Centered μ) (G : Grid μ ι) (ht : 0 ≤ t) {f : E → ℝ}
    (hf : Observable μ f) {B Z : ℝ} (b : (∫ x, f x^2 ∂μ) ≤ B)
    (z : (∫ x, exp (-(2*t)*G.action x) ∂μ) ≤ Z) :
    mean μ G.action f t ≤ B + Z := by
  have iz : Integrable (fun x => exp (-(2*t)*G.action x)) μ := by
    simpa only [one_mul] using G.stable.weighted (Observable.const μ 1)
      (show 0 ≤ 2*t by positivity)
  have p : 0 ≤ B + Z := add_nonneg ((integral_nonneg fun x => sq_nonneg _).trans b)
    ((integral_nonneg fun x => (exp_pos _).le).trans z)
  unfold mean
  rw [div_le_iff₀ (G.stable.partition ht)]
  apply le_trans _ (le_mul_of_one_le_right p (partition h G ht))
  apply le_trans _ (add_le_add b z)
  rw [← integral_add (hf.pow 2).int iz]
  refine integral_mono (G.stable.weighted hf ht) ((hf.pow 2).int.add iz) ?_
  intro x
  change f x * exp (-t*G.action x) ≤ f x^2 + exp (-(2*t)*G.action x)
  rw [show -(2*t)*G.action x = -t*G.action x + -t*G.action x by ring,exp_add]
  nlinarith only [sq_nonneg (f x - exp (-t*G.action x)),sq_nonneg (f x),
    sq_nonneg (exp (-t*G.action x))]

theorem gibbs (hm : 1 ≤ m) (hw : Local w L) (hr : 0 ≤ R)
    (ha : ∀ i, |a i| ≤ R * w i) (ht : 0 ≤ t) {Z : ℝ}
    (z : (∫ x, exp (-(2*t)*U (covar n m) 4 w x) ∂law n m) ≤ Z) (d p : ℕ) :
    mean (law n m) (localGrid m w hw.nonneg).action
        (fun x => U (covar n m) (d+1) a x ^ (p+1)) t ≤ momentBound L R d p + Z := by
  have r := free hm hw hr ha d p
  simp only [X,← pow_mul,mul_comm 2 (p+1)] at r
  apply compare (QuarticLattice.centered n m) _ ht ((testU _ 0 _ _).obs.pow (p+1))
  · simpa only [← pow_mul] using r
  · rwa [action hm]


end
end FromAxioms.LocalWickMoments

/-!
# A common weak-coupling interval at bounded interaction area

The lattice and enclosing torus are unrestricted. The support of the
interaction is allowed to vary with the lattice under one area bound.
No convergence of the field or of its moments is assumed in the estimate.
-/
namespace FromAxioms.BoundedInteraction
open WickTail WickPolynomials StableTilt MeasureTheory ProbabilityTheory
open QuarticLattice QuarticGibbs NelsonStability Real LocalWickMoments LocalQuartic
noncomputable section
variable {n : ℕ} {m L t Z : ℝ} {w f : Site n → ℝ}

def bound (L Z : ℝ) :=
  2 + 6*(momentBound L 4 2 3 + Z) + 6*(momentBound L 12 1 1 + Z) +
    2*(momentBound L 24 0 1 + Z)

theorem coefficients (hw : Local w L) (hf : ∀ i, |f i| ≤ 1)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (i : Site n) :
    |r*w i*(f i)^k| ≤ r*w i := by
  have p := mul_nonneg hr (hw.nonneg i)
  rw [abs_mul,abs_of_nonneg p,abs_pow]
  exact mul_le_of_le_one_right p (pow_le_one₀ (abs_nonneg _) (hf i))

theorem control (hm : 1 ≤ m) (hw : Local w L) (hf : ∀ i, |f i| ≤ 1) (ht : 0 ≤ t)
    (z : (∫ x, exp (-(2*t)*U (covar n m) 4 w x) ∂law n m) ≤ Z) :
    let G := localGrid m w hw.nonneg
    let v := vector f
    mean (law n m) G.action (fun x =>
      HermiteResponse.cost (cubic G v x) (quadratic G v x) (linear G v x)) t ≤ bound L Z := by
  let G := localGrid m w hw.nonneg
  let v := vector f
  let a := fun i => 4*w i*f i^1
  let b := fun i => 12*w i*f i^2
  let c := fun i => 24*w i*f i^3
  have e (i) : Var[G.field i; law n m] = covar n m i i :=
    variance_eval_multivariateGaussian (positive n (zero_lt_one.trans_le hm)).inv.posSemidef i
  have ha : cubic G v = U (covar n m) 3 a := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    rw [e]
    change 4 * w i * f i * (x i ^ 3 - 3 * covar n m i i * x i) =
      a i * H (covar n m i i) 3 (x i)
    norm_num only [a,H]
    ring
  have hb : quadratic G v = U (covar n m) 2 b := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    rw [e]
    change 12 * w i * f i^2 * (x i ^ 2 - covar n m i i) =
      b i * H (covar n m i i) 2 (x i)
    norm_num only [b,H]
    ring
  have hc : linear G v = U (covar n m) 1 c := by rfl
  have q := derivatives G v
  have s := G.stable
  have i := (Observable.const (law n m) 2).add ((Observable.const _ 6).mul (q.a.obs.pow 4))
  have j := (Observable.const (law n m) 6).mul (q.b.obs.pow 2)
  have k := (Observable.const (law n m) 2).mul (q.c.obs.pow 2)
  dsimp only
  unfold HermiteResponse.cost
  rw [HermiteResponse.add s ht (i.add j) k,HermiteResponse.add s ht i j,
    HermiteResponse.add s ht (Observable.const _ 2) ((Observable.const _ 6).mul (q.a.obs.pow 4)),
    HermiteResponse.const s ht,HermiteResponse.scale,HermiteResponse.scale,HermiteResponse.scale]
  change 2 + 6 * mean _ G.action (fun x => cubic G v x ^ 4) t +
    6 * mean _ G.action (fun x => quadratic G v x ^ 2) t +
    2 * mean _ G.action (fun x => linear G v x ^ 2) t ≤ _
  rw [ha,hb,hc]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (gibbs hm hw (by norm_num : (0:ℝ) ≤ 4)
      (coefficients hw hf 1 (by norm_num)) ht z 2 3) (by norm_num)))
    (mul_le_mul_of_nonneg_left (gibbs hm hw (by norm_num : (0:ℝ) ≤ 12)
      (coefficients hw hf 2 (by norm_num)) ht z 1 1) (by norm_num)))
    (mul_le_mul_of_nonneg_left (gibbs hm hw (by norm_num : (0:ℝ) ≤ 24)
      (coefficients hw hf 3 (by norm_num)) ht z 0 1) (by norm_num))


/-- A uniform interval of coupling constants works simultaneously for
every mesh. A unit fourth-order overlap fixes the signal normalization. -/
theorem uniform (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m t : ℝ} {w f : Site n → ℝ}, 1 ≤ m →
      ∀ hw : Local w L, (∀ i, |f i| ≤ 1) → 1 ≤ ∑ i, w i * f i^4 → 0 < t → t ≤ δ →
      (localGrid m w hw.nonneg).connected (probe n m f) t ≤ -12*t := by
  obtain ⟨Z,_,hz⟩ := NelsonStability.uniform (by norm_num : (0:ℝ) ≤ 2) hL
  let K := max 1 (bound L Z)
  have k : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min 1 (12/K),by positivity,?_⟩
  intro n m t w f hm hw hf ho ht hu
  have p := zero_lt_one.trans_le hm
  have l := hu.trans (min_le_left _ _)
  have r := (le_div_iff₀ k).mp (hu.trans (min_le_right _ _))
  let G := localGrid m w hw.nonneg
  let v := vector f
  have z := hz hm hw (show 0 ≤ 2*t by positivity) (by linarith)
  have b := (control hm hw hf ht.le z).trans (le_max_right (1:ℝ) _)
  have d := HermiteResponse.bound (derivatives G v) (probe n m f) (QuarticLattice.centered n m)
    (pairing p f) ht.le l
  have a : 1 ≤ top G v := ho
  refine d.trans ?_
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left b (sq_nonneg t)))
  change -(t)*(24*top G v) + t^2 * K ≤ _
  linarith only [mul_le_mul_of_nonneg_left r ht.le,mul_le_mul_of_nonneg_left a ht.le]

/-- The hypotheses are realized by an interaction occupying one unit
square and a displacement that is one throughout that square. -/
def tile (n : ℕ) (i : Site n) :=
  if i ∈ Finset.univ.map (square n) then spacing n^2 else 0

theorem area (n : ℕ) : (∑ i, tile n i) = 1 := by
  simp only [tile,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_map]
  simp [Block,spacing]
  field_simp

theorem unit (n : ℕ) : Local (tile n) 1 := by
  refine ⟨fun i => ?_,fun i => ?_,(area n).le⟩
  · unfold tile
    split <;> positivity
  · unfold tile
    split
    · exact le_rfl
    · positivity

theorem square_signal :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m t : ℝ} {f : Site n → ℝ}, 1 ≤ m → Plateau f →
      (∀ i, |f i| ≤ 1) → 0 < t → t ≤ δ →
      (localGrid m (tile n) (unit n).nonneg).connected (probe n m f) t ≤ -12*t := by
  obtain ⟨δ,hδ,u⟩ := uniform (show (0:ℝ) < 1 by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro n m t f hm hp hf ht hu
  apply u hm (unit n) hf _ ht hu
  rw [← area n]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Finset.univ.map (square n)
  · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
    exact le_mul_of_one_le_right ((unit n).nonneg _) (one_le_pow₀ (hp k))
  · simp [tile,hi]


end
end FromAxioms.BoundedInteraction
