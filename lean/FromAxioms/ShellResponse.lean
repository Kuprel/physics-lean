import FromAxioms.WickProjection

/-!
# Testing the interaction in a distant region

Work with arbitrary nonnegative quartic weights bounded by the cell
area. The smoothed vertex can be located anywhere. Its variance costs
only the number of mass doublings and its decay estimate is independent
of that number.
-/
namespace FromAxioms.ShellProbes
open Finset Real QuarticLattice MassiveGreen
open StableTilt QuadraticTilt PolynomialComparison
open BulkCorrelations (Sample)
open LatticeGriffiths (two)
open NelsonStability (localGrid)
open WickTail (Local)
open UniformClustering (radius)
noncomputable section

variable {n : ℕ} {t L M R : ℝ} {f w : Site n → ℝ}

def model (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) : Model n :=
  ⟨1,t,w,zero_lt_one,ht,hw⟩

theorem pair (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :
    (model ht hw).D i j 0 = two 1 t w hw i j :=
  LatticeSkeleton.original (model ht hw) (SecondGriffiths.pair i j)

theorem variance (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L) (h : Sample M f) :
    form (model ht hw.nonneg) f f ≤ M*(M+M) := by
  have a (i : Site n) : ∑ j, (model ht hw.nonneg).D i j 0 * f j ≤ M+M := by
    have b := UniformClustering.trial le_rfl ht hs hw.nonneg hw.cell
    have x (j : Site n) : (model ht hw.nonneg).D i j 0 * f j ≤
        M*spacing n^2 * green 1 i j + f j := by
      rw [pair]
      have q : TorusDecay.u i j ≤ 1 := exp_le_one_iff.mpr (by
        linarith only [TorusDecay.positive i j] : -TorusDecay.dist i j / 16 ≤ 0)
      have p : two 1 t w hw.nonneg i j ≤ green 1 i j + 1 :=
        (b.upper i j).trans (add_le_add_right q _)
      linarith only [mul_le_mul_of_nonneg_right p (h.pos j),
        mul_le_mul_of_nonneg_left (h.cell j) (nonneg zero_lt_one i j)]
    have u := sum_le_sum (s := univ) (fun j _ => x j)
    have q := MassiveGreen.mass zero_lt_one i
    rw [one_mul] at q
    rw [sum_add_distrib,← mul_sum,mul_assoc,q,mul_one] at u
    exact u.trans (add_le_add_right h.total _)
  have q := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (a i) (h.pos i)
  rw [← sum_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_right h.total (add_nonneg h.nn h.nn))

def massScale (k : ℕ) : ℝ := 2^k * 1

theorem heavy (k : ℕ) : 1 ≤ massScale k := WickTail.mass_le le_rfl k

def avg (k : ℕ) (i : Site n) := ResolventAverage.weights 1 (massScale k) i

theorem pos (k : ℕ) (i : Site n) : 0 ≤ avg k i :=
  ResolventAverage.pos zero_lt_one (heavy k) i

theorem total (k : ℕ) (i : Site n) : ∑ j, avg k i j ≤ 1 :=
  ResolventAverage.total zero_lt_one (heavy k) i

theorem average (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L) (k : ℕ) (i : Site n) :
    form (model ht hw.nonneg) (avg k i) (avg k i) ≤ 3072 * k + 1 := by
  let D := two 1 t w hw.nonneg
  let a := avg k i
  have e (j : Site n) :
      ∑ z, D j z * a z ≤ green 1 i j + 1 := by
    have h := AverageDecay.upper le_rfl ht hs hw.nonneg hw.cell (heavy k) i j
    have u : TorusDecay.u i j ≤ 1 := exp_le_one_iff.mpr (by
      linarith only [TorusDecay.positive i j] : -TorusDecay.dist i j / 16 ≤ 0)
    refine le_trans ?_ (h.trans (add_le_add
      (sub_le_self _ (nonneg (zero_lt_one.trans_le (heavy k)) i j)) u))
    apply sum_le_sum
    intro z _
    unfold D
    rw [TreeConvolution.exchange,mul_comm]
    exact le_rfl
  unfold form
  simp_rw [pair]
  have u := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (e j) (pos k i j))
  simp only [mul_add,mul_one,sum_add_distrib] at u
  refine u.trans (add_le_add ?_ (total k i))
  exact (ResolventAverage.exchange zero_lt_one (heavy k) i i).le.trans
    (GreenScales.diagonal le_rfl i k)

def Away (f : Site n → ℝ) (i : Site n) (R : ℝ) :=
  ∀ j, f j ≠ 0 → R ≤ TorusDecay.dist i j

theorem mixed (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L)
    (h : Sample M f) (k : ℕ) (i : Site n) (hr : 1 ≤ R) (p : Away f i R) :
    form (model ht hw.nonneg) f (avg k i) ≤ M * (110657 * exp (-R/16)) := by
  let C := 110657 * exp (-R/16)
  have c : 0 ≤ C := by unfold C; positivity
  unfold form
  simp_rw [pair]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.total c)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  by_cases u : f j = 0
  · rw [u,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (h.pos j)
  have e := p j u
  have a := AverageDecay.decay le_rfl ht hs hw.nonneg hw.cell (heavy k) i j (hr.trans e)
  refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [e])) (by norm_num)))
  exact sum_le_sum fun z _ => by rw [TreeConvolution.exchange,mul_comm]; exact le_rfl

end
end FromAxioms.ShellProbes

namespace FromAxioms.GibbsCovariance
open Real MeasureTheory ProbabilityTheory Finset
open StableTilt
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {V F G H : E → ℝ} {t : ℝ}

def centered (μ : Measure E) (V F : E → ℝ) (t : ℝ) (x : E) :=
  F x - mean μ V F t

def covar (μ : Measure E) (V F G : E → ℝ) (t : ℝ) :=
  mean μ V (fun x => centered μ V F t x * G x) t

omit [BorelSpace E] in
theorem obs (p : Observable μ F) : Observable μ (centered μ V F t) :=
  p.sub (Observable.const _ _)

theorem formula (h : Stable μ V) (ht : 0 ≤ t) (p : Observable μ F) (q : Observable μ G) :
    covar μ V F G t = mean μ V (fun x => F x * G x) t - mean μ V F t * mean μ V G t := by
  unfold covar centered
  simp_rw [sub_mul]
  rw [HermiteResponse.sub h ht (p.mul q) ((Observable.const _ _).mul q),HermiteResponse.scale]

theorem const (h : Stable μ V) (ht : 0 ≤ t) (p : Observable μ F) (a : ℝ) :
    covar μ V F (fun _ => a) t = 0 := by
  rw [formula h ht p (Observable.const _ _),HermiteResponse.const h ht]
  simp_rw [mul_comm _ a,HermiteResponse.scale,sub_self]

theorem sub (h : Stable μ V) (ht : 0 ≤ t) (p : Observable μ F) (q : Observable μ G)
    (u : Observable μ H) :
    covar μ V F (fun x => G x - H x) t = covar μ V F G t - covar μ V F H t := by
  unfold covar
  simp_rw [mul_sub]
  exact HermiteResponse.sub h ht ((obs p).mul q) ((obs p).mul u)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem scale (μ : Measure E) (V F G : E → ℝ) (t c : ℝ) :
    covar μ V F (fun x => c*G x) t = c * covar μ V F G t := by
  unfold covar
  simp_rw [mul_left_comm (centered _ _ _ _ _) c,HermiteResponse.scale]

theorem linear (h : Stable μ V) (ht : 0 ≤ t) (p : Observable μ F)
    {I : Type} [Fintype I] (a : I → ℝ) {G : I → E → ℝ} (q : ∀ i, Observable μ (G i)) :
    covar μ V F (fun x => ∑ i, a i * G i x) t = ∑ i, a i * covar μ V F (G i) t := by
  unfold covar
  simp_rw [mul_sum,mul_left_comm (centered _ _ _ _ _) (a _)]
  exact StableTilt.linear h ht a (F := fun i x => centered μ V F t x * G i x)
    (fun i => (obs p).mul (q i))

theorem wick (h : Stable μ V) (ht : 0 ≤ t) (p : Observable μ F) (q : Observable μ G)
    (c : ℝ) :
    covar μ V F (fun x => GaussianVertex.wick c (G x)) t =
      covar μ V F (fun x => G x ^ 4) t - 6*c*covar μ V F (fun x => G x ^ 2) t := by
  have r := (q.pow 4).sub ((Observable.const _ (6*c)).mul (q.pow 2))
  have e (x : E) : GaussianVertex.wick c (G x) = G x^4 - 6*c*G x^2 - -(3*c^2) := by
    unfold GaussianVertex.wick; ring
  simp_rw [e]
  rw [sub h ht p r (Observable.const _ _),const h ht p,sub_zero,
    sub h ht p (q.pow _) ((Observable.const _ _).mul (q.pow _)),scale]

theorem second (h : Stable μ V) (ht : 0 ≤ t) (p : Observable μ F) {D B : ℝ}
    (a : 0 ≤ mean μ V F t) (b : mean μ V F t ≤ B)
    (d : mean μ V (fun x => F x ^ 2) (2*t) ≤ D) :
    mean μ V (fun x => centered μ V F t x ^ 2) (2*t) ≤ 2*(D+B^2) := by
  have u := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht
  have e (x : E) : centered μ V F t x ^ 2 ≤ 2 * (F x ^ 2 + B^2) := by
    unfold centered
    linarith only [sq_nonneg (F x + mean μ V F t),pow_le_pow_left₀ a b 2]
  refine le_trans (HermiteResponse.mono h u ((obs p).pow _)
    ((Observable.const _ _).mul ((p.pow _).add (Observable.const _ _))) e) ?_
  rw [HermiteResponse.scale,HermiteResponse.add h u (p.pow _) (Observable.const _ _),
    HermiteResponse.const h u]
  linarith only [d]

end
end FromAxioms.GibbsCovariance

/-!
# Connected response to an entire remote Wick perturbation

The estimate contains a term polynomial in the number of mass doublings
times the exponential distance penalty, and a term exponentially small
in that number times the partition cost of the interaction area.
-/
namespace FromAxioms.ShellEstimates
open Finset Real MeasureTheory ProbabilityTheory QuarticLattice
open StableTilt PolynomialComparison PowerClustering
open BulkCorrelations (Sample)
open UniformClustering (radius)
open WickTail (Local)
open NelsonStability (localGrid)
open GibbsCovariance (covar)
open ShellProbes (model avg Away massScale)
noncomputable section
variable {n : ℕ} {t L M R S : ℝ} {f w v : Site n → ℝ}

def Y (f : Site n → ℝ) (p : ℕ) (x : Space n) := X f x ^ p
def V {w : Site n → ℝ} (hw : ∀ i, 0 ≤ w i) := (localGrid 1 w hw).action

theorem stable (hw : ∀ i, 0 ≤ w i) : Stable (law n 1) (V hw) :=
  (localGrid 1 w hw).stable

theorem obs (h : 0 ≤ f) (p : ℕ) : Observable (law n 1) (Y f p) :=
  (power (model (le_refl (0:ℝ)) (w := (0 : Site n → ℝ)) (fun _ => le_rfl)) h p).poly.cone.obs

theorem identity (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (F : Space n → ℝ) :
    mean (law n 1) (V hw) F t = A (model ht hw) 0 F :=
  (LatticeSkeleton.original (model ht hw) F).symm

def B (M : ℝ) := M * (M+M)
def D (M : ℝ) (p : ℕ) := 2*(gauss (B M) (p*2) + gauss (B M) p ^ 2)
def K (M : ℝ) (k : ℕ) := B M + (3072*k + 1)

theorem posB (M : ℝ) : 0 ≤ B M := by unfold B; nlinarith [sq_nonneg M]
theorem posK (M : ℝ) (k : ℕ) : 0 ≤ K M k := add_nonneg (posB M) (by positivity)

theorem moment (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L)
    (h : Sample M f) (p : ℕ) :
    0 ≤ mean (law n 1) (V hw.nonneg) (Y f p) t ∧
      mean (law n 1) (V hw.nonneg) (Y f p) t ≤ gauss (B M) p := by
  rw [identity ht]
  exact ⟨PolynomialComparison.pos _ le_rfl (power _ h.pos p).poly,
    moments _ h.pos (ShellProbes.variance ht hs hw h) p le_rfl⟩

theorem cost (ht : 0 ≤ t) (hs : 2*t ≤ radius) (hw : Local w L)
    (h : Sample M f) (p : ℕ) :
    mean (law n 1) (V hw.nonneg)
      (fun x => GibbsCovariance.centered (law n 1) (V hw.nonneg) (Y f p) t x ^ 2)
      (2*t) ≤ D M p := by
  have a := moment ht (by linarith only [hs,ht]) hw h p
  apply GibbsCovariance.second (stable hw.nonneg) ht (obs h.pos p) a.1 a.2
  simp_rw [Y,← pow_mul]
  exact (moment (by positivity) hs hw h (p*2)).2

theorem correlation (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L)
    (h : Sample M f) (p k l : ℕ) (i : Site n) (hr : 1 ≤ R) (u : Away f i R) :
    |covar (law n 1) (V hw.nonneg) (Y f p) (Y (avg k i) l) t| ≤
      coeff (K M k) l p * (M * (110657 * exp (-R/16))) := by
  let P := model ht hw.nonneg
  have a := ShellProbes.pos k i
  have e : covar (law n 1) (V hw.nonneg) (Y f p) (Y (avg k i) l) t =
      corr P 0 f (avg k i) p l := by
    rw [GibbsCovariance.formula (stable hw.nonneg) ht (obs h.pos p) (obs a l)]
    simp_rw [identity ht]
    rfl
  rw [e,abs_of_nonneg (PowerClustering.positive P h.pos a _ _ le_rfl)]
  have b : form P f f ≤ K M k :=
    (ShellProbes.variance ht hs hw h).trans (le_add_of_nonneg_right (by positivity))
  have c : form P (avg k i) (avg k i) ≤ K M k :=
    (ShellProbes.average ht hs hw k i).trans (le_add_of_nonneg_left (posB _))
  exact (cluster P h.pos a b c p l le_rfl).trans
    (mul_le_mul_of_nonneg_left (ShellProbes.mixed ht hs hw h k i hr u)
      (coeff_pos (posK M k) l p))

def amplitude (M : ℝ) (p k : ℕ) :=
  (coeff (K M k) 4 p + 6*(3072*k)*coeff (K M k) 2 p) * (M*110657)

theorem amp_pos (h : 0 ≤ M) (p k : ℕ) : 0 ≤ amplitude M p k := by
  have := coeff_pos (posK M k) 4 p
  have := coeff_pos (posK M k) 2 p
  unfold amplitude
  positivity

def low (k : ℕ) (i : Site n) :=
  WickProjection.W (law n 1) (ResolventAverage.probe 1 (massScale k) i)

theorem vertex (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L)
    (h : Sample M f) (p k : ℕ) (i : Site n) (hr : 1 ≤ R) (u : Away f i R) :
    |covar (law n 1) (V hw.nonneg) (Y f p) (low k i) t| ≤
      amplitude M p k * exp (-R/16) := by
  let g := avg k i
  let c := Var[ResolventAverage.probe 1 (massScale k) i; law n 1]
  have b : 0 ≤ c := variance_nonneg _ _
  have e : low k i = fun x => GaussianVertex.wick c (X g x) := by
    ext x
    unfold low WickProjection.W
    rw [ResolventAverage.value]
    rfl
  have q : Observable (law n 1) (X g) := by
    have a : X g = Y g 1 := funext fun x => (pow_one _).symm
    rw [a]
    exact obs (ShellProbes.pos k i) 1
  rw [e,GibbsCovariance.wick (stable hw.nonneg) ht (obs h.pos p) q]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*c)]
  have z := h.nn
  have d : c ≤ 3072*k := ResolventAverage.variance le_rfl i k
  have a := correlation ht hs hw h p k 4 i hr u
  have y := correlation ht hs hw h p k 2 i hr u
  exact (add_le_add a (mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num))
    y (abs_nonneg _) (by positivity))).trans_eq (by unfold amplitude; ring)

end
end FromAxioms.ShellEstimates

namespace FromAxioms.ShellResponse
open Finset Real MeasureTheory ProbabilityTheory QuarticLattice
open StableTilt PolynomialComparison PowerClustering
open BulkCorrelations (Sample)
open UniformClustering (radius)
open WickTail (Local)
open NelsonStability (localGrid)
open GibbsCovariance (covar)
open ShellProbes (model avg Away massScale)
noncomputable section
variable {n : ℕ} {t L M R S : ℝ} {f w v : Site n → ℝ}
open ShellEstimates

def Far (f v : Site n → ℝ) (R : ℝ) := ∀ i, v i ≠ 0 → Away f i R

def loss (M t L S R : ℝ) (p k : ℕ) :=
  S * (amplitude M p k * exp (-R/16)) +
    √(D M p * exp (2*QuarticPressure.price*t*L) * (WickTail.rate S / 2^k))

theorem smooth (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L)
    (h : Sample M f) (p k : ℕ) (hv : Local v S) (hr : 1 ≤ R) (a : Far f v R) :
    |covar (law n 1) (V hw.nonneg) (Y f p) (fun x => ∑ i, v i * low k i x) t| ≤
      S * (amplitude M p k * exp (-R/16)) := by
  have u (i : Site n) : Observable (law n 1) (low k i) := WickProjection.obs _ _
  rw [GibbsCovariance.linear (stable _) ht (obs h.pos _) v u]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hv.area (mul_nonneg (amp_pos h.nn p k) (exp_pos _).le)))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  by_cases e : v i = 0
  · simp [e]
  rw [abs_mul,abs_of_nonneg (hv.nonneg i)]
  exact mul_le_mul_of_nonneg_left (vertex ht hs hw h p k i hr (a i e)) (hv.nonneg i)

theorem response (ht : 0 ≤ t) (hs : 2*t ≤ radius) (hw : Local w L)
    (h : Sample M f) (p k : ℕ) (hv : Local v S) (hr : 1 ≤ R) (a : Far f v R) :
    |covar (law n 1) (V hw.nonneg) (Y f p) (V hv.nonneg) t| ≤ loss M t L S R p k := by
  let G := fun x => ∑ i, v i * low k i x
  let c := covar (law n 1) (V hw.nonneg) (Y f p)
  have o : Observable (law n 1) G :=
    Observable.sum (F := fun i x => v i * low k i x)
      (fun i => (Observable.const _ _).mul (WickProjection.obs _ _))
  have z : TiltedProjection.discrepancy 1 k v = fun x => V hv.nonneg x - G x := by
    ext x
    simp only [TiltedProjection.discrepancy,WickProjection.diff,mul_sub,sum_sub_distrib]
    rfl
  have e : |c (TiltedProjection.discrepancy 1 k v) t| ≤
      √(D M p * exp (2*QuarticPressure.price*t*L) * (WickTail.rate S / 2^k)) :=
    TiltedProjection.estimate le_rfl ht hs hw hv k (GibbsCovariance.obs (obs h.pos p))
      (cost ht hs hw h p)
  unfold c at e
  rw [z,GibbsCovariance.sub (stable _) ht (obs h.pos p) (stable _).toObservable o] at e
  have y := smooth ht (by linarith only [hs,ht]) hw h p k hv hr a
  change |c (V hv.nonneg) t| ≤ _
  refine le_trans (b := |c G t| + |c (V hv.nonneg) t - c G t|) ?_ (add_le_add y e)
  exact (show |c (V hv.nonneg) t| = |c G t + (c (V hv.nonneg) t - c G t)| by
    rw [add_sub_cancel]).le.trans (abs_add_le _ _)

end
end FromAxioms.ShellResponse

/-!
# Varying the strength of a second interaction

The derivative differentiates the normalized Gibbs law, including
both terms of the covariance. Only nonnegative interpolation parameters
are used, even at the endpoint with the extra interaction absent.
-/
namespace FromAxioms.ShellPath
open Real MeasureTheory StableTilt Set
noncomputable section
variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {F U V : E → ℝ} {t s : ℝ}

def blend (U V : E → ℝ) (s : ℝ) (x : E) := U x + s * V x

omit [BorelSpace E] in
theorem stable (u : Stable μ U) (v : Stable μ V) (hs : 0 ≤ s) :
    Stable μ (blend U V s) := by
  obtain ⟨a,b,c⟩ := u.bound
  obtain ⟨d,e,f⟩ := v.bound
  refine ⟨u.toObservable.add ((Observable.const _ _).mul v.toObservable),
    a+s*d,by positivity,fun x => ?_⟩
  rw [neg_add,← mul_neg]
  exact add_le_add (c x) (mul_le_mul_of_nonneg_left (f x) hs)

theorem factor (u : Stable μ U) (ht : 0 ≤ t) :
    Observable μ (fun x => exp (-t * U x)) := by
  have c := u.cont
  have g : Continuous (fun x => exp (-t * U x)) := by fun_prop
  obtain ⟨a,b,f⟩ := u.bound
  refine ⟨g,fun _ _ => MemLp.of_bound g.aestronglyMeasurable (exp (t*a)) ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (f x) ht])

theorem rawSlope (u : Stable μ U) (v : Stable μ V) (a : Observable μ F)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => raw μ (blend U V z) F t)
      (-raw μ (blend U V s) (fun x => F x * V x) t * t) (Ici 0) s := by
  let g := fun x => exp (-t * U x)
  have e (H : E → ℝ) (z : ℝ) :
      raw μ (blend U V z) H t = raw μ V (fun x => H x * g x) (z*t) := by
    unfold raw g blend
    simp_rw [mul_assoc,← exp_add]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [show -t*(U x+z*V x) = -t*U x + -(z*t)*V x by ring])
  have p : HasDerivWithinAt (fun z => z*t) t (Ici 0) s := by
    simpa only [id_eq,one_mul] using (hasDerivWithinAt_id s (Ici (0:ℝ))).mul_const t
  have d := v.derivative (a.mul (factor u ht)) (mul_nonneg hs ht)
  simp_rw [e,mul_right_comm (F _) (V _)]
  exact d.comp s p (fun _ h => mul_nonneg h ht)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [MeasurableSpace B] [BorelSpace B] {ν : Measure B} [ProbabilityTheory.IsGaussian ν]
  {A C H : B → ℝ}

theorem slope (u : Stable ν A) (v : Stable ν C) (a : Observable ν H)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => mean ν (blend A C z) H t)
      (-GibbsCovariance.covar ν (blend A C s) H C t * t) (Ici 0) s := by
  have h := stable u v hs
  have p := (h.partition ht).ne'
  have d := (rawSlope u v a ht hs).div (rawSlope u v (Observable.const ν 1) ht hs) p
  rw [GibbsCovariance.formula h ht a v.toObservable]
  convert d using 1 <;> try rfl
  unfold mean
  simp only [one_mul]
  field_simp
  ring

theorem compare (u : Stable ν A) (v : Stable ν C) (a : Observable ν H)
    (ht : 0 ≤ t) {K : ℝ}
    (b : ∀ s ∈ Icc (0:ℝ) 1, |GibbsCovariance.covar ν (blend A C s) H C t| ≤ K) :
    |mean ν (fun x => A x + C x) H t - mean ν A H t| ≤ K * t := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (slope u v a ht hs.1).mono Icc_subset_Ici_self)
    (fun s hs => by
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_right (b s hs) ht)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [show blend A C 1 = fun x => A x + C x by ext; simp [blend],
    show blend A C 0 = A by ext; simp [blend],Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h

end
end FromAxioms.ShellPath

namespace FromAxioms.ShellResponse
open Finset Real MeasureTheory ProbabilityTheory QuarticLattice
open StableTilt PolynomialComparison PowerClustering
open BulkCorrelations (Sample)
open UniformClustering (radius)
open WickTail (Local)
open NelsonStability (localGrid)
open GibbsCovariance (covar)
open ShellProbes (model avg Away massScale)
noncomputable section
variable {n : ℕ} {t L M R S : ℝ} {f w v : Site n → ℝ}
open ShellEstimates

def value (t : ℝ) (hw : ∀ i, 0 ≤ w i) (f : Site n → ℝ) (p : ℕ) :=
  mean (law n 1) (V hw) (Y f p) t

theorem action (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) {s : ℝ}
    (ha : ∀ i, 0 ≤ w i + s*v i) :
    ShellPath.blend (V hw) (V hv) s = V (w := fun i => w i + s*v i) ha := by
  ext x
  let G := localGrid 1 w hw
  change (∑ i, w i * G.vertex i x) + s * (∑ i, v i * G.vertex i x) =
    ∑ i, (w i+s*v i)*G.vertex i x
  simp only [add_mul,mul_assoc,mul_sum,sum_add_distrib]

/-- The weights need not be indicators. The distance is measured from the
support of the observable to the support of the change in the interaction. -/
theorem change (ht : 0 ≤ t) (hs : 2*t ≤ radius) (hw : ∀ i, 0 ≤ w i) (hv : Local v S)
    (hb : Local (w+v) L) (h : Sample M f) (p k : ℕ) (hr : 1 ≤ R) (a : Far f v R) :
    |value t hb.nonneg f p - value t hw f p| ≤ loss M t L S R p k * t := by
  have e : V hb.nonneg = fun x => V hw x + V hv.nonneg x := by
    ext x
    let G := localGrid 1 w hw
    change (∑ i, (w i + v i) * G.vertex i x) =
      (∑ i, w i * G.vertex i x) + ∑ i, v i * G.vertex i x
    simp only [add_mul,sum_add_distrib]
  unfold value
  rw [e]
  apply ShellPath.compare (stable hw) (stable hv.nonneg) (obs h.pos p) ht
  intro s u
  have b (i) : w i + s*v i ≤ (w+v) i :=
    add_le_add_right (mul_le_of_le_one_left (hv.nonneg i) u.2) _
  have q : Local (fun i => w i + s*v i) L := ⟨
    fun i => add_nonneg (hw i) (mul_nonneg u.1 (hv.nonneg i)),
    fun i => (b i).trans (hb.cell i),(sum_le_sum (fun i _ => b i)).trans hb.area⟩
  rw [action hw hv.nonneg q.nonneg]
  exact response ht hs q h p k hv hr a

end
end FromAxioms.ShellResponse
