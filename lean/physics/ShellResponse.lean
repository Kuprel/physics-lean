import math.ShellResponse
import physics.WickProjection

/-!
# Testing the interaction in a distant region

Work with arbitrary nonnegative quartic weights bounded by the cell
area. The smoothed vertex can be located anywhere. Its variance costs
only the number of mass doublings and its decay estimate is independent
of that number.
-/
namespace Theory.ShellProbes
open Finset Real QuarticLattice MassiveGreen
open StableTilt QuadraticTilt PolynomialComparison
open BulkCorrelations (Sample)
open LatticeGriffiths (two)
open NelsonStability (localGrid)
open WickTail (Local)
open UniformClustering (radius)
noncomputable section

variable {n : ℕ} {t L M R : ℝ} {f w : Site n → ℝ}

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
end Theory.ShellProbes

/-!
# Connected response to an entire remote Wick perturbation

The estimate contains a term polynomial in the number of mass doublings
times the exponential distance penalty, and a term exponentially small
in that number times the partition cost of the interaction area.
-/
namespace Theory.ShellEstimates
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
end Theory.ShellEstimates

namespace Theory.ShellResponse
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
end Theory.ShellResponse

namespace Theory.ShellResponse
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
end Theory.ShellResponse
