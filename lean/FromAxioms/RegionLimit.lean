import FromAxioms.ShellResponse
import FromAxioms.BulkDistribution

/-!
# Summing the distant interaction bounds over growing windows

At stage j the window area is bounded by a polynomial A(j). Take a
constant multiple of A(j) mass doublings. The Gaussian approximation
error then beats the exponential partition cost, while all the
coefficients in the remaining term grow at most polynomially.
-/
namespace FromAxioms.DecaySeries
open Real Filter Topology
open ShellEstimates PowerClustering
open ShellResponse (loss)
open QuarticPressure (price)
noncomputable section

inductive Poly : (ℕ → ℝ) → Prop where
  | const (c : ℝ) : Poly (fun _ => c)
  | var : Poly (fun j => j)
  | add {f g} : Poly f → Poly g → Poly (fun j => f j + g j)
  | mul {f g} : Poly f → Poly g → Poly (fun j => f j * g j)

namespace Poly
variable {f : ℕ → ℝ}

theorem pow (a : Poly f) (k : ℕ) : Poly (fun j => f j ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k h => simp only [pow_succ]; exact h.mul a

theorem weighted (a : Poly f) (g : ℕ → ℝ)
    (h : ∀ k : ℕ, Summable (fun j => g j * (j:ℝ)^k)) (k : ℕ) :
    Summable (fun j => f j * g j * (j:ℝ)^k) := by
  induction a generalizing g k with
  | const c => simpa only [mul_assoc] using (h k).mul_left c
  | var =>
    refine (h (k+1)).congr (fun j => ?_)
    rw [pow_succ]
    ring
  | add a b u v =>
    simpa only [add_mul] using (u g h k).add (v g h k)
  | @mul f z a b u v =>
    simpa only [mul_assoc] using u (fun j => z j * g j) (v g h) k

theorem decay (a : Poly f) : Summable (fun j => f j * exp (-(j:ℝ)/16)) := by
  have h (k : ℕ) : Summable (fun j : ℕ => exp (-(j:ℝ)/16) * (j:ℝ)^k) := by
    have p : ‖exp (-(1:ℝ)/16)‖ < 1 := by rw [norm_eq_abs,abs_exp,exp_lt_one_iff]; norm_num
    refine (summable_pow_mul_geometric_of_norm_lt_one k p).congr fun j => ?_
    rw [← exp_nat_mul,mul_comm,show j*(-(1:ℝ)/16) = -(j:ℝ)/16 by ring]
  simpa only [pow_zero,mul_one] using a.weighted _ h 0

theorem moments (a : Poly f) (k : ℕ) : Poly (fun j => gauss (f j) k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact const _
  | one => exact const _
  | more k h _ => simp only [gauss]; exact ((const _).mul h).mul a

theorem coefficients (a : Poly f) (l p : ℕ) : Poly (fun j => coeff (f j) l p) := by
  have b (r : ℕ) := (const (l:ℝ)).mul ((a.moments r).add (a.moments ((l-1)*2)))
  induction p using Nat.twoStepInduction with
  | zero => exact const _
  | one => exact b 0
  | more k h _ =>
    simp only [coeff]
    exact (((const _).mul h).mul a).add (b _)

end Poly

def area (j : ℕ) := 16 * (2*j+5)^4

theorem big (j : ℕ) : (j:ℝ) ≤ area j := by
  have e : 2*j+5 ≤ (2*j+5)^4 := Nat.le_self_pow (by decide) _
  exact_mod_cast (show j ≤ area j by unfold area; omega)

theorem growth : Poly (fun j => (area j:ℝ)) := by
  simp only [area,Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  exact (Poly.const _).mul ((((Poly.const _).mul Poly.var).add (.const _)).pow 4)

def scale (c j : ℕ) := c * area j

theorem amp (M : ℝ) (p c : ℕ) : Poly (fun j => amplitude M p (scale c j)) := by
  have a : Poly (fun j => (scale c j:ℝ)) := by
    simp only [scale,Nat.cast_mul]
    exact (Poly.const _).mul growth
  have b : Poly (fun j => K M (scale c j)) :=
    (Poly.const _).add (((Poly.const _).mul a).add (.const _))
  exact ((b.coefficients 4 p).add
    (((Poly.const _).mul ((Poly.const _).mul a)).mul (b.coefficients 2 p))).mul (.const _)

end
end FromAxioms.DecaySeries

namespace FromAxioms.DecaySeries
open Real Filter Topology ShellEstimates PowerClustering
open ShellResponse (loss)
open QuarticPressure (price)
noncomputable section

def envelope (M : ℝ) (p c j : ℕ) :=
  ((area j:ℝ) * amplitude M p (scale c j) +
    (D M p * WickTail.rate (area j) + 1)) * exp (-(j:ℝ)/16)

theorem summable (M : ℝ) (p c : ℕ) : Summable (envelope M p c) := by
  have u : Poly (fun j => WickTail.rate (area j)) :=
    ((Poly.const _).mul growth).mul (.const _)
  exact ((growth.mul (amp M p c)).add (((Poly.const _).mul u).add (.const _))).decay

theorem rate_pos (j : ℕ) : 0 ≤ WickTail.rate (area j) := by
  unfold WickTail.rate GreenScales.errorConstant GreenPowers.level
  positivity

theorem cost_pos (M : ℝ) (p : ℕ) : 0 ≤ D M p :=
  mul_nonneg (by norm_num) (add_nonneg (gpos (posB M) _) (sq_nonneg _))

theorem nonneg {M : ℝ} (h : 0 ≤ M) (p c j : ℕ) : 0 ≤ envelope M p c j := by
  have := amp_pos h p (scale c j)
  have := cost_pos M p
  have := rate_pos j
  unfold envelope
  positivity

theorem beats {t : ℝ} {c : ℕ} (b : 2*price*t+1 ≤ c * log 2) (j : ℕ) :
    exp (2*price*t*area j) / 2^scale c j ≤ exp (-(j:ℝ)/16)^2 := by
  have q := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) (area j))
  have e : (2:ℝ)^scale c j = exp ((scale c j:ℝ) * log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [e,← exp_sub,sq,← exp_add,exp_le_exp,scale,Nat.cast_mul]
  linarith only [q,big j,Nat.cast_nonneg (α := ℝ) j]

theorem major {t : ℝ} {c : ℕ} (b : 2*price*t+1 ≤ c * log 2) (M : ℝ) (p j : ℕ) :
    loss M t (area j) (area j) j p (scale c j) ≤ envelope M p c j := by
  unfold loss envelope
  rw [add_mul,mul_assoc (area j:ℝ)]
  apply add_le_add le_rfl
  let z := D M p * WickTail.rate (area j)
  have a : 0 ≤ z := mul_nonneg (cost_pos M p) (rate_pos j)
  have d : z ≤ (z+1)^2 := by linarith only [sq_nonneg z,a]
  refine sqrt_le_iff.mpr ⟨mul_nonneg (add_nonneg a zero_le_one) (exp_pos _).le,?_⟩
  rw [mul_pow]
  refine (le_of_eq ?_).trans (mul_le_mul d (beats b j) (by positivity) (sq_nonneg _))
  unfold z
  ring

theorem series (t : ℝ) : ∃ c : ℕ, ∀ (M : ℝ) (p j : ℕ),
    loss M t (area j) (area j) j p (scale c j) ≤ envelope M p c j := by
  obtain ⟨c,h⟩ := exists_nat_ge ((2*price*t+1)/log 2)
  exact ⟨c,major ((div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp h)⟩

theorem tail {a : ℕ → ℝ} (ha : Summable a) (p : ∀ i, 0 ≤ a i)
    {b : ℕ → ℝ} {i j : ℕ} (le : i ≤ j)
    (e : ∀ k, i ≤ k → |b (k+1) - b k| ≤ a k) :
    |b j - b i| ≤ ∑' k, a (k+i) := by
  have u := dist_le_Ico_sum_of_dist_le (f := b) (d := a) le (fun k _ => by
    rw [Real.dist_eq,abs_sub_comm]
    exact e _ k)
  rw [Real.dist_eq,abs_sub_comm] at u
  have v := (summable_nat_add_iff i).mpr ha
  refine u.trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_comm i] using
    v.sum_le_tsum (Finset.range (j-i)) (fun n _ => p (n+i))

end
end FromAxioms.DecaySeries

/-!
# Cutting off an arbitrary interaction by physical distance

The window is only a device for comparing two systems. The interaction
itself need not have a sharp boundary or any spatial symmetry.
-/
namespace FromAxioms.WindowGeometry
open Real QuarticLattice MassiveGreen Finset
open ScaledGreen (steps)
open BulkDistribution (coord weight wp)
open WickTail (Local)
open DecaySeries (area)
noncomputable section

variable {n : ℕ} {f w : Site n → ℝ}

def radius (i : Site n) := TorusDecay.dist 0 i

theorem axial (i : Axis n) : |coord i| = (steps i:ℝ) * spacing n := by
  have := spacing_pos n
  unfold coord steps
  split
  next h => rw [min_eq_left h,abs_of_nonneg (by positivity)]
  next h => rw [min_eq_right (le_of_not_ge h),neg_mul,abs_neg,abs_of_nonneg (by positivity)]

theorem radial (i : Site n) : radius i = |coord i.1| + |coord i.2| := by
  simp only [radius,TorusDecay.dist,ScaledGreen.time,Prod.fst_zero,Prod.snd_zero,
    Prod.fst_swap,sub_zero,axial]

structure Region (w : Site n → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  cell : ∀ i, w i ≤ spacing n^2

def inside (w : Site n → ℝ) (j : ℕ) (i : Site n) :=
  if radius i ≤ 2*j then w i else 0

def band (w : Site n → ℝ) (j : ℕ) := inside w (j+1) - inside w j

theorem split (w : Site n → ℝ) (j : ℕ) : inside w j + band w j = inside w (j+1) :=
  add_sub_cancel _ _

theorem part (hw : Region w) (j : ℕ) : Region (inside w j) := by
  constructor
  · intro i; unfold inside; split
    · exact hw.pos _
    · exact le_rfl
  intro i; unfold inside; split
  · exact hw.cell _
  · exact sq_nonneg _

theorem bound (hw : Region w) (j : ℕ) (i : Site n) :
    inside w (j+1) i ≤
      (spacing n * weight (coord i.1)) * (spacing n * weight (coord i.2)) *
        (2*(j:ℝ)+5)^4 := by
  have h := spacing_pos n
  have u := wp (coord i.1)
  have v := wp (coord i.2)
  unfold inside
  split
  next b =>
    rw [radial,Nat.cast_succ] at b
    have e : (1+|coord i.1|)^2 * (1+|coord i.2|)^2 ≤ (2*(j:ℝ)+5)^4 := by
      change _ ≤ (2*(j:ℝ)+5)^(2+2:ℕ)
      rw [pow_add]
      gcongr ?_ ^ 2 * ?_ ^ 2
      · linarith only [b,abs_nonneg (coord i.2)]
      · linarith only [b,abs_nonneg (coord i.1)]
    have a : 1 ≤ weight (coord i.1) * weight (coord i.2) * (2*(j:ℝ)+5)^4 := by
      rw [weight,weight,← mul_inv,le_inv_mul_iff₀ (by positivity),mul_one]
      exact e
    refine (hw.cell i).trans ((le_mul_of_one_le_right (sq_nonneg _) a).trans_eq ?_)
    ring
  positivity

theorem volume (hw : Region w) (j : ℕ) : Local (inside w (j+1)) (area j) := by
  refine ⟨(part hw _).pos,(part hw _).cell,?_⟩
  refine (sum_le_sum fun i _ => bound hw j i).trans ?_
  let g (i : Axis n) := spacing n * weight (coord i)
  rw [← sum_mul,Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,area,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have a : 0 ≤ ∑ i, g i := sum_nonneg fun _ _ => mul_nonneg (spacing_pos n).le (wp _).le
  rw [mul_sum]
  change (∑ i,g i)*(∑ i,g i) ≤ 16
  exact (mul_self_le_mul_self a (BulkDistribution.total n)).trans (by norm_num)

theorem vanishes (w : Site n → ℝ) (j : ℕ) (i : Site n) (h : radius i ≤ 2*j) :
    band w j i = 0 := by
  have e : radius i ≤ 2*((j+1:ℕ):ℝ) := by rw [Nat.cast_succ]; linarith only [h]
  rw [band,Pi.sub_apply,inside,if_pos e,inside,if_pos h,sub_self]

theorem localBand (hw : Region w) (j : ℕ) : Local (band w j) (area j) := by
  have a := volume hw j
  have q (i) : band w j i ≤ inside w (j+1) i :=
    sub_le_self _ ((part hw j).pos i)
  refine ⟨fun i => ?_,fun i => (q i).trans (a.cell i),
    (sum_le_sum fun i _ => q i).trans a.area⟩
  by_cases h : radius i ≤ 2*j
  · exact (vanishes w j i h).ge
  rw [band,Pi.sub_apply,show inside w j i = 0 from if_neg h,sub_zero]
  exact a.nonneg i

def Supported (f : Site n → ℝ) (r : ℝ) := ∀ i, f i ≠ 0 → radius i ≤ r

theorem far (w : Site n → ℝ) {r : ℝ} (h : Supported f r) {j : ℕ} (u : r ≤ j) :
    ShellResponse.Far f (band w j) j := by
  intro i a z b
  have d := lt_of_not_ge (fun q => a (vanishes w j i q))
  have e : radius i ≤ radius z + TorusDecay.dist i z := by
    rw [TorusDecay.symm i z]
    exact TorusDecay.tri _ _ _
  linarith only [e,d,h z b,u]

end
end FromAxioms.WindowGeometry

/-!
# Uniform independence from the interaction outside a large window

For each fixed moment order and bounded family of compactly supported
positive tests, a single finite agreement radius works for every torus,
every mesh, and every pair of admissible exterior interaction profiles.
-/
namespace FromAxioms.RegionLimit
open Real Filter Topology QuarticLattice
open ShellResponse (loss value)
open WindowGeometry DecaySeries
open BulkCorrelations (Sample)
noncomputable section

variable {n : ℕ} {f w v : Site n → ℝ} {t r M : ℝ}

theorem equal (t : ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (h : w = v) (f : Site n → ℝ) (p : ℕ) : value t hw f p = value t hv f p := by
  subst v; rfl

def cut (t : ℝ) (hw : Region w) (f : Site n → ℝ) (p j : ℕ) :=
  value t (part hw j).pos f p

theorem step (ht : 0 ≤ t) (hs : 2*t ≤ UniformClustering.radius)
    (hw : Region w) (h : Sample M f) (b : Supported f r) (p k : ℕ)
    {j : ℕ} (hj : 1 ≤ (j:ℝ)) (hr : r ≤ j) :
    |cut t hw f p (j+1) - cut t hw f p j| ≤
      loss M t (area j) (area j) j p k * t := by
  have a : WickTail.Local (inside w j + band w j) (area j) :=
    (WindowGeometry.split w j).symm ▸ volume hw j
  unfold cut
  rw [equal _ (part hw (j+1)).pos a.nonneg (WindowGeometry.split w j).symm]
  exact ShellResponse.change ht hs (part hw j).pos (localBand hw j) a h p k hj (far w b hr)

theorem full (hw : Region w) (t : ℝ) (f : Site n → ℝ) (p i : ℕ) :
    ∃ j ≥ i, cut t hw f p j = value t hw.pos f p := by
  obtain ⟨x,b⟩ := (Set.finite_range (radius (n := n))).bddAbove
  obtain ⟨a,u⟩ := exists_nat_ge x
  let j := max a i
  refine ⟨j,le_max_right _ _,equal t _ _ ?_ f p⟩
  have d : (a:ℝ) ≤ j := by exact_mod_cast le_max_left a i
  ext z
  have e := b (Set.mem_range_self z)
  exact if_pos (by linarith only [u,d,e,Nat.cast_nonneg (α := ℝ) j] : radius z ≤ 2*j)

theorem common (ht : 0 ≤ t) (hs : 2*t ≤ UniformClustering.radius)
    (M r : ℝ) (p : ℕ) (m : 0 ≤ M) :
    ∃ a : ℕ → ℝ, Summable a ∧ (∀ j, 0 ≤ a j) ∧
      ∀ {n : ℕ} {w f : Site n → ℝ} (hw : Region w), Sample M f → Supported f r →
      ∀ i : ℕ, 1 ≤ (i:ℝ) → r ≤ i →
        |value t hw.pos f p - cut t hw f p i| ≤ ∑' k, a (k+i) := by
  obtain ⟨c,d⟩ := series t
  let a := fun j => envelope M p c j * t
  have y : Summable a := (summable M p c).mul_right t
  have u (j : ℕ) : 0 ≤ a j := mul_nonneg (nonneg m p c j) ht
  refine ⟨a,y,u,?_⟩
  intro n w f hw h b i hi ri
  obtain ⟨j,l,e⟩ := full hw t f p i
  rw [← e]
  refine tail y u l (fun k ik => ?_)
  have z : (i:ℝ) ≤ k := by exact_mod_cast ik
  exact (step ht hs hw h b p (scale c k) (hi.trans z) (ri.trans z)).trans
    (mul_le_mul_of_nonneg_right (d M p k) ht)

/-- The radius can be chosen before the mesh or the exterior profile. -/
theorem uniform (ht : 0 ≤ t) (hs : 2*t ≤ UniformClustering.radius)
    (M r : ℝ) (p : ℕ) (m : 0 ≤ M) {ε : ℝ} (u : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ} {w v f : Site n → ℝ} (hw : Region w) (hv : Region v),
      Sample M f → Supported f r → (∀ z, radius z ≤ R → w z = v z) →
      |value t hw.pos f p - value t hv.pos f p| < ε := by
  obtain ⟨a,_,_,b⟩ := common ht hs M r p m
  have y : ∀ᶠ i : ℕ in atTop, ∑' k, a (k+i) < ε/2 :=
    (tendsto_sum_nat_add a).eventually (gt_mem_nhds (by linarith))
  obtain ⟨i,e,q,l⟩ := (y.and ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))))).exists
  refine ⟨2*i,by linarith only [l],?_⟩
  intro n w v f hw hv h k g
  have x : inside w i = inside v i := by
    ext z
    unfold inside
    split
    next j => exact g z j
    rfl
  have d := b hw h k i l q
  have j := b hv h k i l q
  have c : cut t hw f p i = cut t hv f p i := equal t _ _ x _ _
  rw [c] at d
  rw [abs_sub_comm] at j
  exact (abs_sub_le _ (cut t hv f p i) _).trans_lt (by linarith only [d,j,e])

end
end FromAxioms.RegionLimit
