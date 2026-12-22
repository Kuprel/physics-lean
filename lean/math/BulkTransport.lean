import math.BulkDistribution
import math.TransferDecay

/-!
# Agreement of continuum observables under lattice transport

Uniformly small changes to the sampled densities give null vectors
for the ordinary state. The argument permits a bounded total variation
of the error, so tests need no fixed support or sign.
-/
namespace Theory.BulkTransport
open QuarticLattice MassiveGreen Finset Filter Topology BulkState BulkDistribution
open StableTilt QuarticGibbs BulkSymmetry
open SmearFourth (E)
open PolynomialComparison (X)
open PositiveSmear (D)
noncomputable section
variable {n : ℕ} {t : ℝ}

variable {M δ : ℝ}

open scoped Fin.CommRing

def index (i : Axis n) : ℤ :=
  if i.val ≤ (n+1)*(n+1)-i.val then i.val else (i.val:ℤ)-(((n+1)*(n+1):ℕ):ℤ)

theorem location (i : Axis n) : coord i = (index i:ℝ)*spacing n := by
  unfold coord index
  split
  · simp
  rw [Nat.cast_sub i.isLt.le,neg_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem cast (i : Axis n) : (index i : Axis n) = i := by
  have e : (i.val:Axis n) = i := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt]
  have z : (((n+1)*(n+1):ℕ) : Axis n) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_self]; rfl
  unfold index
  split <;> simp only [Int.cast_sub,Int.cast_natCast,e,z,sub_zero]

theorem interior (k : ℤ) (p : 2 * |(k:ℝ)*spacing n| < ((n:ℝ)+1)) :
    index (k:Axis n) = k := by
  let m := (n+1)*(n+1)
  have h : 2*|k| < (m:ℤ) := by
    have a : 2*|(k:ℝ)| < (m:ℝ) := by
      rw [abs_mul,abs_of_pos (spacing_pos n),← mul_assoc,spacing,
        ← div_eq_mul_inv,div_lt_iff₀ (by positivity)] at p
      simpa only [m,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using p
    exact_mod_cast a
  change (if (k:Fin m).val ≤ m - (k:Fin m).val then ((k:Fin m).val:ℤ)
    else ((k:Fin m).val:ℤ)-(m:ℤ)) = k
  rw [Fin.val_intCast]
  rcases le_or_gt 0 k with q|q
  · rw [abs_of_nonneg q] at h
    rw [Int.emod_eq_of_lt q (by omega)]
    split <;> omega
  rw [abs_of_neg q] at h
  have b : k % (m:ℤ) = k + (m:ℤ) := by
    calc
      _ = (k+(m:ℤ)) % (m:ℤ) := by rw [Int.add_emod k,Int.emod_self,add_zero,Int.emod_emod]
      _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
  rw [b]
  split <;> omega

theorem add_axis (i j : Axis n) (p : 2*|coord i+coord j| < (n:ℝ)+1) :
    coord (i+j) = coord i + coord j := by
  rw [location,location,← add_mul,← Int.cast_add] at p
  have a := interior (index i + index j) p
  rw [Int.cast_add,cast,cast] at a
  rw [location,location,location,a,Int.cast_add,add_mul]

theorem local_add (i j : Site n) (p : 2*‖point i+point j‖ < (n:ℝ)+1) :
    point (i+j) = point i + point j := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at p
  apply Prod.ext
  · apply add_axis
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) p
  apply add_axis
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) p

def round (a : ℝ) (n : ℕ) : Axis n := (⌊a*((n:ℝ)+1)⌋ : ℤ)

theorem approx (a : ℝ) :
    Tendsto (fun n => coord (round a n)) QuarticTori.sizes (𝓝 a) := by
  let k (n : ℕ) := ⌊a*((n:ℝ)+1)⌋
  let x (n : ℕ) := (k n:ℝ)*spacing n
  have v : Tendsto x QuarticTori.sizes (𝓝 a) := by
    have q := QuarticTori.joint.1.const_sub a
    rw [sub_zero] at q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le q tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have c : a*((n:ℝ)+1) < (k n:ℝ)+1 := Int.lt_floor_add_one _
      unfold x spacing
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
      linarith only [c]
    unfold x spacing
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  apply v.congr'
  filter_upwards [v.abs.eventually (gt_mem_nhds (lt_add_one |a|)),
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(|a|+1)))).filter_mono
      QuarticTori.large] with n hn a'
  have p : 2*|x n| < (n:ℝ)+1 := by linarith only [hn,a']
  rw [location,show round a n = (k n : Axis n) from rfl,interior (k n) p]

theorem sub_axis (i j : Axis n) (p : 2*|coord i-coord j| < (n:ℝ)+1) :
    coord (i-j) = coord i - coord j := by
  rw [location,location,← sub_mul,← Int.cast_sub] at p
  have a := interior (index i - index j) p
  rw [Int.cast_sub,cast,cast] at a
  rw [location,location,location,a,Int.cast_sub,sub_mul]

theorem local_sub (i j : Site n) (p : 2*‖point i-point j‖ < (n:ℝ)+1) :
    point (i-j) = point i - point j := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at p
  apply Prod.ext
  · apply sub_axis
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) p
  apply sub_axis
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) p

theorem far (f : Test) {ε : ℝ} (p : 0 < ε) :
    ∃ R : ℝ, ∀ x, R < ‖x‖ → |f x| ≤ ε := by
  obtain ⟨K,k,q⟩ := Filter.mem_cocompact.mp
    (f.tendsto_cocompact.eventually (Metric.closedBall_mem_nhds _ p))
  obtain ⟨R,r⟩ := k.isBounded.subset_closedBall 0
  refine ⟨R,fun x h => ?_⟩
  have v : x ∉ K := by
    intro u
    have := r u
    rw [Metric.mem_closedBall,dist_zero_right] at this
    exact h.not_ge this
  have a : f x ∈ Metric.closedBall (0:ℝ) ε := q v
  rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at a

def shift (a : Plane) (n : ℕ) : Site n := (round a.1 n,round a.2 n)

theorem precise (a : Plane) :
    Tendsto (fun n => point (shift a n)) QuarticTori.sizes (𝓝 a) :=
  (approx a.1).prodMk_nhds (approx a.2)

def translate (a : Plane) (f : Test) : Test := f.compSubConstCLM ℝ a

theorem uniform {v : ∀ n, Site n} {a : Plane}
    (p : Tendsto (fun n => point (v n)) QuarticTori.sizes (𝓝 a))
    (f : Test) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in QuarticTori.sizes, ∀ i : Site n,
      |f (point i) - translate a f (point (i+v n))| ≤ ε := by
  obtain ⟨R,r⟩ := far f (half_pos hε)
  obtain ⟨S,s⟩ := far (translate a f) (half_pos hε)
  have k := f.continuous.uniformContinuous_of_tendsto_cocompact f.tendsto_cocompact
  obtain ⟨δ,hδ,d⟩ := Metric.uniformContinuous_iff.mp k ε hε
  let B := 2*(max R S + (‖a‖+1))
  filter_upwards [p.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖)),
    Metric.tendsto_nhds.mp p δ hδ,
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).filter_mono
      QuarticTori.large] with n b c u
  intro i
  have near (e : point (i+v n) = point i + point (v n)) :
      |f (point i) - translate a f (point (i+v n))| ≤ ε := by
    change |f (point i) - f (point (i+v n)-a)| ≤ ε
    rw [e,add_sub_assoc,← Real.dist_eq]
    apply le_of_lt
    apply d
    rw [dist_eq_norm,show point i - (point i + (point (v n)-a)) = -(point (v n)-a) by abel,
      norm_neg,← dist_eq_norm]
    exact c
  rcases le_or_gt ‖point i‖ R with z|z
  · apply near
    apply local_add
    unfold B at u
    linarith only [norm_add_le (point i) (point (v n)),z,u,b,le_max_left R S]
  rcases le_or_gt ‖point (i+v n)‖ S with w|w
  · apply near
    have y := local_sub (i+v n) (v n) (by
      unfold B at u
      linarith only [norm_sub_le (point (i+v n)) (point (v n)),w,u,b,le_max_right R S])
    rw [add_sub_cancel_right] at y
    exact (eq_sub_iff_add_eq.mp y).symm
  exact (abs_sub _ _).trans ((add_le_add (r _ z) (s _ w)).trans_eq (add_halves ε))

end
end Theory.BulkTransport
