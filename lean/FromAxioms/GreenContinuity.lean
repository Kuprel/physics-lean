import FromAxioms.FreeKernel

/-!
# Uniform translation continuity for the massive Green rows

Split off a heavy row whose square integral is small. The difference
of rows has finite Dirichlet energy uniformly in mesh and volume,
so translations are controlled in physical units.
-/
namespace FromAxioms.GreenContinuity
open BulkDistribution (Plane point coord)
open BulkTransport (index)
open GreenWaves (dx dy)
open Finset Real QuarticLattice MassiveGreen
noncomputable section
variable {n : ℕ} {m M : ℝ}

section
variable {D : Type} [PseudoMetricSpace D] {u : Site n → D} {L : ℝ}

theorem axis {e : Site n} (h : ∀ i, dist (u i) (u (i+e)) ≤ L) (i : Site n) (k : ℤ) :
    dist (u i) (u (i + k • e)) ≤ |(k:ℝ)| * L := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_smul,one_smul,← add_assoc,Int.cast_add,Int.cast_one,Int.cast_natCast,
      abs_of_nonneg (by positivity),add_mul _ _ L,one_mul]
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)] at ih
    exact (dist_triangle _ _ _).trans (add_le_add ih (h _))
  | pred k ih =>
    rw [sub_smul,one_smul,← add_sub_assoc,Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_natCast,
      ← neg_add',abs_neg,abs_of_nonneg (by positivity),add_mul _ _ L,one_mul]
    rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity)] at ih
    refine (dist_triangle _ _ _).trans (add_le_add ih ?_)
    rw [dist_comm]
    simpa only [sub_add_cancel] using h (i + (-(k:ℤ)) • e - e)

open scoped Fin.CommRing

theorem path (p : 0 ≤ L) (a : ∀ i, dist (u i) (u (i+dx n)) ≤ L)
    (b : ∀ i, dist (u i) (u (i+dy n)) ≤ L) (i j : Site n) :
    spacing n * dist (u i) (u j) ≤ 2 * ‖point i - point j‖ * L := by
  let k := index j.1 - index i.1
  let l := index j.2 - index i.2
  have e : i + k • dx n + l • dy n = j := by
    apply Prod.ext <;> simp [k,l,dx,dy,zsmul_eq_mul,BulkTransport.cast]
  have h := (dist_triangle _ _ _).trans
    (add_le_add (axis a i k) (axis b (i + k • dx n) l))
  rw [e,← add_mul] at h
  refine (mul_le_mul_of_nonneg_left h (spacing_pos n).le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p
  have d (x y : Axis n) :
      spacing n * |((index y - index x:ℤ):ℝ)| = |coord x - coord y| := by
    rw [abs_sub_comm (coord x),BulkTransport.location,BulkTransport.location,← sub_mul,
      abs_mul,abs_of_pos (spacing_pos n),Int.cast_sub,mul_comm]
  rw [mul_add,d,d,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

end

end
end FromAxioms.GreenContinuity

namespace FromAxioms.GreenContinuity
open BulkDistribution (Plane point coord)
open BulkTransport (index)
open GreenWaves (dx dy)
open Finset Real QuarticLattice MassiveGreen
noncomputable section
variable {n : ℕ} {m M : ℝ}

def low (m M : ℝ) (i : Site n) := green m i - green M i

def energy (f : Site n → ℝ) := ∑ e, diff f e ^ 2

theorem energy_le (p : 0 < m) (h : m ≤ M) (i : Site n) :
    energy (low m M i) ≤ low m M i i := by
  let f := low m M i
  have q := p.trans_le h
  have a := weak p i f
  have b := weak q i f
  have e : energy f = (∑ e, diff f e * diff (green m i) e) -
      (∑ e, diff f e * diff (green M i) e) := by
    rw [energy,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    simp only [f,low,diff,Pi.sub_apply]
    ring
  have r : (∑ j, f j * green m i j) - (∑ j, f j * green M i j) = ∑ j, f j ^ 2 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_sub,sq]
    rfl
  have t : ∑ j, f j * green M i j ≤ ∑ j, green m i j * green M i j := by
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (nonneg q i j)) (nonneg q i j)
  have d : f i = (M^2-m^2)*spacing n^2 * ∑ j, green m i j * green M i j :=
    GreenScales.difference p q i i
  have w := mul_le_mul_of_nonneg_left t
    (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p.le h 2)) (sq_nonneg (spacing n)))
  have v := mul_nonneg (sq_nonneg (m*spacing n))
    (sum_nonneg (s := univ) fun j _ => sq_nonneg (f j))
  rw [← r] at v
  change energy f ≤ f i
  linarith only [a,b,e,d,w,v]

theorem steps (f : Site n → ℝ) :
    (∑ i, (f (i+dx n) - f i)^2) + (∑ i, (f (i+dy n) - f i)^2) = energy f := by
  have e (i : Site n) :
      diff f (i,0) = f (i+dx n) - f i ∧ diff f (i,1) = f (i+dy n) - f i := by
    rcases i with ⟨a,b⟩
    simp [diff,nextSite,neighbor,dx,dy,Prod.mk_add_mk]
  conv_rhs => rw [energy,Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,(e i).1,(e i).2]

abbrev Row (n : ℕ) := EuclideanSpace ℝ (Site n)
def wave (m : ℝ) (i : Site n) : Row n := WithLp.toLp 2 (green m i)
def light (m M : ℝ) (i : Site n) : Row n := wave m i - wave M i

theorem increment (p : 0 < m) (h : m ≤ M) (i e : Site n) :
    dist (light m M i) (light m M (i+e)) ^ 2 =
      ∑ j, (low m M i (j+e) - low m M i j)^2 := by
  rw [PiLp.dist_sq_eq_of_L2,← Equiv.sum_comp (Equiv.addRight e)
    (fun j => dist ((light m M i) j) ((light m M (i+e)) j)^2)]
  apply sum_congr rfl
  intro j _
  rw [Real.dist_eq,sq_abs]
  change (low m M i (j+e) - low m M (i+e) (j+e))^2 = _
  simp only [low,Pi.sub_apply,FreeKernel.translate_green p,FreeKernel.translate_green (p.trans_le h)]

theorem regular (p : 1 ≤ m) (k : ℕ) (i j : Site n) :
    spacing n * dist (light m (2^k*m) i) (light m (2^k*m) j) ≤
      2 * ‖point i - point j‖ * √(3072*(k:ℝ)) := by
  have hp := zero_lt_one.trans_le p
  have h := WickTail.mass_le p k
  have b (x : Site n) := (energy_le hp h x).trans (GreenScales.diagonal p x k)
  refine path (sqrt_nonneg _) (fun x => ?_) (fun x => ?_) i j
  · apply le_sqrt_of_sq_le
    rw [increment hp h]
    refine le_trans ?_ (b x)
    rw [← steps]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_sqrt_of_sq_le
  rw [increment hp h]
  refine le_trans ?_ (b x)
  rw [← steps]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

end
end FromAxioms.GreenContinuity

namespace FromAxioms.GreenContinuity
open BulkDistribution (Plane point coord)
open BulkTransport (index)
open GreenWaves (dx dy)
open Finset Real QuarticLattice MassiveGreen
noncomputable section
variable {n : ℕ} {m M : ℝ}

open Filter Topology UniformGreen

theorem heavy (p : 1 ≤ M) (i : Site n) :
    M * (spacing n * ‖wave M i‖) ≤ 32 := by
  have b := bound (zero_lt_one.trans_le p) (fits p n) i 0
  norm_num [GreenPowers.level] at b
  rw [← mul_assoc]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
  norm_num
  exact b

theorem modulus (p : 1 ≤ m) (k : ℕ) (i j : Site n) :
    spacing n * dist (wave m i) (wave m j) ≤
      2 * ‖point i - point j‖ * √(3072*(k:ℝ)) + 64 / 2^k := by
  let M := 2^k * m
  have h : 1 ≤ M := p.trans (WickTail.mass_le p k)
  have b (x : Site n) : spacing n * ‖wave M x‖ ≤ 32 / 2^k := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) p)
      (mul_nonneg (spacing_pos n).le (norm_nonneg _))).trans (heavy h x)
  have e (x : Site n) : dist (wave m x) (light m M x) = ‖wave M x‖ := by
    rw [dist_eq_norm,light,sub_sub_cancel]
  have v := dist_triangle4 (wave m i) (light m M i) (light m M j) (wave m j)
  rw [e,dist_comm (light m M j),e] at v
  refine (mul_le_mul_of_nonneg_left v (spacing_pos n).le).trans ?_
  rw [mul_add,mul_add]
  have a := regular p k i j
  change spacing n * dist (light m M i) (light m M j) ≤ _ at a
  refine (add_le_add (add_le_add (b i) a) (b j)).trans_eq ?_
  ring

/-- A single physical distance works for every mesh, volume and mass at least one. -/
theorem uniform {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m : ℝ}, 1 ≤ m → ∀ i j : Site n,
      ‖point i - point j‖ ≤ δ → spacing n * dist (wave m i) (wave m j) ≤ ε := by
  have e : Tendsto (fun k : ℕ => (64:ℝ) / 2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨k,hk⟩ := (e.eventually (gt_mem_nhds (half_pos h))).exists
  let B := √(3072*(k:ℝ))
  have b : 0 ≤ B := sqrt_nonneg _
  refine ⟨(ε/2)/(2*B+1),by positivity,?_⟩
  intro n m p i j v
  rw [le_div_iff₀ (by positivity)] at v
  refine (modulus p k i j).trans ?_
  change 2 * ‖point i - point j‖ * B + 64 / 2^k ≤ ε
  linarith only [v,hk,norm_nonneg (point i - point j)]

end
end FromAxioms.GreenContinuity

namespace FromAxioms.GreenContinuity
open BulkDistribution (Plane point coord)
open BulkTransport (index)
open GreenWaves (dx dy)
open Finset Real QuarticLattice MassiveGreen
noncomputable section
variable {n : ℕ} {m M : ℝ}

open UniformGreen

def bound₃ := √(4 * GreenPowers.level 2 ^ 5)

theorem cubic (p : 1 ≤ m) {w : Site n → ℝ} (u : ∀ i, w i ≤ spacing n^2) (i j : Site n) :
    ∑ x, w x * (green m i x ^ 3 * |green m i x - green m j x|) ≤
      bound₃ * (spacing n * dist (wave m i) (wave m j)) := by
  have hp := zero_lt_one.trans_le p
  have a := spacing_pos n
  have b : spacing n^2 * (∑ x, (green m i x ^ 3)^2) ≤ 4 * GreenPowers.level 2 ^ 5 := by
    have h : spacing n^2 ≤ (m*spacing n)^2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ p)
    exact (mul_le_mul_of_nonneg_right h (sum_nonneg (fun _ _ => sq_nonneg _))).trans
      (bound hp (fits p n) i 2)
  have d : ∑ x, |green m i x - green m j x|^2 = dist (wave m i) (wave m j)^2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    simp only [Real.dist_eq]
    rfl
  have r := sqrt_le_sqrt b
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq a.le] at r
  calc
    _ ≤ ∑ x, spacing n^2 * (green m i x ^ 3 * |green m i x - green m j x|) := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_right (u x)
        (mul_nonneg (pow_nonneg (nonneg hp _ _) _) (abs_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      have c := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => green m i x ^ 3)
        (fun x => |green m i x - green m j x|)
      rw [d,Real.sqrt_sq dist_nonneg] at c
      refine (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right r (mul_nonneg a.le dist_nonneg))
      ring

theorem local_cubic {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m : ℝ}, 1 ≤ m → ∀ w : Site n → ℝ,
      (∀ x, w x ≤ spacing n^2) → ∀ i j, ‖point i - point j‖ ≤ δ →
        ∑ x, w x * (green m i x ^ 3 * |green m i x - green m j x|) ≤ ε := by
  have p : 0 < bound₃ := by have := GreenPowers.pos 2; unfold bound₃; positivity
  obtain ⟨δ,b,v⟩ := uniform (div_pos h p)
  refine ⟨δ,b,?_⟩
  intro n m a w u i j k
  refine (cubic a u i j).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ p).mp (v a i j k)

end
end FromAxioms.GreenContinuity
