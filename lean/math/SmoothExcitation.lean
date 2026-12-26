import math.BulkPackets

/-!
# A smooth non-Gaussian probe in the excited sector

Translate the compact bump into the future. It is strictly positive
on a narrow time strip. Comparison with the explicit strip estimate
gives a positive Hilbert norm for the very same test that has a
strictly negative connected fourth moment.
-/
namespace Theory.SmoothExcitation
open QuarticLattice MassiveGreen Finset Filter BulkState BulkDistribution
open BulkSymmetry ForwardShift PositiveTime BulkPackets
open SmoothProbe (bump)

open PolynomialComparison (X)
open scoped Fin.CommRing InnerProductSpace
noncomputable section
variable {n : ℕ} {t : ℝ}

def source := BulkTransport.translate (1,0) probe

theorem profile (z : Plane) : source z = bump (z.1-3/2) * bump (z.2-1/2) := by
  change bump ((z.1-1)-1/2) * bump ((z.2-0)-1/2) = _
  rw [sub_zero,show z.1-1-1/2 = z.1-3/2 by ring]

theorem slab : Slab source := by
  refine ⟨3,fun z h => ?_⟩
  have k : |z.1-3/2| < 3/2 := by
    by_contra! p
    exact h (by rw [profile,bump.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact p),zero_mul])
  norm_num
  obtain ⟨a,b⟩ := abs_lt.mp k
  constructor <;> linarith only [a,b]

theorem floor : ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 1/10000 ≤ u → u ≤ 1 → c ≤ bump (u-3/2) := by
  have h : Continuous (fun u : ℝ => bump (u-3/2)) := bump.continuous.comp (by fun_prop)
  obtain ⟨u,⟨a,b⟩,m⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1/10000:ℝ) ≤ 1)) h.continuousOn
  refine ⟨_,bump.pos_of_mem_ball (x := u-3/2) ?_,fun v p q => m ⟨p,q⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  change |u-3/2| < 3/2
  exact abs_lt.mpr ⟨by linarith only [a],by linarith only [b]⟩

theorem support (hn : 10000 ≤ n) (a : ThinBand.Strip n) :
    let j := (tick ThinBand.width).p n (ThinBand.emb n a)
    1/10000 ≤ coord j.1 ∧ coord j.1 ≤ 1 ∧ 0 ≤ coord j.2 ∧ coord j.2 ≤ 1 := by
  intro j
  have u := ThinBand.small n
  have h : 4*(n+1) ≤ (n+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  have p : (ThinBand.emb n a).1.val < ThinBand.width n := a.1.isLt
  have q : j.1.val = (ThinBand.emb n a).1.val + ThinBand.width n :=
    ForwardShift.time ThinBand.width (ThinBand.emb n a) (by omega)
  have r : j.2.val < n+1 := by
    change ((ThinBand.emb n a).2 + 0).val < _
    rw [add_zero]
    exact a.2.isLt
  rw [coord,coord,ite_eq_left (by omega),ite_eq_left (by omega)]
  have sp := (spacing_pos n).le
  have v : (j.1.val:ℝ) ≤ 2*(ThinBand.width n:ℝ) := by exact_mod_cast (show
    j.1.val ≤ 2*ThinBand.width n by omega)
  have w : (j.2.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast r.le
  refine ⟨(ThinBand.lower n).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show ThinBand.width n ≤ j.1.val by omega)) sp),?_,mul_nonneg (Nat.cast_nonneg _) sp,?_⟩
  · have b := ThinBand.upper hn
    unfold ThinBand.size at b
    linarith only [b,mul_le_mul_of_nonneg_right v sp]
  exact (mul_le_mul_of_nonneg_right w sp).trans_eq (mul_inv_cancel₀ (by positivity))

def strip (n : ℕ) (j : Site n) := ThinBand.f n (((tick ThinBand.width).p n).symm j)

theorem dominates : ∃ c : ℝ, 0 < c ∧ ∀ n, 10000 ≤ n → ∀ j : Site n,
    c*strip n j ≤ coeff source j := by
  obtain ⟨c,hc,m⟩ := floor
  refine ⟨c,hc,fun n hn j => ?_⟩
  obtain ⟨i,rfl⟩ := ((tick ThinBand.width).p n).surjective j
  rw [strip,Equiv.symm_apply_apply,ThinBand.f,coeff,profile]
  split
  next h =>
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    obtain ⟨u,v,w,z⟩ := support hn a
    let j := (tick ThinBand.width).p n (ThinBand.emb n a)
    have h2 : |(point j).2-1/2| ≤ 1/2 := by
      change |coord j.2-1/2| ≤ 1/2
      rw [abs_le]; unfold j
      constructor <;> linarith only [w,z]
    rw [SmoothProbe.full _ h2,mul_one,mul_comm c]
    exact mul_le_mul_of_nonneg_left (m _ u v) (sq_nonneg _)
  rw [mul_zero]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg bump.nonneg bump.nonneg)

end
end Theory.SmoothExcitation
