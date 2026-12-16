import FromAxioms.ScreenIndex

/-!
# Endpoint variation and the two local null alternatives

For a family of affinely parametrized geodesic segments with common
endpoint, differentiate squared speed along the family and the inner
product of the velocity and variation field along the central segment.
Metric compatibility and zero torsion give the boundary formula.

In a null frame write the initial velocity as a k + b l + w with
k·l = -1. At the source, stationarity along both screen directions
forces w = 0. At a corner, a one-sided minimum forces b = 0.
-/
namespace FromAxioms.NullVariation
open Set Filter Topology HorizonCuts
noncomputable section

structure Family (energy : ℝ → ℝ) (s initial : ℝ) where
  Vec : Type
  zero : Vec
  g : ℝ → Vec → Vec → ℝ
  symmetric : ∀ t u v, g t u v = g t v u
  pair_zero : ∀ t u, g t zero u = 0
  T : ℝ → Vec
  Y : ℝ → Vec
  DtT : ℝ → Vec
  DtY : ℝ → Vec
  DsT : ℝ → Vec
  affine : ∀ t ∈ Icc (0:ℝ) 1, DtT t = zero
  torsion : ∀ t ∈ Icc (0:ℝ) 1, DtY t = DsT t
  metric_t : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => g r (Y r) (T r))
    (g t (DtY t) (T t) + g t (Y t) (DtT t)) t
  metric_s : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt energy
    (g t (DsT t) (T t) + g t (T t) (DsT t)) s
  start : g 0 (Y 0) (T 0) = initial
  fixed : Y 1 = zero

variable {energy : ℝ → ℝ} {s initial : ℝ}

theorem Family.first (V : Family energy s initial) :
    HasDerivAt energy (-2*initial) s := by
  let B := fun t => V.g t (V.Y t) (V.T t)
  have db (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt B (deriv energy s / 2) t := by
    have e := V.metric_t t ht
    rw [V.affine t ht,V.symmetric _ (V.Y t),V.pair_zero,add_zero,V.torsion t ht] at e
    have d := (V.metric_s t ht).deriv
    rw [V.symmetric _ (V.T t)] at d
    rw [d,add_self_div_two]
    exact e
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => B u - u*(deriv energy s/2)) 0 t := by
    simpa only [one_mul,sub_self] using!
      (db t ht).sub ((hasDerivAt_id' t).mul_const (deriv energy s/2))
  have e := constant_of_has_deriv_right_zero
    (fun _ ht => (h _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (h _ (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [B,V.fixed,V.pair_zero,V.start,one_mul,zero_mul,sub_zero] at e
  rw [show -2*initial = deriv energy s by linarith]
  exact (V.metric_s 0 (left_mem_Icc.mpr zero_le_one)).differentiableAt.hasDerivAt

theorem Family.stationary (V : Family energy s initial)
    (h : ∀ᶠ u in 𝓝 s, energy s ≤ energy u) : initial = 0 := by
  have hm : IsLocalMin energy s := h
  linarith [hm.hasDerivAt_eq_zero V.first]

theorem Family.one_sided (V : Family energy s initial)
    (h : ∀ᶠ u in 𝓝[<] s, energy s ≤ energy u) : 0 ≤ initial := by
  have he : Tendsto (fun t : ℝ => s+t) (𝓝[<] 0) (𝓝[<] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun t : ℝ => s+t) := by fun_prop
      simpa only [add_zero] using hc.continuousWithinAt (x:=(0:ℝ)) (s:=Iio 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_lt_of_neg_right s (show t < 0 from ht)
  have e : -2*initial ≤ 0 := by
    apply le_of_tendsto V.first.tendsto_slope_zero_left
    filter_upwards [he.eventually h,self_mem_nhdsWithin] with t ht ht'
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt ht')) (sub_nonneg.mpr ht)
  linarith

structure Direction where
  a : ℝ
  b : ℝ
  w : Transverse

namespace Direction
def normSq (v : Direction) := v.w ⬝ᵥ v.w - 2*v.a*v.b

theorem axes (v : Direction) (hf : 0 < v.a + v.b) (hn : v.normSq = 0) (hw : v.w = 0) :
    (0 < v.a ∧ v.b = 0) ∨ (0 < v.b ∧ v.a = 0) := by
  have he : v.a*v.b = 0 := by simpa [normSq,hw,mul_assoc] using hn
  rcases mul_eq_zero.mp he with ha|hb
  · exact Or.inr ⟨by linarith,ha⟩
  exact Or.inl ⟨by linarith,hb⟩

theorem aligned (v : Direction) (hf : 0 < v.a + v.b) (hn : v.normSq = 0)
    (hb : 0 ≤ -v.b) : 0 < v.a ∧ v.b = 0 ∧ v.w = 0 := by
  have hp : 0 ≤ v.w ⬝ᵥ v.w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ha : 0 < v.a := by linarith
  unfold normSq at hn
  have he : v.b = 0 := by nlinarith
  exact ⟨ha,he,dotProduct_self_eq_zero.mp (by simpa [he] using hn)⟩
end Direction
end
end FromAxioms.NullVariation
