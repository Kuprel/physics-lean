import FromAxioms.TreeConvolution

/-!
# Exponential clustering at a cutoff-independent positive coupling

The cubic moment in the field equation is the sum of three contractions
minus the connected deficit. Wick subtraction leaves only a *difference*
of diagonal covariances, which is controlled together with all other
matrix entries by continuity from zero coupling.
-/
namespace FromAxioms.UniformClustering
open Real QuarticLattice MassiveGreen TorusDecay Finset StableTilt Matrix
open TwoPointComparison TreeConvolution LatticeSkeleton
open LatticeGriffiths (two)
noncomputable section
variable {n : ℕ} {m t : ℝ} {w : Site n → ℝ}

def remainder (m t : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :=
  triple m t w hw i j - 3*green m i i*two m t w hw i j

theorem resolvent (hm : 0 < m) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :
    two m t w hw i j - green m i j =
      -(4*t) * ∑ k, w k * (green m i k * remainder m t w hw k j) := by
  have a : green m i ᵥ* precision n m = Pi.single i 1 := by
    have e : green m i = (precision n m)⁻¹.row i := by
      funext k; exact GreenScales.symmetric hm k i
    rw [e,← single_one_vecMul,vecMul_vecMul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (QuarticLattice.positive n hm).det_pos.ne'),
      vecMul_one]
  have h := equation hm ht hw j (green m i)
  rw [a] at h
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at h
  rw [h,sub_right_comm,sub_self,zero_sub,neg_mul,neg_inj,mul_comm 4 t,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold remainder
  ring

theorem split (m t : ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :
    remainder m t w hw i j =
      3 * (two m t w hw i i - green m i i) * two m t w hw i j -
        deficit m t w hw i i i j := by
  have e : four m t w hw i i i j = triple m t w hw i j := by
    have p (x : Space n) : SecondGriffiths.pair i i x * SecondGriffiths.pair i j x =
        (x i)^3*x j := by unfold SecondGriffiths.pair; ring
    simp_rw [four,p,triple]
  simp only [remainder,deficit,e,exchange m t hw j i]
  ring

theorem error (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (h : Trial m (two m t w hw))
    {A : ℝ} (ha : 0 ≤ A) (b : ∀ i, |two m t w hw i i - green m i i| ≤ A) (i j : Site n) :
    W i j * |two m t w hw i j - green m i j| ≤ 4*t*(3*A*(3*B)+24*t*(73*B)*B) := by
  have hp := zero_lt_one.trans_le hm
  let D := two m t w hw
  let R := remainder m t w hw
  let L := 24*t*(73*B)
  have p (z) : W z j * |R z j| ≤ 3*A*(W z j*D z j) + L := by
    unfold R
    rw [split]
    have v := tree hm ht hw hu h z j
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (show 0 ≤ W z j from (exp_pos _).le)).trans ?_
    rw [mul_add,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),
      abs_of_nonneg (LatticeGriffiths.positive hp ht hw z j)]
    apply add_le_add _ v
    rw [← mul_assoc, mul_comm (W _ _) (3*_ ), mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b z) (by norm_num))
      (mul_nonneg (exp_pos _).le (LatticeGriffiths.positive hp ht hw z j))
  have l := TreeConvolution.linear hm hw hu h i j
  have q := TreeConvolution.row hm hw hu i
  have r : 0 ≤ L := by have := bpos; unfold L; positivity
  rw [resolvent hp ht hw,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4*t),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (show 0 ≤ W i j from
    (exp_pos _).le)).trans ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left l (show 0 ≤ 3*A by positivity))
    (mul_le_mul_of_nonneg_left q r))
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have c := nonneg hp i z
  rw [abs_mul,abs_of_nonneg (hw z),abs_mul,abs_of_nonneg c]
  refine (mul_le_mul_of_nonneg_right (triangle i z j)
    (mul_nonneg (hw z) (mul_nonneg c (abs_nonneg _)))).trans ?_
  have u := mul_le_mul_of_nonneg_left (p z)
    (mul_nonneg (hw z) (mul_nonneg (show 0 ≤ W i z from (exp_pos _).le) c))
  unfold D R at u
  linarith only [u]

theorem continuation {I : Type} [Fintype I] [Nonempty I]
    (f : I → ℝ → ℝ) (ht : 0 ≤ t) (c : ∀ i, ContinuousOn (f i) (Set.Ici 0))
    (z : ∀ i, f i 0 = 0)
    (step : ∀ s ∈ Set.Icc 0 t, (∀ i, f i s ≤ 1) → ∀ i, f i s < 1) :
    ∀ i, f i t ≤ 1 := by
  let g (s : ℝ) := univ.sup' univ_nonempty (fun i => f i s)
  have k : ContinuousOn g (Set.Icc 0 t) :=
    ContinuousOn.finset_sup'_apply (f := f) univ_nonempty
      (fun i _ => (c i).mono Set.Icc_subset_Ici_self)
  have h : g 0 ≤ 1 := sup'_le _ _ (fun i _ => (z i).le.trans zero_le_one)
  intro i
  by_contra! bad
  have w : 1 ≤ g t := bad.le.trans (le_sup' (fun i => f i t) (mem_univ i))
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc ht k (show 1 ∈ Set.Icc (g 0) (g t) from ⟨h,w⟩)
  have p := step s hs (fun j => (le_sup' (fun i => f i s) (mem_univ j)).trans_eq e)
  exact (sup'_lt_iff _).mpr (fun j _ => p j) |>.ne e

def rate := 4*(3*(3*B)+24*(73*B)*B)
def radius := 1/(1+rate)

theorem rate_pos : 0 < rate := by have := bpos; unfold rate; positivity
theorem radius_pos : 0 < radius := by have := rate_pos; unfold radius; positivity

theorem small (ht : 0 ≤ t) (hs : t ≤ radius) : t ≤ 1 ∧ t*rate < 1 := by
  have k := rate_pos
  have e := (le_div_iff₀ (by linarith only [k] : 0 < 1+rate)).mp hs
  have u := mul_nonneg ht k.le
  constructor
  · linarith only [e,u]
  rcases ht.eq_or_lt with h|h
  · rw [← h,zero_mul]; norm_num
  linarith only [e,h]

theorem diag {D : Site n → Site n → ℝ} (h : Trial m D) (i : Site n) :
    |D i i - green m i i| ≤ 1 := by simpa only [W,TorusDecay.self,zero_div,exp_zero,one_mul] using h i i

theorem first (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (h : Trial m (two m t w hw)) (i j : Site n) :
    W i j * |two m t w hw i j - green m i j| ≤ t*rate := by
  have p := bpos
  refine (error hm ht hw hu h zero_le_one (diag h) i j).trans ?_
  unfold rate
  have q := mul_le_mul_of_nonneg_right (small ht hs).1 (by positivity : 0 ≤ t*B^2)
  linarith only [q]

theorem trial (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) : Trial m (two m t w hw) := by
  let f (x : Site n × Site n) (s : ℝ) := W x.1 x.2 * |two m s w hw x.1 x.2 - green m x.1 x.2|
  have c (x) : ContinuousOn (f x) (Set.Ici 0) := by
    have k : ContinuousOn (fun s => two m s w hw x.1 x.2) (Set.Ici 0) :=
      fun s hp => ((NelsonStability.localGrid m w hw).stable.response
        (SecondGriffiths.obs m x.1 x.2) hp).continuousWithinAt
    exact continuousOn_const.mul (k.sub continuousOn_const).abs
  have z (x) : f x 0 = 0 := by
    unfold f
    rw [resolvent (zero_lt_one.trans_le hm) le_rfl hw]
    simp
  suffices ∀ x, f x t ≤ 1 from fun i j => this (i,j)
  apply continuation f ht c z
  intro s p h x
  have l := p.2.trans hs
  exact (first hm p.1 l hw hu (fun i j => h (i,j)) x.1 x.2).trans_lt (small p.1 l).2

def correction := 4*(3*rate*(3*B)+24*(73*B)*B)

/-- Even the diagonal covariance differs from its free value by O(t²),
uniformly in both cutoffs. -/
theorem quadratic (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (i j : Site n) :
    |two m t w hw i j - green m i j| ≤ correction*t^2*exp (-TorusDecay.dist i j/16) := by
  have h := trial hm ht hs hw hu
  have e (z) : |two m t w hw z z - green m z z| ≤ t*rate := by
    simpa only [W,TorusDecay.self,zero_div,exp_zero,one_mul] using first hm ht hs hw hu h z z
  have k := error hm ht hw hu h (mul_nonneg ht rate_pos.le) e i j
  apply le_of_mul_le_mul_left _ (show 0 < W i j from exp_pos _)
  change _ ≤ W i j * (correction*t^2*u i j)
  rw [mul_left_comm,TorusDecay.mul,mul_one]
  refine k.trans_eq ?_
  unfold correction
  ring

/-- For any region, including the full torus, at a single fixed coupling.
Distance is the periodic Manhattan distance in physical units. -/
theorem uniform (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (i j : Site n) (h : 1 ≤ TorusDecay.dist i j) :
    0 ≤ two m t w hw i j ∧
    two m t w hw i j ≤ 110657 * exp (-TorusDecay.dist i j / 16) := by
  have a := ScaledGreen.exponential hm (lip i) i j (TorusDecay.self i) h
  have b : exp (-TorusDecay.dist i j/8) ≤ exp (-TorusDecay.dist i j/16) :=
    exp_le_exp.mpr (by linarith only [h])
  refine ⟨LatticeGriffiths.positive (zero_lt_one.trans_le hm) ht hw i j,
    ((trial hm ht hs hw hu).upper i j).trans ?_⟩
  unfold u
  linarith only [a,b]

theorem time (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (i j : Site n) (h : 1 ≤ ScaledGreen.time i j) :
    two m t w hw i j ≤ 110657 * exp (-ScaledGreen.time i j / 16) := by
  have q : ScaledGreen.time i j ≤ TorusDecay.dist i j := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (spacing_pos n).le)
  exact (uniform hm ht hs hw hu i j (h.trans q)).2.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [q])) (by norm_num))

end
end FromAxioms.UniformClustering
