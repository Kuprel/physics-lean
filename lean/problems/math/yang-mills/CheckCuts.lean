import CheckDecay

/-!
# Moving the two time planes

For a displacement of one physical step, compare variances by
integrating over the union of the two open half-volumes. The two
losses have the same remaining variance. A uniform separation of
the fractional losses would imply a positive mass gap.

The variance seen by the far plane alone tends to zero uniformly
in the indicated separations. This assertion does not include
conditioning on the near plane. Cutting the seam estimates the
near loss, but the proved coefficient vanishes in the mesh limit.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Reflected
open Wilson Wilson.ObservablePhases Mirror
open scoped Classical

variable {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonHankel

open WilsonDyadic

open WilsonResampling
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

/-- The two halves have equal length. One wall moves outward from
the product, the other moves inward. -/
def displaced (C : WilsonFamily g) (N m k : ℕ) : Set (Link (C.period m * C.denominator N)) :=
  slide (delta C N m k) ⁻¹' front _ (half C N m)

def insertionDelta (D : WilsonData B C) (N m k i : ℕ) (w : Raw C) :=
  let R := observable D (symmetric C) N m
  R (orbit w k (i+1)) - R (orbit w k i)

theorem orbit_add (w : Raw C) (k i j : ℕ) :
    orbit w k (i+j) = shift ((k*j:ℕ):ℝ) (orbit w k i) := by
  simp only [orbit,shift_shift,Nat.cast_add,Nat.cast_mul,mul_add]

theorem delta_add (D : WilsonData B C) (N m k i j : ℕ) {w : Raw C} (hw : w ∈ Future C) :
    insertionDelta D N m k (i+j) w =
      (insertionDelta D N m k i w).comp (shifted g (delta C N m (k*j))) := by
  apply ContinuousMap.ext
  intro U
  simp only [insertionDelta,ContinuousMap.sub_apply,ContinuousMap.comp_apply,observable,
    ContinuousMap.coe_mk]
  rw [show i+j+1 = i+1+j by omega,orbit_add w k (i+1) j,orbit_add w k i j,
    step_value D N m _ (orbit_good hw k (i+1)),step_value D N m _ (orbit_good hw k i)]

theorem measured_add (D : WilsonData B C) (p : ℕ → ℕ) (k i j : ℕ) {w : Raw C}
    (hw : w ∈ Future C) (b : ℕ × ℕ) :
    let N := b.2
    let m := p b.1
    let l := C.period m * C.denominator N
    have := C.probability
    measured D p k w b (i+j) = wallVariance (productLaw l C.haar)
      (density (action g l (C.beta N m))) (density_pos _) (displaced C N m (k*j))
        (insertionDelta D N m k i w) := by
  let m := p b.1
  let N := b.2
  let l := C.period m * C.denominator N
  have := C.probability
  have := C.invariantHaar
  have : (productLaw l C.haar).IsMulRightInvariant := WilsonLocal.haar_right _
  let t := delta C N m (k*j)
  change wallVariance (productLaw l C.haar) (density (action g l (C.beta N m))) (density_pos _)
    (front l (half C N m)) (insertionDelta D N m k (i+j) w) = _
  rw [delta_add D _ _ _ _ _ hw]
  exact wall_change _ _ _ (slide t) (shifted g t) (fun _ _ => rfl)
    (rearrange_haar C.haar (slide t)) (weight_shifted (C.beta N m) t) _ _

/-- Variance comparison in a single periodic box. Both losses involve
the same observable and the same union of the two resampled regions. -/
def LossTest (D : WilsonData B C) (p : ℕ → ℕ) (k i : ℕ) (w : Raw C)
    (a b : ℝ) (u : ℕ × ℕ) : Prop := by
  let N := u.2
  let m := p u.1
  let l := C.period m * C.denominator N
  let y := insertionDelta D N m k i w
  let A := front l (half C N m)
  let E := displaced C N m k
  have := C.probability
  let μ := productLaw l C.haar
  let F := density (action g l (C.beta N m))
  let hF : ∀ x, 0 < F x := density_pos _
  exact a * wallVariance μ F hF A y ≤ wallLoss μ F hF A (A ∪ E) y ∧
    wallLoss μ F hF E (A ∪ E) y ≤ b * wallVariance μ F hF E y

theorem ratio_of_losses (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) {a b : ℝ} (hb : b < 1)
    (test : ∀ w ∈ Future C, ∀ n : ℕ, ∃ᶠ u in latticeLimit, ∃ i, n ≤ i ∧
      i+1 ≤ horizon C k (p u.1) ∧ LossTest D p k i w a b u) :
    Ratio D p k ((1-a)/(1-b)) := by
  intro w hw n
  refine (test w hw n).mono ?_
  rintro u ⟨i,li,hi,e⟩
  refine ⟨i,li,hi,?_⟩
  let l := C.period (p u.1) * C.denominator u.2
  have := C.probability
  have := C.invariantHaar
  have : (productLaw l C.haar).IsMulRightInvariant :=
    WilsonLocal.haar_right (productLaw l C.haar)
  rw [measured_add D p k i 1 hw u,mul_one]
  exact loss_ratio (productLaw l C.haar) _ _ _ _ _ hb e.1 e.2

def UnequalLosses (D : WilsonData B C) (p : ℕ → ℕ) :=
  ∃ (k : ℕ) (a b : ℝ), 0 < k ∧ b < a ∧ a < 1 ∧
    ∀ w ∈ Future C, ∀ n : ℕ, ∃ᶠ u in latticeLimit, ∃ i, n ≤ i ∧
      i+1 ≤ horizon C k (p u.1) ∧ LossTest D p k i w a b u

theorem gap_from_losses (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) (d : UnequalLosses D p) :
    ∃ m : ℝ, 0 < m ∧ Disjoint (operatorEnergies T) (Ioo 0 m) := by
  obtain ⟨k,a,b,hk,hba,ha,u⟩ := d
  have hb := hba.trans ha
  have z : 0 < (1-a)/(1-b) := div_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have l : (1-a)/(1-b) < 1 := (div_lt_one (sub_pos.mpr hb)).mpr (by linarith)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/16) l
  have p : 0 < m := by
    by_contra! v
    rw [Nat.eq_zero_of_le_zero v,pow_zero] at hm
    norm_num at hm
  exact ⟨rate (m*(k:ℝ)),rate_pos (by positivity),gap_from_ratio c r hp h hk p z l.le hm.le
    (ratio_of_losses D _ k hb u)⟩

theorem slide_height (c : WilsonTrajectory B C) (N m k : ℕ)
    (v : 2*k < (C.period m).val) (x : Site (C.period m * C.denominator N))
    (h : height x ≤ half C N m) :
    height (x + delta C N m k) = height x + (C.denominator N).val*k := by
  have e := even_period c N m
  have z := Nat.mul_lt_mul_of_pos_left v (C.denominator N).pos
  rw [← mul_assoc,mul_comm _ 2,mul_assoc,mul_comm _ (C.period m).val,← PNat.mul_coe] at z
  have t : (delta C N m k timeAxis).val = (C.denominator N).val*k := by
    simp only [delta,if_true,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega :
      (C.denominator N).val*k < (C.period m * C.denominator N).val)]
  have a : (x timeAxis).val + (delta C N m k timeAxis).val <
      (C.period m * C.denominator N).val := by
    rw [t]
    change height x + _ < _
    omega
  simp only [height,Pi.add_apply,ZMod.val_add_of_lt a,t]

theorem first_subset (c : WilsonTrajectory B C) (N m k : ℕ)
    (hk : 0 < k) (v : 2*k < (C.period m).val) :
    firstHalf _ (half C N m) ⊆ front (C.period m * C.denominator N) (half C N m) ∪
      displaced C N m k := by
  rintro ⟨x,i⟩ hx
  change height x < half C N m at hx
  by_cases a : 0 < height x
  · exact Or.inl ⟨hx,Or.inl a⟩
  right
  have e := even_period c N m
  have z := Nat.mul_lt_mul_of_pos_left v (C.denominator N).pos
  rw [← mul_assoc,mul_comm _ 2,mul_assoc,mul_comm _ (C.period m).val,← PNat.mul_coe] at z
  have d := Nat.mul_pos (C.denominator N).pos hk
  change height (x + delta C N m k) < half C N m ∧
    (0 < height (x + delta C N m k) ∨ i = timeAxis)
  rw [slide_height c N m k v x hx.le]
  omega

theorem avoids_remote (c : WilsonTrajectory B C) (N m k : ℕ)
    (v : 2*k < (C.period m).val) :
    displaced C N m k ⊆ (remote _ (half C N m))ᶜ := by
  rintro ⟨x,i⟩ ht ⟨_,h⟩
  change height x = half C N m at h
  have e : height (x + delta C N m k) < half C N m := ht.1
  rw [slide_height c N m k v x h.le,h] at e
  omega

/-- The variance after all variables except the far spatial plane
have been averaged out. -/
def remoteVariance (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (w : Raw C)
    (u : ℕ × ℕ) (i : ℕ) : ℝ := by
  let N := u.2
  let m := p u.1
  let l := C.period m * C.denominator N
  have := C.probability
  exact wallVariance (productLaw l C.haar) (density (action g l (C.beta N m)))
    (density_pos _) (remote l (half C N m))ᶜ (insertionDelta D N m k i w)

theorem remote_nonneg (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (w : Raw C)
    (u : ℕ × ℕ) (i : ℕ) : 0 ≤ remoteVariance D p k w u i := by
  let N := u.2
  let m := p u.1
  let l := C.period m * C.denominator N
  have := C.probability
  let q := covariance (productLaw l C.haar) (density (action g l (C.beta N m))) (density_pos _)
  exact add_nonneg (q.nonneg _) (q.nonneg _)

theorem remote_le (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ) (k : ℕ)
    {w : Raw C} (hw : w ∈ Future C) (u : ℕ × ℕ) (i j : ℕ)
    (h : 2*(k*j) < (C.period (p u.1)).val) :
    remoteVariance D p k w u i ≤ measured D p k w u (i+j) := by
  let N := u.2
  let m := p u.1
  let l := C.period m * C.denominator N
  have := C.probability
  have := C.invariantHaar
  let μ := productLaw l C.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  let e := action g l (C.beta N m)
  let y := insertionDelta D N m k i w
  have a := wallLoss_nonneg μ (density e) (density_pos _) (displaced C N m (k*j))
    (remote l (half C N m))ᶜ y
  rw [wallLoss_eq μ _ _ (avoids_remote c N m _ h)] at a
  rw [measured_add D p k i j hw u]
  exact sub_nonneg.mp a

theorem remote_at_end (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    (k : ℕ) {w : Raw C} (hw : w ∈ Future C) (u : ℕ × ℕ) (i : ℕ)
    (hi : i ≤ horizon C k (p u.1)) :
    remoteVariance D p k w u i ≤ measured D p k w u (horizon C k (p u.1)) := by
  let r := (C.period (p u.1)).val
  let n := horizon C k (p u.1)
  have a : (n-i)*(k*8) ≤ r :=
    (Nat.mul_le_mul_right _ (Nat.sub_le n i)).trans (Nat.div_mul_le_self _ _)
  have rp : 0 < r := (C.period (p u.1)).pos
  rw [show (n-i)*(k*8) = 8*(k*(n-i)) by ring] at a
  have e := remote_le D c p k hw u i (n-i) (show 2*(k*(n-i)) < r by omega)
  rwa [Nat.add_sub_of_le hi] at e

/-- The remote plane alone forgets the insertion, uniformly in all
the allowed positions in the box. This does not assert the same for
the remote plane conditioned on the near plane. -/
theorem remote_vanishes (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {w : Raw C} (hw : w ∈ Future C)
    {a : ℕ} (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ i, i ≤ horizon C (2*a) (p b.1) →
      remoteVariance D p (2*a) w b i < ε := by
  obtain ⟨E,_,q⟩ := inverse_square D c hp s hw
  have u : Tendsto (fun b : ℕ × ℕ => (horizon C (2*a) (p b.1) : ℝ)) latticeLimit atTop :=
    tendsto_natCast_atTop_atTop.comp (horizon_large C hp (by positivity))
  filter_upwards [q a,u.eventually (eventually_gt_atTop (E/ε))] with b v t
  intro i hi
  let n := horizon C (2*a) (p b.1)
  have l : (n:ℝ) ≤ (2*(n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have z : E < (2*(n:ℝ)+1)^2 * ε := (div_lt_iff₀ he).mp (lt_of_lt_of_le t l)
  apply lt_of_le_of_lt (remote_at_end D c p _ hw b i hi)
  exact lt_of_mul_lt_mul_left ((v n le_rfl).trans_lt z) (by positivity)

/-- Loss at the near end of the cylinder, with its full union
of update regions. -/
def nearLoss (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (w : Raw C)
    (b : ℕ × ℕ) (i : ℕ) : ℝ := by
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let A := front l (half C N m)
  have := C.probability
  exact wallLoss (productLaw l C.haar) (density (action g l (C.beta N m))) (density_pos _)
    A (A ∪ displaced C N m k) (insertionDelta D N m k i w)

def seamFactor (C : WilsonFamily g) (p : ℕ → ℕ) (b : ℕ × ℕ) : ℝ :=
  Real.exp (-(6*C.beta b.2 (p b.1) * ((C.period (p b.1) * C.denominator b.2).val:ℝ)^3))

theorem near_finite (D : WilsonData B C) (c : WilsonTrajectory B C)
    (p : ℕ → ℕ) {k : ℕ} (hk : 0 < k) (w : Raw C) {b : ℕ × ℕ}
    (v : Visible C w k (p b.1) b.2) (t : 2*k < (C.period (p b.1)).val)
    (e : 0 ≤ C.beta b.2 (p b.1)) (i : ℕ) (hi : i ≤ horizon C k (p b.1)) :
    seamFactor C p b * (measured D p k w b i - remoteVariance D p k w b i) ≤
      nearLoss D p k w b i := by
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let A := front l (half C N m)
  let y := insertionDelta D N m k i w
  have := C.probability
  have := C.invariantHaar
  let μ := productLaw l C.haar
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  have a : ∀ U V, EqOn U V (A ∪ walls l (half C N m)) → y U = y V := by
    intro U V r
    have h := r.mono (show A ⊆ A ∪ walls l (half C N m) from subset_union_left)
    exact congrArg₂ (· - ·) (front_visible v (i+1) (by omega) U V h)
      (front_visible v i (by omega) U V h)
  have z := wall_cut C.haar (even_period c N m) e (first_subset c N m k hk t) y a
  have g : A ⊆ (remote l (half C N m))ᶜ := fun _ r j => ne_of_lt r.1 j.2
  dsimp only at z
  rw [wallLoss_eq μ _ _ g] at z
  exact z

/-- The coefficient left by cutting the torus tends to zero already
at fixed physical period. -/
theorem seam_limit (D : WilsonData B C) (p : ℕ → ℕ) :
    Tendsto (seamFactor C p) latticeLimit (𝓝 0) := by
  let f := fun b : ℕ × ℕ => 6*C.beta b.2 (p b.1) *
    ((C.period (p b.1) * C.denominator b.2).val:ℝ)^3
  have a : Tendsto f latticeLimit atTop := by
    apply tendsto_atTop.mpr
    intro r
    apply eventually_curry_iff.mpr
    filter_upwards with j
    filter_upwards [(running D.regular).grows C.denominatorStrict (max r 0)] with N t
    have h := t (p j)
    have e : (1:ℝ) ≤ (C.period (p j) * C.denominator N).val := by
      exact_mod_cast (C.period (p j) * C.denominator N).pos
    have u : 0 ≤ C.beta N (p j) := le_trans (le_max_right _ _) h.le
    change r ≤ 6 * C.beta N (p j) * _
    exact le_trans (by linarith [le_max_left r 0] : r ≤ 6*C.beta N (p j))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ e))
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp a)

theorem near_bound (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) {a : ℕ} (ha : 0 < a)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ i, i ≤ horizon C (2*a) (p b.1) →
      seamFactor C p b * (measured D p (2*a) w b i - ε) ≤
        nearLoss D p (2*a) w b i := by
  have r : ∀ᶠ b : ℕ × ℕ in latticeLimit,
      2*(2*a) < (C.period (p b.1)).val ∧ 0 ≤ C.beta b.2 (p b.1) := by
    apply eventually_curry_iff.mpr
    filter_upwards [(C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop).eventually
      (eventually_gt_atTop (2*(2*a)))] with j hj
    filter_upwards [(running D.regular).grows C.denominatorStrict 0] with N hN
    exact ⟨hj,(hN _).le⟩
  filter_upwards [r,remote_vanishes D c hp s hw ha he,visible_eventually D c hp (2*a) hw]
    with b h e v
  intro i hi
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (e i hi).le _)
    (Real.exp_pos _).le).trans (near_finite D c p (by positivity) w v h.1 h.2 i hi)

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.measured_add
#print axioms WilsonPublicCheck.Reflected.gap_from_losses
#print axioms WilsonPublicCheck.Reflected.remote_vanishes
#print axioms WilsonPublicCheck.Reflected.seam_limit
#print axioms WilsonPublicCheck.Reflected.near_bound
