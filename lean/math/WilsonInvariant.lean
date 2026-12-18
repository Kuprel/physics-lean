import math.WilsonRadial

/-!
# A decreasing estimate of the squared mass

Two radial differential identities and a Gram determinant make the
weighted Wronskian monotone. Its sign follows using positivity all the
way to infinity. The endpoint at infinity may be zero.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant
noncomputable section
open Real Set Filter Topology WilsonRadial

variable {f d : ℝ → ℝ} {a b t s : ℝ}

theorem falling_from
    (h : ∀ r, a ≤ r → HasDerivAt f (d r) r)
    (e : ∀ r, a ≤ r → d r ≤ 0) :
    AntitoneOn f (Ici a) := by
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun r q => (h r q).continuousAt.continuousWithinAt)
    (fun r q => (h r (interior_subset q)).hasDerivWithinAt)
    (fun r q => e r (interior_subset q))

theorem rising_from
    (h : ∀ r, a ≤ r → HasDerivAt f (d r) r)
    (e : ∀ r, a ≤ r → 0 ≤ d r) :
    MonotoneOn f (Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun r q => (h r q).continuousAt.continuousWithinAt)
    (fun r q => (h r (interior_subset q)).hasDerivWithinAt)
    (fun r q => e r (interior_subset q))

/-- Y is the excess above the limiting value and L its radial Laplacian.
X and B are their respective negative derivatives. Z is the second
radial Laplacian. The coefficient seven fixes the radial operator. -/
structure Data where
  Y : ℝ → ℝ
  X : ℝ → ℝ
  L : ℝ → ℝ
  B : ℝ → ℝ
  Z : ℝ → ℝ
  pos : ∀ r, 0 < r → 0 < Y r
  down : ∀ r, 0 < r → 0 ≤ X r
  subharmonic : ∀ r, 0 < r → 0 ≤ L r
  gram : ∀ r, 0 < r → L r ^ 2 ≤ Y r * Z r
  dy : ∀ r, 0 < r → HasDerivAt Y (-X r) r
  dx : ∀ r, 0 < r → HasDerivAt X (-(L r + 7/r * X r)) r
  dl : ∀ r, 0 < r → HasDerivAt L (-B r) r
  db : ∀ r, 0 < r → HasDerivAt B (-(Z r + 7/r * B r)) r

namespace Data
variable (A : Data)

def ratio (r : ℝ) := A.L r / A.Y r
def wronskian (r : ℝ) := r^7 * (A.X r * A.L r - A.Y r * A.B r)

theorem second_pos (p : 0 < t) : 0 ≤ A.Z t :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (A.gram t p)) (A.pos t p)

theorem low (p : 0 < a) : ∃ᶠ r in atTop, A.L r < a := by
  by_contra! h
  obtain ⟨u,g⟩ := eventually_atTop.1 h
  let v := max 1 u
  have q : 0 < v := zero_lt_one.trans_le (le_max_left _ _)
  have w : AntitoneOn (fun r => A.X r + a*r) (Ici v) := by
    refine falling_from (d:=fun r => -(A.L r + 7/r*A.X r)+a) ?_ ?_
    · intro r b
      simpa only [mul_one] using! (A.dx r (q.trans_le b)).add ((hasDerivAt_id' r).const_mul a)
    intro r b
    have c := q.trans_le b
    linarith only [g r ((le_max_right _ _).trans b),
      mul_nonneg (by positivity : 0 ≤ 7/r) (A.down r c)]
  obtain ⟨r,b,c⟩ := ((eventually_ge_atTop v).and
    ((tendsto_id.const_mul_atTop p).eventually (eventually_gt_atTop (A.X v + a*v)))).exists
  have k := w (mem_Ici.mpr le_rfl) b b
  change A.X v + a*v < a*r at c
  linarith only [k,c,A.down r (q.trans_le b)]

theorem weighted {U V : ℝ → ℝ}
    (g : ∀ r, 0 < r → HasDerivAt V (-(U r + 7/r * V r)) r)
    (q : ∀ r, 0 < r → 0 ≤ U r) : AntitoneOn (fun r => r^7*V r) (Ioi 0) := by
  refine decreasing (d:=fun r => -(r^7 * U r)) ?_
    fun r p => neg_nonpos.mpr (mul_nonneg (by positivity) (q _ p))
  intro r p
  convert ((hasDerivAt_id' r).pow 7).mul (g _ p) using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem decline (p : 0 < t) : 0 ≤ A.B t := by
  by_contra! d
  have j (r : ℝ) (b : t ≤ r) : A.B r < 0 := by
    have q := p.trans_le b
    have k := weighted A.db (fun _ h => A.second_pos h) p q b
    exact neg_of_mul_neg_right (k.trans_lt (mul_neg_of_pos_of_neg (by positivity) d))
      (by positivity : 0 ≤ r^7)
  have m : MonotoneOn A.L (Ici t) :=
    rising_from (d:=fun r => -A.B r) (fun r b => A.dl _ (p.trans_le b))
      (fun r b => neg_nonneg.mpr (j r b).le)
  have z : ∀ r, t ≤ r → A.L r = 0 := by
    intro r b
    have q := p.trans_le b
    apply le_antisymm _ (A.subharmonic _ q)
    by_contra! k
    obtain ⟨s,u,v⟩ := ((A.low k).and_eventually (eventually_ge_atTop r)).exists
    exact u.not_ge (m b (b.trans v) v)
  have e := A.dl (t+1) (by linarith)
  have c : A.L =ᶠ[𝓝 (t+1)] fun _ => 0 :=
    (lt_mem_nhds (by linarith : t < t+1)).mono fun r b => z r (le_of_lt b)
  have f := e.unique ((hasDerivAt_const (t+1) (0:ℝ)).congr_of_eventuallyEq c)
  linarith only [f,j (t+1) (by linarith)]

theorem lap_anti : AntitoneOn A.L (Ioi 0) :=
  decreasing (d:=fun r => -A.B r) A.dl fun _ p => neg_nonpos.mpr (A.decline p)

theorem lap_zero : Tendsto A.L atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a l
    filter_upwards [eventually_gt_atTop 0] with r p using l.trans_le (A.subharmonic r p)
  intro a p
  obtain ⟨r,h,b⟩ := ((A.low p).and_eventually (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_ge_atTop r] with s k using (A.lap_anti b (b.trans_le k) k).trans_lt h


theorem wronskian_diff (p : 0 < t) :
    HasDerivAt A.wronskian (t^7 * (A.Y t * A.Z t - A.L t ^ 2)) t := by
  convert ((hasDerivAt_id' t).pow 7).mul
    (((A.dx t p).mul (A.dl t p)).sub ((A.dy t p).mul (A.db t p))) using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem wronskian_sign (p : 0 < t) : A.wronskian t ≤ 0 := by
  have h : MonotoneOn A.wronskian (Ici t) :=
    rising_from (d:=fun r => r^7 * (A.Y r * A.Z r - A.L r ^ 2))
      (fun _ b => A.wronskian_diff (p.trans_le b)) fun r b =>
      mul_nonneg (pow_nonneg (p.trans_le b).le _) (sub_nonneg.mpr (A.gram r (p.trans_le b)))
  have k := A.lap_zero.const_mul (t^7 * A.X t)
  rw [mul_zero] at k
  apply ge_of_tendsto k
  filter_upwards [eventually_ge_atTop t] with r b
  have q := p.trans_le b
  apply (h (mem_Ici.mpr le_rfl) b b).trans
  have a := mul_le_mul_of_nonneg_right (weighted A.dx A.subharmonic p q b) (A.subharmonic r q)
  unfold wronskian
  linarith only [a,mul_nonneg (by positivity : 0 ≤ r^7)
    (mul_nonneg (A.pos r q).le (A.decline q))]

theorem ratio_anti : AntitoneOn A.ratio (Ioi 0) := by
  let g r := ((-A.B r)*A.Y r - A.L r*(-A.X r)) / (A.Y r)^2
  refine decreasing (d:=g) (fun r p => (A.dl r p).div (A.dy r p) (A.pos r p).ne') ?_
  intro r p
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply nonpos_of_mul_nonpos_right _ (show (0:ℝ) < r^7 by positivity)
  have k := A.wronskian_sign p
  unfold wronskian at k
  linarith only [k]



def localMass (t : ℝ) := √(A.ratio t)
def rate := ⨅ t : ℝ, A.localMass (max 1 t)

theorem ratio_nonneg (p : 0 < t) : 0 ≤ A.ratio t := div_nonneg (A.subharmonic t p) (A.pos t p).le

theorem mass_nonneg (t : ℝ) : 0 ≤ A.localMass t := sqrt_nonneg _

theorem mass_anti : AntitoneOn A.localMass (Ioi 0) :=
  fun _ p _ q h => sqrt_le_sqrt (A.ratio_anti p q h)

theorem mass_eq (p : 0 < t) : A.localMass t ^ 2 * A.Y t = A.L t := by
  rw [localMass,sq_sqrt (A.ratio_nonneg p),ratio,div_mul_cancel₀ _ (A.pos t p).ne']

theorem rate_limit : Tendsto A.localMass atTop (𝓝 A.rate) := by
  have m (r : ℝ) : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have h : Antitone fun r : ℝ => A.localMass (max 1 r) :=
    fun r s a => A.mass_anti (m r) (m s) (max_le_max le_rfl a)
  have e := tendsto_atTop_ciInf h ⟨0,by rintro z ⟨r,rfl⟩; exact A.mass_nonneg _⟩
  apply e.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t p
  rw [max_eq_right p]

theorem rate_nonneg : 0 ≤ A.rate :=
  ge_of_tendsto A.rate_limit (Eventually.of_forall A.mass_nonneg)

theorem rate_le (p : 0 < t) : A.rate ≤ A.localMass t := by
  apply le_of_tendsto A.rate_limit
  filter_upwards [eventually_ge_atTop t] with r b using A.mass_anti p (p.trans_le b) b


end Data

end
end Theory.WilsonInvariant
