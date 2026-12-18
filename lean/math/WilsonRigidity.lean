import math.WilsonMass

/-!
# Rigidity of a constant effective mass

Equality in the centered Gram determinant gives an identity at every
separation greater than half the original one. Iterating this argument
propagates the identity down to arbitrarily small positive radii.
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonAxes WilsonJet WilsonForms WilsonForms.Combo WilsonInvariant WilsonRadial

variable {t : Index} {F : V → ℝ} {P : Index → V → ℝ} {r s c b : ℝ}

theorem residual_square (h : Regular t F) (p : PositiveTime t F)
    (x y z : Ray) (a : ℝ) :
    (value t (box F) (x.val+y.val) -
      a * (value t F (x.val+y.val) - value t F (x.val+z.val))) ^ 2 ≤
    value t F (x.val+x.val) *
      (value t (box (box F)) (y.val+y.val) -
        2*a*(value t (box F) (y.val+y.val) - value t (box F) (y.val+z.val)) +
        a^2*(value t F (y.val+y.val) - 2*value t F (y.val+z.val) +
          value t F (z.val+z.val))) := by
  have u := pair_bound _ (matrix_symm t F) (matrix_pos h p)
    (atom (false,x)) (sub (atom (true,y)) a (sub (atom (false,y)) 1 (atom (false,z))))
  simp only [left,right,atom_pair,matrix,Bool.false_eq_true,ite_false,ite_true,one_mul,
    add_comm z.val y.val] at u
  linarith only [u]

theorem residual_bound (h : Regular t F) (p : PositiveTime t F)
    (l : Tendsto (value t F) atTop (𝓝 b))
    (d : Tendsto (value t (box F)) atTop (𝓝 0))
    (u : 0 < r) (v : r/2 < s) (a : ℝ) :
    (value t (box F) s - a * (value t F s - b)) ^ 2 ≤
    value t F (s-r/2+(s-r/2)) *
      (value t (box (box F)) r - 2*a*value t (box F) r +
        a^2*(value t F r - b)) := by
  have k (q : ℝ) : Tendsto (fun z : ℝ => q + z) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have j : Tendsto (fun z : ℝ => z + z) atTop atTop := tendsto_id.atTop_add_atTop tendsto_id
  have z := ((tendsto_const_nhds (x:=value t F s)).sub
    (l.comp (k (s-r/2)))).const_mul a
  have g := ((tendsto_const_nhds (x:=value t (box F) r)).sub
    (d.comp (k (r/2)))).const_mul (2*a)
  have w := ((tendsto_const_nhds (x:=value t F r)).sub
    ((l.comp (k (r/2))).const_mul 2)).add (l.comp j)
  rw [sub_zero] at g
  rw [show value t F r - 2*b + b = value t F r - b by ring] at w
  apply le_of_tendsto_of_tendsto (((tendsto_const_nhds (x:=value t (box F) s)).sub z).pow 2)
    ((((tendsto_const_nhds (x:=value t (box (box F)) r)).sub g).add
      (w.const_mul (a^2))).const_mul _)
  filter_upwards [eventually_gt_atTop 0] with q e
  have m := residual_square h p ⟨s-r/2,sub_pos.mpr v⟩ ⟨r/2,half_pos u⟩ ⟨q,e⟩ a
  simpa only [sub_add_cancel,add_halves,Function.comp_apply] using! m


/-- Vanishing of the squared norm of the residual at one separation
annihilates its pairing with each positive-time translate. -/
def Propagates (A : Data) : Prop :=
  ∀ r, 0 < r → ∀ c, A.Z r - 2*c*A.L r + c^2*A.Y r = 0 →
    ∀ s, r/2 < s → A.L s = c * A.Y s

theorem system_propagates (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) (l : Tendsto (value t F) atTop (𝓝 b))
    (u : ∀ r, 0 < r → b < value t F r) :
    Propagates (system h a m l u) := by
  intro r p c e s v
  have w := residual_bound h.regular a l (system h a m l u).lap_zero p v c
  change value t (box (box F)) r - 2*c*value t (box F) r + c^2*(value t F r - b) = 0 at e
  rw [e,mul_zero] at w
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm w (sq_nonneg _)))

variable {A : Data}

theorem first_relation (p : 0 < r) (e : A.L =ᶠ[𝓝 r] fun s => c * A.Y s) :
    A.B r = c * A.X r := by
  have h := (A.dl r p).unique (((A.dy r p).const_mul c).congr_of_eventuallyEq e)
  linarith only [h]

theorem next_relation (p : 0 < r) (e : A.L =ᶠ[𝓝 r] fun s => c * A.Y s) :
    A.Z r = c * A.L r := by
  have q : A.B =ᶠ[𝓝 r] fun s => c * A.X s := by
    filter_upwards [lt_mem_nhds p, e.eventually_nhds] with u j k
    exact first_relation j k
  have h := (A.db r p).unique (((A.dx r p).const_mul c).congr_of_eventuallyEq q)
  rw [first_relation p e] at h
  linarith only [h]


theorem Propagates.halve (h : Propagates A) (p : 0 < r)
    (b : ∀ y, r < y → A.L y = c * A.Y y) (q : r/2 < s) :
    A.L s = c * A.Y s := by
  let y := r/2 + s
  have i : r < y := by unfold y; linarith
  have e : A.L =ᶠ[𝓝 y] fun u => c * A.Y u :=
    (lt_mem_nhds i).mono fun z g => b z g
  have u := next_relation (p.trans i) e
  apply h y (p.trans i) c _ s (by unfold y; linarith)
  rw [u,b y i]
  ring

theorem Propagates.everywhere (h : Propagates A) (p : 0 < r)
    (b : ∀ y, r < y → A.L y = c * A.Y y) (q : 0 < s) :
    A.L s = c * A.Y s := by
  have step (n : ℕ) (t : ℝ) (ht : r*(1/2)^n < t) : A.L t = c * A.Y t := by
    induction n generalizing t with
    | zero => exact b _ (by simpa using ht)
    | succ n ih =>
      apply h.halve (by positivity : 0 < r*(1/2)^n) ih
      rw [pow_succ,← mul_assoc] at ht
      linarith
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (div_pos q p) (by norm_num : (1:ℝ)/2 < 1)
  exact step n s (by rw [mul_comm]; exact (lt_div_iff₀ p).mp k)


/-- Equality in the centered Gram determinant at a single point forces
the same squared effective mass at all positive separations. -/
theorem Propagates.equality (h : Propagates A) (p : 0 < r)
    (e : A.L r ^ 2 = A.Y r * A.Z r) (q : 0 < s) :
    A.ratio s = A.ratio r := by
  have z : A.Z r - 2*A.ratio r*A.L r + A.ratio r^2*A.Y r = 0 := by
    have j := A.pos r p
    unfold Data.ratio
    field_simp
    linarith only [e]
  exact (div_eq_iff (A.pos s q).ne').mpr (h.everywhere (half_pos p) (h r p _ z) q)

theorem Propagates.equal_on (h : Propagates A) (p : 0 < r) (q : r < s)
    (e : A.ratio s = A.ratio r) (u : ℝ) (d : 0 < u) :
    A.ratio u = A.ratio r := by
  obtain ⟨x,b,f⟩ := exists_between q
  have j : 0 < x := p.trans b
  have v : A.L =ᶠ[𝓝 x] fun y => A.ratio r * A.Y y := by
    filter_upwards [lt_mem_nhds b,gt_mem_nhds f] with y a k
    have c := p.trans a
    exact (div_eq_iff (A.pos _ c).ne').mp
      (le_antisymm (A.ratio_anti p c a.le) (e ▸ A.ratio_anti c (p.trans q) k.le))
  have w : A.L x = A.ratio r * A.Y x := v.eq_of_nhds
  rw [h.equality j _ d]
  · exact (div_eq_iff (A.pos x j).ne').mpr w
  rw [next_relation j v,w]
  ring


theorem Propagates.dichotomy (h : Propagates A) :
    (∀ r, 0 < r → A.localMass r = A.rate) ∨ StrictAntiOn A.localMass (Ioi 0) := by
  by_cases flat : ∃ r s, 0 < r ∧ r < s ∧ A.ratio s = A.ratio r
  · obtain ⟨r,s,p,q,e⟩ := flat
    left
    have g (u : ℝ) (b : 0 < u) : A.localMass u = A.localMass r :=
      congrArg Real.sqrt (h.equal_on p q e u b)
    have k : Tendsto A.localMass atTop (𝓝 (A.localMass r)) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun a j => (g a j).symm)
    exact fun t j => (g t j).trans (tendsto_nhds_unique k A.rate_limit)
  right
  intro r p s q u
  have e : A.ratio s < A.ratio r :=
    (A.ratio_anti p q u.le).lt_of_ne fun k => flat ⟨r,s,p,u,k⟩
  exact Real.sqrt_lt_sqrt (A.ratio_nonneg q) e


end
end Theory.WilsonLaplace
