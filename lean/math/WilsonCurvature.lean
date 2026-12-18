import math.WilsonChain

/-!
# A transfer estimate allowing repeated energies

Move an insertion through a self-adjoint transfer kernel. The two
empty intervals change length in opposite directions. Project one
of the changed kernels onto the original kernel. Cauchy–Schwarz
bounds the resulting difference of normalized traces by a determinant
of three partition integrals.

If the nonzero weights are equal then this determinant vanishes,
irrespective of the multiplicity. The two insertion terms use only
fourth moments on the original period.
-/

set_option autoImplicit false

namespace Theory.WilsonChain
open WilsonPurity Set MeasureTheory ComplexConjugate
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Real scaling keeps the same coefficient under conjugation. -/
def scale (r : ℝ) (a : Sheet X) : Sheet X := ⟨fun p => (r:ℂ)*a p,by fun_prop⟩

theorem scale_eval (r : ℝ) (a : Sheet X) (p : X × X) : scale r a p = (r:ℂ)*a p := rfl

theorem scale_glue_left (r : ℝ) (a b : Sheet X) :
    glue μ (scale r a) b = scale r (glue μ a b) := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  simp only [glue_apply,scale_eval,mul_assoc,integral_const_mul]

theorem scale_glue_right (r : ℝ) (a b : Sheet X) :
    glue μ a (scale r b) = scale r (glue μ a b) := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  simp only [glue_apply,scale_eval,map_mul,Complex.conj_ofReal,
    mul_left_comm (a (x,_)) (r:ℂ),integral_const_mul]

theorem scale_overlap_left (r : ℝ) (a b : Sheet X) :
    overlap μ (scale r a) b = r * overlap μ a b := by
  simp only [overlap,scale_eval,mul_assoc,integral_const_mul]

theorem scale_overlap_right (r : ℝ) (a b : Sheet X) :
    overlap μ a (scale r b) = r * overlap μ a b := by
  rw [overlap_swap,scale_overlap_left,overlap_swap μ a b,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply]

theorem square_sub (a b : Sheet X) (r : ℝ) :
    squareSize μ (a - scale r b) = squareSize μ a - 2*r*(overlap μ a b).re +
      r^2 * squareSize μ b := by
  have e := overlap_self μ (a - scale r b)
  rw [overlap_sub_left,overlap_sub_right,overlap_sub_right,scale_overlap_left,
    scale_overlap_right,scale_overlap_left,scale_overlap_right,overlap_swap μ a b,
    overlap_self,overlap_self] at e
  have d := congrArg Complex.re e
  simp [Complex.mul_re] at d
  linarith only [d]

theorem square_reverse (a b : Sheet X) : squareSize μ (a-b) = squareSize μ (b-a) := by
  simp only [squareSize,ContinuousMap.sub_apply,norm_sub_rev (a _) (b _)]

theorem split_error (w a v : Sheet X) (p : 0 < squareSize μ a)
    (e : squareSize μ a ^ 2 ≤ (overlap μ w a).re * (overlap μ a v).re) :
    ∃ r : ℝ, squareSize μ (w - scale r a) * squareSize μ v +
      squareSize μ a * squareSize μ (scale r v - a) ≤
        squareSize μ w * squareSize μ v - squareSize μ a ^ 2 := by
  refine ⟨(overlap μ w a).re / squareSize μ a,?_⟩
  rw [square_sub,square_reverse μ (scale _ v),square_sub]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right e p.le]

theorem split_cycle (f g w a v : Sheet X) (r : ℝ) :
    cycle μ f w g v - cycle μ f a g a =
      cycle μ f (w - scale r a) g v + cycle μ f a g (scale r v - a) := by
  rw [cycle_sub_second,cycle_sub_last]
  simp only [cycle,scale_glue_right,scale_glue_left,scale_overlap_right,scale_overlap_left]
  ring

theorem pair_bound (f g w v : Sheet X) {D : ℝ}
    (e : squareSize μ w * squareSize μ v ≤ D) :
    ‖cycle μ f w g v‖^4 ≤ fourth μ f * fourth μ g * D^2 := by
  have p := fourth_nonneg μ f
  have t := fourth_nonneg μ g
  have a := mul_le_mul (fourth_le μ w) (fourth_le μ v) (fourth_nonneg μ v) (sq_nonneg _)
  rw [← mul_pow] at a
  have u := a.trans (pow_le_pow_left₀
    (mul_nonneg (squareSize_nonneg μ w) (squareSize_nonneg μ v)) e 2)
  apply (cycle_bound μ _ _ _ _).trans
  convert mul_le_mul_of_nonneg_left u (mul_nonneg p t) using 1
  ring

/-- A comparison of two four-point traces that is insensitive to
the number of eigenvectors carrying the same eigenvalue. -/
theorem varied (f g w a v : Sheet X) (p : 0 < squareSize μ a)
    (e : squareSize μ a ^ 2 ≤ (overlap μ w a).re * (overlap μ a v).re) :
    ‖cycle μ f w g v - cycle μ f a g a‖^4 ≤
      16 * (fourth μ f * fourth μ g * (squareSize μ w * squareSize μ v - squareSize μ a ^ 2)^2) := by
  obtain ⟨r,h⟩ := split_error μ w a v p e
  rw [split_cycle μ f g w a v r]
  apply add_fourth
  · exact pair_bound _ _ _ _ _ ((le_add_of_nonneg_right (mul_nonneg p.le (squareSize_nonneg _ _))).trans h)
  · exact pair_bound _ _ _ _ _ ((le_add_of_nonneg_left
      (mul_nonneg (squareSize_nonneg _ _) (squareSize_nonneg _ _))).trans h)

theorem varied_normalized (f g w a v : Sheet X) (p : 0 < squareSize μ a)
    (e : squareSize μ a ^ 2 ≤ (overlap μ w a).re * (overlap μ a v).re)
    {z : ℝ} (q : 0 < z) :
    ‖(cycle μ f w g v - cycle μ f a g a) / (z:ℂ)‖^4 ≤
      16 * (fourth μ f / z) * (fourth μ g / z) *
        ((squareSize μ w * squareSize μ v - squareSize μ a ^ 2)/z)^2 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q,div_pow]
  refine (div_le_div_of_nonneg_right (varied μ f g w a v p e) (by positivity : 0 ≤ z^4)).trans_eq ?_
  field_simp

theorem overlap_length {a : Sheet X} (h : adj a = a)
    {i j k : ℕ} (p : 0 < i) (q : 0 < j) (e : i+j = 2*k) :
    overlap μ (walk μ a i) (walk μ a j) = (moment μ a k : ℂ) := by
  rw [← diagonal_even μ h (by omega : 0 < k),← e,walk_add μ a p q,diagonal_product,walk_adj μ h q]

theorem moment_symmetric {a : Sheet X} (h : adj a = a) {i j k : ℕ}
    (p : 0 < i) (q : 0 < j) (e : i+j = 2*k) :
    moment μ a k ^ 2 ≤ moment μ a i * moment μ a j := by
  have u := overlap_bound μ (walk μ a i) (walk μ a j)
  rw [overlap_length μ h p q e,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (moment_nonneg _ _ _)] at u
  exact u

theorem sandwich {a : Sheet X} (h : adj a = a) {L s : ℕ} (p : s < L)
    (b : Even s) :
    squareSize μ (walk μ a L) ^ 2 ≤
      (overlap μ (walk μ a (L-s)) (walk μ a L)).re *
      (overlap μ (walk μ a L) (walk μ a (L+s))).re := by
  obtain ⟨j,e⟩ := b
  rw [overlap_length μ h (by omega : 0 < L-s) (by omega : 0 < L)
      (show L-s+L = 2*(L-j) by omega),
    overlap_length μ h (by omega : 0 < L) (by omega : 0 < L+s)
      (show L+(L+s) = 2*(L+j) by omega),Complex.ofReal_re,Complex.ofReal_re]
  exact moment_symmetric μ h (by omega) (by omega) (by omega : L-j+(L+j) = 2*L)

theorem diagonal_swap (a b : Sheet X) :
    diagonal μ (product μ a b) = diagonal μ (product μ b a) := by
  have c : Continuous (Function.uncurry (fun x y => a (x,y)*b (y,x))) := by
    unfold Function.uncurry
    fun_prop
  simp only [diagonal,product_apply]
  rw [integral_integral_swap_of_hasCompactSupport (f := fun x y => a (x,y)*b (y,x)) c
    (HasCompactSupport.of_compactSpace _)]
  simp only [mul_comm (a _) (b _)]

theorem cycle_diagonal (f w g v : Sheet X) (p : adj w = w) (q : adj v = v) :
    cycle μ f w g v =
      diagonal μ (product μ (product μ f w) (product μ g v)) := by
  rw [diagonal_product,adj_product,q]
  simp only [product,p,adj_adj,cycle]

/-- Moving one insertion is equivalent to changing the lengths of
the two adjoining empty slabs in opposite directions. -/
theorem shift_cycle {a : Sheet X} (h : adj a = a) (f f' g : Sheet X)
    {L s : ℕ} (t : 0 < s) (u : s < L)
    (e : product μ f' (walk μ a s) = product μ (walk μ a s) f) :
    cycle μ f' (walk μ a L) g (walk μ a L) =
      cycle μ f (walk μ a (L-s)) g (walk μ a (L+s)) := by
  have i := walk_adj μ h (show 0 < L by omega)
  rw [cycle_diagonal μ f' _ g _ i i,cycle_diagonal μ f _ g _
    (walk_adj μ h (by omega)) (walk_adj μ h (by omega))]
  have j : product μ f' (walk μ a L) =
      product μ (walk μ a s) (product μ f (walk μ a (L-s))) := by
    have d : walk μ a L = product μ (walk μ a s) (walk μ a (L-s)) := by
      rw [← walk_add μ a t (by omega),Nat.add_sub_of_le u.le]
    rw [d,← product_assoc,e,product_assoc]
  rw [j,product_assoc,diagonal_swap,product_assoc,product_assoc μ g,
    ← walk_add μ a (by omega : 0 < L) t]

def bend (a : Sheet X) (L s : ℕ) :=
  (moment μ a (L-s) * moment μ a (L+s) - moment μ a L ^ 2) / moment μ a (2*L)

theorem bend_nonneg {a : Sheet X} (h : adj a = a) {L s : ℕ} (u : s < L) :
    0 ≤ bend μ a L s :=
  div_nonneg (sub_nonneg.mpr (moment_symmetric μ h (by omega : 0 < L-s) (by omega)
    (by omega : L-s+(L+s) = 2*L))) (moment_nonneg μ a _)

theorem shifted_estimate {a : Sheet X} (h : adj a = a) (f f' g : Sheet X)
    {L s : ℕ} (t : 0 < s) (u : s < L) (b : Even s) (p : 0 < moment μ a L)
    (q : 0 < moment μ a (2*L))
    (e : product μ f' (walk μ a s) = product μ (walk μ a s) f) :
    ‖cycle μ (f' - f) (walk μ a L) g (walk μ a L) / (moment μ a (2*L) : ℂ)‖ ^ 4 ≤
      16 * (fourth μ f / moment μ a (2*L)) * (fourth μ g / moment μ a (2*L)) *
        bend μ a L s ^ 2 := by
  have d (w : Sheet X) : cycle μ (f' - f) w g w = cycle μ f' w g w - cycle μ f w g w := by
    rw [cycle,glue_sub_left,overlap_sub_left]
    rfl
  rw [d,shift_cycle μ h f f' g t u e]
  exact varied_normalized μ _ _ _ _ _ p (sandwich μ h u b) q

theorem convex_pair {f : ℕ → ℝ} (c : ∀ n, 0 < n → 2*f (n+1) ≤ f n + f (n+2))
    {L s t : ℕ} (b : s ≤ t) (u : t < L) :
    f (L-s) + f (L+s) ≤ f (L-t) + f (L+t) := by
  have mono {i j : ℕ} (k : 0 < i) (e : i ≤ j) :
      f (i+1)-f i ≤ f (j+1)-f j := by
    induction j,e using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply ih.trans
      rw [show j+1+1 = j+2 from rfl]
      linarith only [c j (by omega)]
  induction t,b using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have k := mono (i := L-(t+1)) (j := L+t) (by omega) (by omega)
    rw [show L-(t+1)+1 = L-t by omega] at k
    apply (ih (by omega)).trans
    rw [show L+(t+1) = L+t+1 by omega]
    linarith only [k]

theorem bend_mono {a : Sheet X} (h : adj a = a) (p : ∀ n, 0 < n → 0 < moment μ a n)
    {L s t : ℕ} (b : s ≤ t) (u : t < L) :
    bend μ a L s ≤ bend μ a L t := by
  apply div_le_div_of_nonneg_right _ (moment_nonneg μ a _)
  refine sub_le_sub ?_ le_rfl
  have l := convex_pair (f := fun n => Real.log (moment μ a n))
    (fun _ e => log_convex μ h p e) b u
  have i := p (L-s) (by omega)
  have j := p (L+s) (by omega)
  have k := p (L-t) (by omega)
  have m := p (L+t) (by omega)
  rw [← Real.log_le_log_iff (mul_pos i j) (mul_pos k m),Real.log_mul i.ne' j.ne',
    Real.log_mul k.ne' m.ne']
  exact l

end
end Theory.WilsonChain
