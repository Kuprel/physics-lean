import FromAxioms.WilsonChebyshev

/-!
# Two copies of a periodic integral

Consider four complex continuous kernels on a compact probability
space. The four arcs of a circle have alternating orientations.
Pairing their endpoints gives the fourfold integral `cycle`.

For a common kernel A, Z is its fourth Schatten moment. The doubled
period corresponds to the fourth moment of the kernel AA*. The
deficit 1 − Z₂/Z² controls the connected correlation of arbitrary
insertions F and G on opposite arcs, with a fourth moment cost for
each insertion. All inequalities are for actual integrals.

The argument exchanges the replicas across the two unmarked arcs.
The fourth moment of a single exchange difference is 8 (Z² − Z₂).
No choice of eigenbasis, positivity of A, or finite rank is needed.
-/

set_option autoImplicit false

namespace FromAxioms.WilsonPurity
open Set MeasureTheory ComplexConjugate
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Two successive time boundaries. We use the same space at either end. -/
abbrev Sheet (X : Type) [TopologicalSpace X] := C(X × X,ℂ)

def transpose (a : Sheet X) : Sheet X :=
  ⟨fun p => a p.swap,a.continuous.comp continuous_swap⟩

theorem transpose_apply (a : Sheet X) (x y : X) : transpose a (x,y) = a (y,x) := rfl

/-- Glue the terminal boundaries and conjugate the second sheet. -/
def glue (a b : Sheet X) : Sheet X where
  toFun p := ∫ t, a (p.1,t) * conj (b (p.2,t)) ∂μ
  continuous_toFun := by
    have h : Continuous (fun q : (X × X) × X => a (q.1.1,q.2) * conj (b (q.1.2,q.2))) := by
      fun_prop
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun (p : X × X) t => a (p.1,t) * conj (b (p.2,t))) h isCompact_univ)

theorem glue_apply (a b : Sheet X) (x y : X) :
    glue μ a b (x,y) = ∫ t, a (x,t) * conj (b (y,t)) ∂μ := rfl

def overlap (a b : Sheet X) : ℂ := ∫ p, a p * conj (b p) ∂μ.prod μ

def squareSize (a : Sheet X) : ℝ := ∫ p, ‖a p‖^2 ∂μ.prod μ

theorem squareSize_nonneg (a : Sheet X) : 0 ≤ squareSize μ a :=
  integral_nonneg fun _ => sq_nonneg _

theorem overlap_self (a : Sheet X) : overlap μ a a = (squareSize μ a : ℂ) := by
  simp only [overlap,squareSize,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact integral_ofReal (𝕜 := ℂ) (f := fun p => ‖a p‖^2)

/-- The four pieces are arranged in cyclic order, with alternate orientations. -/
def cycle (a b c d : Sheet X) := overlap μ (glue μ a b) (glue μ d c)

/-- Fourth power of the Schatten norm. -/
def fourth (a : Sheet X) := squareSize μ (glue μ a a)

theorem fourth_nonneg (a : Sheet X) : 0 ≤ fourth μ a := squareSize_nonneg μ _

theorem cycle_self (a : Sheet X) : cycle μ a a a a = (fourth μ a : ℂ) :=
  overlap_self μ _

/-- Expose the four boundary integrals, grouped into opposite pairs. -/
theorem cycle_eq (a b c d : Sheet X) :
    cycle μ a b c d =
      ∫ p, ∫ q, (a (p.1,q.1) * conj (b (p.2,q.1))) *
        conj (d (p.1,q.2) * conj (c (p.2,q.2))) ∂μ.prod μ ∂μ.prod μ := by
  unfold cycle overlap
  apply integral_congr_ae
  filter_upwards with ⟨x,y⟩
  rw [glue_apply,glue_apply,← integral_conj]
  exact (integral_prod_mul (μ := μ) (ν := μ)
    (fun t => a (x,t) * conj (b (y,t)))
    (fun t => conj (d (x,t) * conj (c (y,t))))).symm

theorem cycle_exchange (a b c d : Sheet X) :
    cycle μ a b c d = cycle μ (transpose a) (transpose d) (transpose c) (transpose b) := by
  let f (p q : X × X) := (a (p.1,q.1) * conj (b (p.2,q.1))) *
    conj (d (p.1,q.2) * conj (c (p.2,q.2)))
  have h : Continuous f.uncurry := by unfold Function.uncurry f; fun_prop
  rw [cycle_eq,cycle_eq,integral_integral_swap_of_hasCompactSupport (f := f) h
    (HasCompactSupport.of_compactSpace _)]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  simp only [f,transpose_apply,map_mul,starRingEnd_self_apply]
  ring

theorem fourth_transpose (a : Sheet X) : fourth μ (transpose a) = fourth μ a := by
  have e := cycle_exchange μ a a a a
  rw [cycle_self,cycle_self] at e
  exact Complex.ofReal_injective e.symm

def realForm : WilsonChebyshev.Form C(X,ℝ) where
  pair :=
    { toFun := fun f =>
        { toFun := fun g => ∫ x, f x * g x ∂μ
          map_add' := by
            intro u v
            simp only [ContinuousMap.add_apply,mul_add]
            exact integral_add
              ((f.continuous.mul u.continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((f.continuous.mul v.continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
          map_smul' := by
            intro r g
            simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (f _) r,
              integral_const_mul,RingHom.id_apply] }
      map_add' := by
        intro f g
        ext u
        simp only [ContinuousMap.add_apply,add_mul,LinearMap.coe_mk,AddHom.coe_mk,
          LinearMap.add_apply]
        exact integral_add
          ((f.continuous.mul u.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((g.continuous.mul u.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro r f
        ext u
        simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
          LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply] }
  symm := by
    intro a b
    change (∫ x, a x * b x ∂μ) = ∫ x, b x * a x ∂μ
    simp only [mul_comm]
  nonneg := fun a => integral_nonneg fun _ => mul_self_nonneg _

theorem overlap_bound (a b : Sheet X) :
    ‖overlap μ a b‖^2 ≤ squareSize μ a * squareSize μ b := by
  let f : C(X × X,ℝ) := ⟨fun p => ‖a p‖,a.continuous.norm⟩
  let g : C(X × X,ℝ) := ⟨fun p => ‖b p‖,b.continuous.norm⟩
  have l : ‖overlap μ a b‖ ≤ ∫ p, f p * g p ∂μ.prod μ := by
    have e := norm_integral_le_integral_norm (μ := μ.prod μ) (fun p => a p * conj (b p))
    simp only [norm_mul,RCLike.norm_conj] at e
    exact e
  exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans (by
    simp only [squareSize, sq (‖_‖)]
    exact (realForm (μ.prod μ)).square f g)

theorem glue_bound (a b : Sheet X) :
    squareSize μ (glue μ a b) ^ 2 ≤ fourth μ a * fourth μ b := by
  have e := cycle_exchange μ a b b a
  unfold cycle at e
  rw [overlap_self] at e
  have t := overlap_bound μ (glue μ (transpose a) (transpose a))
    (glue μ (transpose b) (transpose b))
  rw [← e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (squareSize_nonneg μ _)] at t
  change _ ≤ fourth μ (transpose a) * fourth μ (transpose b) at t
  rwa [fourth_transpose,fourth_transpose] at t

theorem cycle_bound (a b c d : Sheet X) :
    ‖cycle μ a b c d‖^4 ≤ fourth μ a * fourth μ b * fourth μ c * fourth μ d := by
  have h := overlap_bound μ (glue μ a b) (glue μ d c)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul (glue_bound μ a b) (glue_bound μ d c) (sq_nonneg _)
    (mul_nonneg (fourth_nonneg μ a) (fourth_nonneg μ b))).trans_eq (by ring)

def replicas (a b : Sheet X) : Sheet (X × X) :=
  ⟨fun p => a (p.1.1,p.2.1) * b (p.1.2,p.2.2), by fun_prop⟩

def exchange (a : Sheet (X × X)) : Sheet (X × X) :=
  ⟨fun p => a (p.1,p.2.swap), by fun_prop⟩

theorem replicas_apply (a b : Sheet X) (x y : X × X) :
    replicas a b (x,y) = a (x.1,y.1) * b (x.2,y.2) := rfl

theorem exchange_apply (a : Sheet (X × X)) (x y : X × X) :
    exchange a (x,y) = a (x,y.swap) := rfl

theorem twice_exchange (a : Sheet (X × X)) : exchange (exchange a) = a := by
  ext ⟨x,y⟩
  rfl

theorem glue_replicas (a b c d : Sheet X) :
    glue (μ.prod μ) (replicas a b) (replicas c d) = replicas (glue μ a c) (glue μ b d) := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  rw [glue_apply,replicas_apply,glue_apply,glue_apply,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [replicas_apply,map_mul]
  ring

theorem glue_exchange (a b : Sheet (X × X)) :
    glue (μ.prod μ) (exchange a) (exchange b) = glue (μ.prod μ) a b := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  exact integral_prod_swap (μ := μ) (ν := μ) (fun t => a (x,t)*conj (b (y,t)))

theorem fourth_exchange (a : Sheet (X × X)) :
    fourth (μ.prod μ) (exchange a) = fourth (μ.prod μ) a := by
  rw [fourth,glue_exchange]
  rfl

theorem overlap_eq (a b : Sheet X) :
    overlap μ a b = ∫ x, ∫ y, a (x,y) * conj (b (x,y)) ∂μ ∂μ :=
  integral_prod _ ((a.continuous.mul b.continuous.star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem overlap_replicas (a b c d : Sheet X) :
    overlap (μ.prod μ) (replicas a b) (replicas c d) =
      overlap μ a c * overlap μ b d := by
  rw [overlap_eq,overlap_eq,overlap_eq,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [replicas_apply,map_mul]
  ring

theorem cycle_replicas (a b c d e f g h : Sheet X) :
    cycle (μ.prod μ) (replicas a b) (replicas c d) (replicas e f) (replicas g h) =
      cycle μ a c e g * cycle μ b d f h := by
  rw [cycle,glue_replicas,glue_replicas,overlap_replicas]
  rfl

theorem fourth_replicas (a b : Sheet X) :
    fourth (μ.prod μ) (replicas a b) = fourth μ a * fourth μ b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← cycle_self,← cycle_self,← cycle_self,cycle_replicas]

theorem overlap_crossed (a : Sheet X) :
    overlap (μ.prod μ) (replicas a a) (exchange (replicas a a)) = (fourth μ a : ℂ) := by
  rw [overlap_eq,← cycle_self,cycle_eq]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  simp only [replicas_apply,exchange_apply,Prod.fst_swap,Prod.snd_swap,map_mul,
    starRingEnd_self_apply]
  ring

theorem glue_integrable (a b : Sheet X) (x y : X) :
    Integrable (fun t => a (x,t) * conj (b (y,t))) μ :=
  (show Continuous (fun t => a (x,t) * conj (b (y,t))) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem glue_sub_left (a b c : Sheet X) :
    glue μ (a-b) c = glue μ a c - glue μ b c := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  simp only [glue_apply,ContinuousMap.sub_apply,sub_mul]
  exact integral_sub (glue_integrable μ a c x y) (glue_integrable μ b c x y)

theorem glue_sub_right (a b c : Sheet X) :
    glue μ a (b-c) = glue μ a b - glue μ a c := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  simp only [glue_apply,ContinuousMap.sub_apply,map_sub,mul_sub]
  exact integral_sub (glue_integrable μ a b x y) (glue_integrable μ a c x y)

theorem overlap_integrable (a b : Sheet X) :
    Integrable (fun p => a p * conj (b p)) (μ.prod μ) :=
  (show Continuous (fun p => a p * conj (b p)) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem overlap_sub_left (a b c : Sheet X) :
    overlap μ (a-b) c = overlap μ a c - overlap μ b c := by
  simp only [overlap,ContinuousMap.sub_apply,sub_mul]
  exact integral_sub (overlap_integrable μ a c) (overlap_integrable μ b c)

theorem overlap_sub_right (a b c : Sheet X) :
    overlap μ a (b-c) = overlap μ a b - overlap μ a c := by
  simp only [overlap,ContinuousMap.sub_apply,map_sub,mul_sub]
  exact integral_sub (overlap_integrable μ a b) (overlap_integrable μ a c)

theorem overlap_swap (a b : Sheet X) : overlap μ b a = conj (overlap μ a b) := by
  rw [overlap,overlap,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,starRingEnd_self_apply,mul_comm]

theorem cycle_sub_second (a b x c d : Sheet X) :
    cycle μ a (b-x) c d = cycle μ a b c d - cycle μ a x c d := by
  simp only [cycle,glue_sub_right,overlap_sub_left]

theorem cycle_sub_last (a b c d x : Sheet X) :
    cycle μ a b c (d-x) = cycle μ a b c d - cycle μ a b c x := by
  simp only [cycle,glue_sub_left,overlap_sub_right]

/-- The antisymmetric part of two independent copies of a sheet. -/
def difference (a : Sheet X) := replicas a a - exchange (replicas a a)

theorem glue_twisted (a b c : Sheet X) :
    glue (μ.prod μ) (replicas a b) (exchange (replicas c c)) =
      exchange (replicas (glue μ a c) (glue μ b c)) := by
  rw [← glue_replicas]
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  rw [glue_apply,exchange_apply,glue_apply]
  apply integral_congr_ae
  filter_upwards with t
  simp only [exchange_apply,replicas_apply,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (c _)]

theorem glue_difference (a : Sheet X) :
    glue (μ.prod μ) (difference a) (difference a) =
      difference (glue μ a a) - -difference (glue μ a a) := by
  unfold difference
  rw [glue_sub_left,glue_sub_right,glue_sub_right,glue_exchange,
    show glue (μ.prod μ) (exchange (replicas a a)) (replicas a a) =
      glue (μ.prod μ) (replicas a a) (exchange (replicas a a)) from by
        simpa only [twice_exchange] using
          glue_exchange μ (replicas a a) (exchange (replicas a a)),
    glue_twisted,glue_replicas,neg_sub]

theorem square_exchange (a : Sheet (X × X)) :
    squareSize (μ.prod μ) (exchange a) = squareSize (μ.prod μ) a := by
  apply Complex.ofReal_injective
  rw [← overlap_self,← overlap_self,overlap_eq,overlap_eq]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_prod_swap (μ := μ) (ν := μ) (fun y => a (x,y)*conj (a (x,y)))

theorem square_replicas (a b : Sheet X) :
    squareSize (μ.prod μ) (replicas a b) = squareSize μ a * squareSize μ b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← overlap_self,← overlap_self,← overlap_self,overlap_replicas]

theorem square_difference (a : Sheet X) :
    squareSize (μ.prod μ) (difference a) = 2 * ((squareSize μ a)^2 - fourth μ a) := by
  apply Complex.ofReal_injective
  rw [← overlap_self,difference,overlap_sub_left,overlap_sub_right,overlap_sub_right,
    overlap_swap _ (replicas a a) (exchange (replicas a a)),overlap_crossed,
    overlap_self,overlap_self,square_exchange,square_replicas,Complex.conj_ofReal]
  push_cast
  ring

theorem square_twice (a : Sheet X) :
    squareSize μ (a - -a) = 4 * squareSize μ a := by
  have e : a - -a = (2:ℂ) • a := by rw [sub_neg_eq_add,two_smul]
  unfold squareSize
  rw [e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.smul_apply,norm_smul,Complex.norm_ofNat]
  ring

/-- The fourth power of the two-copy determinant is exactly eight
times the difference of the two ways of closing the cylinders. -/
theorem fourth_difference (a : Sheet X) :
    fourth (μ.prod μ) (difference a) = 8 * ((fourth μ a)^2 - fourth μ (glue μ a a)) := by
  rw [fourth,glue_difference,square_twice,square_difference]
  unfold fourth
  ring

theorem doubled_bound (a : Sheet X) : fourth μ (glue μ a a) ≤ (fourth μ a)^2 := by
  have h := fourth_nonneg (μ.prod μ) (difference a)
  rw [fourth_difference] at h
  linarith only [h]

theorem glue_twisted_first (a b c : Sheet X) :
    glue (μ.prod μ) (exchange (replicas a a)) (replicas b c) =
      exchange (replicas (glue μ a c) (glue μ a b)) := by
  rw [← glue_replicas]
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  rw [glue_apply,exchange_apply,glue_apply]
  rw [← integral_prod_swap (μ := μ) (ν := μ) (fun t =>
    exchange (replicas a a) (x,t) * conj (replicas b c (y,t)))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [exchange_apply,replicas_apply,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (b _)]

theorem overlap_exchange (a b : Sheet (X × X)) :
    overlap (μ.prod μ) (exchange a) (exchange b) = overlap (μ.prod μ) a b := by
  rw [overlap_eq,overlap_eq]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_prod_swap (μ := μ) (ν := μ) (fun y => a (x,y)*conj (b (x,y)))

theorem crossed_mean (a f g : Sheet X) :
    cycle (μ.prod μ) (replicas f a) (exchange (replicas a a))
        (replicas g a) (exchange (replicas a a)) =
      cycle μ f a a a * cycle μ a a g a := by
  rw [cycle,glue_twisted,glue_twisted_first,overlap_exchange,overlap_replicas]
  rfl

/-- Exchanging two connections puts the insertions on different
replicas. Subtract the intermediate term, with just one exchange. -/
theorem two_cuts (a f g : Sheet X) :
    cycle μ f a g a * (fourth μ a : ℂ) - cycle μ f a a a * cycle μ a a g a =
      cycle (μ.prod μ) (replicas f a) (difference a) (replicas g a) (replicas a a) +
      cycle (μ.prod μ) (replicas f a) (exchange (replicas a a)) (replicas g a) (difference a) := by
  rw [difference,cycle_sub_second,cycle_sub_last,cycle_replicas,cycle_self,crossed_mean]
  ring

theorem add_fourth {x y : ℂ} {r : ℝ} (hx : ‖x‖^4 ≤ r) (hy : ‖y‖^4 ≤ r) :
    ‖x+y‖^4 ≤ 16 * r := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 4).trans ?_
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact (pow_le_pow_left₀ (by positivity) (add_le_add_left h ‖y‖) 4).trans
      (by linarith only [hy])
  · exact (pow_le_pow_left₀ (by positivity) (add_le_add_right h ‖x‖) 4).trans
      (by linarith only [hx])

theorem unnormalized (a f g : Sheet X) :
    ‖cycle μ f a g a * (fourth μ a : ℂ) - cycle μ f a a a * cycle μ a a g a‖ ^ 4 ≤
      128 * fourth μ f * fourth μ g * (fourth μ a)^4 *
        ((fourth μ a)^2 - fourth μ (glue μ a a)) := by
  rw [two_cuts]
  apply le_trans (b := 16 * (fourth μ f * fourth μ g * (fourth μ a)^4 *
    (8 * ((fourth μ a)^2 - fourth μ (glue μ a a)))))
  · apply add_fourth
    · apply (cycle_bound _ _ _ _ _).trans_eq
      rw [fourth_difference,fourth_replicas,fourth_replicas,fourth_replicas]
      ring
    · apply (cycle_bound _ _ _ _ _).trans_eq
      rw [fourth_exchange,fourth_difference,fourth_replicas,fourth_replicas,fourth_replicas]
      ring
  exact le_of_eq (by ring)

def deficit (a : Sheet X) := 1 - fourth μ (glue μ a a) / (fourth μ a)^2

theorem deficit_nonneg (a : Sheet X) (p : 0 < fourth μ a) : 0 ≤ deficit μ a :=
  sub_nonneg.mpr ((div_le_one (by positivity)).mpr (doubled_bound μ a))

theorem deficit_le_one (a : Sheet X) : deficit μ a ≤ 1 :=
  sub_le_self _ (div_nonneg (fourth_nonneg _ _) (sq_nonneg _))

/-- Fourth moment bound in the normalized law. No lower bound or
spacing assumption on the spectrum of the kernel is used. -/
theorem connected (a f g : Sheet X) (p : 0 < fourth μ a) :
    ‖cycle μ f a g a / (fourth μ a : ℂ) -
      (cycle μ f a a a / (fourth μ a : ℂ)) * (cycle μ a a g a / (fourth μ a : ℂ))‖ ^ 4 ≤
      128 * (fourth μ f / fourth μ a) * (fourth μ g / fourth μ a) * deficit μ a := by
  have n : (fourth μ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have e (x y z : ℂ) :
      x / (fourth μ a : ℂ) - y / (fourth μ a : ℂ) * (z / (fourth μ a : ℂ)) =
      (x * (fourth μ a : ℂ) - y*z) / (fourth μ a : ℂ)^2 := by field_simp
  rw [e,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (unnormalized μ a f g).trans_eq
  unfold deficit
  field_simp
  <;> ring

theorem centered (a f g : Sheet X) (p : 0 < fourth μ a) (h : cycle μ f a a a = 0) :
    ‖cycle μ f a g a / (fourth μ a : ℂ)‖ ^ 4 ≤
      128 * (fourth μ f / fourth μ a) * (fourth μ g / fourth μ a) * deficit μ a := by
  simpa only [h,zero_div,zero_mul,sub_zero] using connected μ a f g p

end
end FromAxioms.WilsonPurity
