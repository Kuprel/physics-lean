import FromAxioms.LatticeGriffiths

/-!
# Positive covariance of quadratic observables

Rotate two independent copies of the free law through π/4. For a
sum of even one-site potentials, the new weight is even in every
coordinate of each copy separately. Two sign averages therefore
give the second Griffiths inequality for every pair of quadratic
monomials. The sign argument imposes no restriction on the coupling.
-/
namespace FromAxioms.SecondGriffiths
open MeasureTheory ProbabilityTheory StableTilt QuarticGibbs QuarticLattice Real
open SpinSigns (Flips bit turn edge)
noncomputable section
variable {n : ℕ} {m : ℝ}

def pair (i j : Site n) (x : Space n) := x i * x j

theorem obs (m : ℝ) (i j : Site n) : Observable (law n m) (pair i j) :=
  (dual _ ((grid n m).field i)).mul (dual _ ((grid n m).field j))

theorem sign (hm : 0 < m) {H : Space n → ℝ} (c : Continuous H)
    (hp : ∀ x, 0 ≤ H x) {B : ℝ} (b : ∀ x, H x ≤ B)
    (h : ∀ s x, H (turn s x) = H x) (i j : Site n) :
    0 ≤ ∫ x, pair i j x * H x ∂law n m := by
  have o : Observable (law n m) H :=
    ⟨c,fun _ _ => MemLp.of_bound c.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
      rw [norm_of_nonneg (hp x)]; exact b x)⟩
  have v : Stable (law n m) (fun _ => 0) :=
    ⟨Observable.const _ _,0,le_rfl,fun _ => by simp⟩
  rw [← at_zero _ (fun _ => 0)]
  apply LatticeGriffiths.first hm le_rfl v (fun _ _ => rfl) ((obs m i j).mul o)
    (fun x hx => mul_nonneg (mul_nonneg (hx _) (hx _)) (hp x)) (edge i j) (SpinSigns.hom _ _)
  intro s x
  rw [h]
  simp only [pair,turn,WithLp.ofLp_toLp,edge]
  ring

structure EvenWeight (n : ℕ) (K : Space n × Space n → ℝ) : Prop where
  cont : Continuous K
  pos : ∀ z, 0 ≤ K z
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, K z ≤ B
  left : ∀ s x y, K (turn s x,y) = K (x,y)
  right : ∀ s x y, K (x,turn s y) = K (x,y)

def term (K : Space n × Space n → ℝ) (i j k l : Site n) (z : Space n × Space n) :=
  pair i j z.1 * pair k l z.2 * K z

variable {K : Space n × Space n → ℝ}

theorem int (m : ℝ) (g : EvenWeight n K) (i j k l : Site n) :
    Integrable (term K i j k l) ((law n m).prod (law n m)) := by
  obtain ⟨B,_,hB⟩ := g.bound
  exact ((obs m i j).int.mul_prod (obs m k l).int).mul_bdd (c := B)
    g.cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [norm_of_nonneg (g.pos z)]; exact hB z)

theorem double (hm : 0 < m) (g : EvenWeight n K) (i j k l : Site n) :
    0 ≤ ∫ z, term K i j k l z ∂(law n m).prod (law n m) := by
  let H (x : Space n) := ∫ y, pair k l y * K (x,y) ∂law n m
  obtain ⟨B,hb,hB⟩ := g.bound
  have b (x y) : ‖pair k l y * K (x,y)‖ ≤ ‖pair k l y‖ * B := by
    rw [norm_mul,norm_of_nonneg (g.pos _)]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hc := g.cont
  have p := (obs m k l).cont
  have h : Continuous H := by
    apply continuous_of_dominated (bound := fun y => ‖pair k l y‖ * B)
    · intro x
      exact (p.mul (hc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact fun x => Filter.Eventually.of_forall (b x)
    · exact (obs m k l).int.norm.mul_const _
    · exact Filter.Eventually.of_forall fun y =>
        continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))
  have a (x) : 0 ≤ H x := sign hm
    (show Continuous fun y => K (x,y) from hc.comp (continuous_const.prodMk continuous_id))
    (fun _ => g.pos _) (fun _ => hB _) (fun s y => g.right s x y) k l
  have d (x) : H x ≤ ∫ y, ‖pair k l y‖ * B ∂law n m :=
    (le_abs_self _).trans (norm_integral_le_of_norm_le ((obs m k l).int.norm.mul_const _)
      (Filter.Eventually.of_forall (b x)))
  have r (s x) : H (turn s x) = H x := by simp only [H,g.left]
  rw [integral_prod _ (int m g i j k l)]
  simp only [term,mul_assoc,integral_const_mul]
  exact sign hm h a d r i j


variable {V : Space n → ℝ}

def rotate (n : ℕ) : Space n × Space n →L[ℝ] Space n × Space n :=
  ContinuousLinearMap.rotation (π/4)

theorem invariant (m : ℝ) :
    MeasurePreserving (rotate n) ((law n m).prod (law n m)) ((law n m).prod (law n m)) :=
  ⟨(rotate _).measurable, IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero
    (centered n m) _⟩

def weight (V : Space n → ℝ) (z : Space n × Space n) :=
  exp (-(V (rotate n z).1 + V (rotate n z).2))

def Sitewise (V : Space n → ℝ) : Prop := ∃ g : Site n → ℝ → ℝ,
  (∀ i a, g i (-a) = g i a) ∧ ∀ x, V x = ∑ i, g i (x i)

theorem even (h : Stable (law n m) V) (site : Sitewise V) : EvenWeight n (weight V) := by
  have c := h.cont
  obtain ⟨B,_,b⟩ := h.bound
  obtain ⟨g,r,e⟩ := site
  have f (z : Space n × Space n) : weight V z = exp (-∑ i,
      (g i ((√2/2)*(z.1 i) + (√2/2)*(z.2 i)) +
        g i (-(√2/2)*(z.1 i) + (√2/2)*(z.2 i)))) := by
    simp only [weight,e,rotate,ContinuousLinearMap.rotation_apply,sin_pi_div_four,
      cos_pi_div_four,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  refine ⟨by unfold weight; fun_prop,fun z => (exp_pos _).le,
    ⟨exp (B+B),(exp_pos _).le,fun z => exp_le_exp.mpr (by
      linarith only [b (rotate n z).1,b (rotate n z).2])⟩,?_,?_⟩
  · intro s x y
    rw [f,f]
    apply congrArg (fun a => exp (-a))
    apply Finset.sum_congr rfl
    intro i _
    rcases SpinSigns.both (s i) with h|h <;>
      simp only [turn,WithLp.ofLp_toLp,h,one_mul,neg_mul,mul_neg,neg_neg]
    exact add_comm _ _
  · intro s x y
    rw [f,f]
    apply congrArg (fun a => exp (-a))
    apply Finset.sum_congr rfl
    intro i _
    rcases SpinSigns.both (s i) with h|h <;>
      simp only [turn,WithLp.ofLp_toLp,h,one_mul,neg_mul,mul_neg]
    rw [add_comm,← r i (-(√2/2*x i) + -(√2/2*y i)),← r i (√2/2*x i + -(√2/2*y i))]
    simp only [neg_add,neg_neg]

theorem diff (i j : Site n) (z : Space n × Space n) :
    pair i j (rotate n z).1 - pair i j (rotate n z).2 =
      z.1 i * z.2 j + z.1 j * z.2 i := by
  simp only [pair,rotate,ContinuousLinearMap.rotation_apply,sin_pi_div_four,cos_pi_div_four,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have q := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (z.1 i*z.2 j + z.1 j*z.2 i)/2 * q

def contrast (V : Space n → ℝ) (F G : Space n → ℝ) (z : Space n × Space n) :=
  (F z.1-F z.2)*(G z.1-G z.2)*exp (-(V z.1+V z.2))

theorem rotated (hm : 0 < m) (h : Stable (law n m) V) (site : Sitewise V)
    (i j k l : Site n) :
    0 ≤ ∫ z, contrast V (pair i j) (pair k l) z ∂(law n m).prod (law n m) := by
  have c := h.cont
  have v := even h site
  have f : Continuous (contrast V (pair i j) (pair k l)) := by unfold contrast pair; fun_prop
  have p := invariant (n := n) m
  have r := integral_map (μ := (law n m).prod (law n m)) p.measurable.aemeasurable
    f.aestronglyMeasurable
  rw [p.map_eq] at r
  let t := term (weight V)
  have e (z : Space n × Space n) : contrast V (pair i j) (pair k l) (rotate n z) =
      t i k j l z + t i l j k z + t j k i l z + t j l i k z := by
    rw [contrast,diff,diff]
    unfold t term pair weight
    ring
  rw [r]
  simp_rw [e]
  rw [integral_add (((int m v i k j l).fun_add (int m v i l j k)).fun_add (int m v j k i l))
    (int m v j l i k),integral_add ((int m v i k j l).fun_add (int m v i l j k)) (int m v j k i l),
    integral_add (int m v i k j l) (int m v i l j k)]
  exact add_nonneg (add_nonneg (add_nonneg (double hm v _ _ _ _) (double hm v _ _ _ _))
    (double hm v _ _ _ _)) (double hm v _ _ _ _)



theorem covariance (h : Stable (law n m) V)
    {F G : Space n → ℝ} (f : Observable (law n m) F) (g : Observable (law n m) G)
    (r : 0 ≤ ∫ z, contrast V F G z ∂(law n m).prod (law n m)) :
    mean (law n m) V F 1 * mean (law n m) V G 1 ≤
      mean (law n m) V (fun x => F x * G x) 1 := by
  let U (A : Space n → ℝ) (x : Space n) := A x * exp (-1 * V x)
  let O : Space n → ℝ := fun _ => 1
  let A := fun x => F x * G x
  have e (z : Space n × Space n) : contrast V F G z =
      U A z.1*U O z.2 + U O z.1*U A z.2 -
        (U F z.1*U G z.2 + U G z.1*U F z.2) := by
    simp only [U,O,A,contrast,neg_add,exp_add,neg_one_mul]
    ring
  have u : Integrable (U A) (law n m) := h.weighted (f.mul g) zero_le_one
  have o : Integrable (U O) (law n m) := h.weighted (Observable.const _ _) zero_le_one
  have a : Integrable (U F) (law n m) := h.weighted f zero_le_one
  have b : Integrable (U G) (law n m) := h.weighted g zero_le_one
  simp_rw [e] at r
  rw [integral_sub ((u.mul_prod o).fun_add (o.mul_prod u)) ((a.mul_prod b).fun_add (b.mul_prod a)),
    integral_add (u.mul_prod o) (o.mul_prod u),integral_add (a.mul_prod b) (b.mul_prod a),
    integral_prod_mul,integral_prod_mul,integral_prod_mul,integral_prod_mul] at r
  have p := h.partition zero_le_one
  unfold mean
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos p p) p]
  unfold raw
  unfold U O A at r
  unfold raw at p
  linarith only [mul_le_mul_of_nonneg_right r p.le]

theorem second (hm : 0 < m) (h : Stable (law n m) V) (site : Sitewise V)
    (i j k l : Site n) :
    mean (law n m) V (pair i j) 1 * mean (law n m) V (pair k l) 1 ≤
      mean (law n m) V (fun x => pair i j x * pair k l x) 1 :=
  covariance h (obs m i j) (obs m k l) (rotated hm h site i j k l)


end
end FromAxioms.SecondGriffiths
