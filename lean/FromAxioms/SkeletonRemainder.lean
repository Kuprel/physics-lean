import FromAxioms.SkeletonBound

/-!
# Domination by the original interacting covariance

The right derivative suffices on each ray. Increase the local
quadratic penalties one site at a time.
-/
namespace FromAxioms.MassMonotonicity
open QuarticLattice Finset MassComparison SkeletonBound
noncomputable section
variable {n : ℕ} {m : ℝ} {a c r : Site n → ℝ} (S : System m a c)

theorem ray (hr : 0 ≤ r) (i j k : Site n) {t : ℝ} (ht : 0 ≤ t) :
    S.D j k (inc r i t) ≤ S.D j k r := by
  let f (s : ℝ) := S.D j k (inc r i s)
  have cont : ContinuousOn f (Set.Icc 0 t) := by
    apply (S.contD j k).comp (f := inc r i)
    · apply Continuous.continuousOn
      apply continuous_pi
      intro b
      unfold inc
      split <;> fun_prop
    exact fun x hx => raised hr i hx.1
  have d (x : ℝ) (hx : x ∈ Set.Ico 0 t) :
      HasDerivWithinAt f (S.slope i j k (inc r i x)) (Set.Ici x) x := by
    have u := S.diff _ (raised hr i hx.1) i j k
    unfold Step at u
    have p : HasDerivWithinAt (fun s => s-x) 1 (Set.Ici x) x :=
      ((hasDerivAt_id' x).sub_const x).hasDerivWithinAt
    have q : Set.MapsTo (fun s => s-x) (Set.Ici x) (Set.Ici 0) :=
      fun y h => sub_nonneg.mpr (show x ≤ y from h)
    have b := HasDerivWithinAt.comp x (h := fun s => s-x)
      (h₂ := fun y => S.D j k (inc (inc r i x) i y))
      (h₂' := S.slope i j k (inc r i x)) (by rw [sub_self]; exact u) p q
    have e (s : ℝ) : inc (inc r i x) i (s-x) = inc r i s := by
      ext y
      unfold inc
      split <;> ring
    simp only [Function.comp_def,e,mul_one] at b
    exact b
  exact image_le_of_deriv_right_le_deriv_boundary cont d
    (B := fun _ => S.D j k r) (B' := fun _ => 0) (by simp [f]) continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
    (fun _ h => S.falling (raised hr i h.1) i j k) (show t ∈ Set.Icc 0 t from ⟨ht,le_rfl⟩)

theorem decrease (hr : 0 ≤ r) (j k : Site n) : S.D j k r ≤ S.D j k 0 := by
  let f (s : Finset (Site n)) (i) := if i ∈ s then r i else 0
  have b (s : Finset (Site n)) : S.D j k (f s) ≤ S.D j k 0 := by
    induction s using Finset.induction_on with
    | empty => simp [f,Pi.zero_def]
    | @insert i s hi h =>
      have p : 0 ≤ f s := by
        intro x
        change 0 ≤ if x ∈ s then r x else 0
        split
        · exact hr x
        · exact le_rfl
      have e : f (insert i s) = inc (f s) i (r i) := by
        ext x
        by_cases hx : x = i
        · subst x; simp [inc,f,hi]
        simp [inc,f,hx]
      rw [e]
      exact (ray S p i j k (hr i)).trans h
  simpa only [f,mem_univ,if_true] using b univ

end
end FromAxioms.MassMonotonicity

/-!
# A remainder estimate for the connected four-point function

Compare the exact deficit with its leading tree diagram. Two errors
enter the comparison. The derivative of a covariance differs from its
Gaussian contraction by a repeated-site deficit, and each of the three
outgoing propagators in the tree varies with the local mass.
-/
namespace FromAxioms.SkeletonRemainder
open QuarticLattice SkeletonBound MassComparison TreeMajorant MassMonotonicity Finset
noncomputable section
variable {n : ℕ} {m : ℝ} {a c r : Site n → ℝ} (S : System m a c)

def link (i j k z : Site n) (r : Site n → ℝ) :=
  a z * S.D i z r ^ 2 * S.D z j r * S.D z k r

def bubble (i j k : Site n) (r : Site n → ℝ) :=
  ∑ z, link S i j k z r

def terms (i j k l : Site n) (r : Site n → ℝ) :=
  S.Q i j r*bubble S i k l r + S.Q i k r*bubble S i l j r + S.Q i l r*bubble S i j k r

theorem sharp (hr : 0 ≤ r) (i j k : Site n) :
    S.slope i j k r ≤ -(2*S.D i j r*S.D i k r) + 6*bubble S i j k r := by
  have h := TreeMajorant.bound S i j k i hr
  have e : tree S i j k i r = S.Z r * (6*bubble S i j k r) := by
    unfold tree bubble
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [vertex,link,S.norm r hr i z,S.symm z i]
    ring
  rw [e] at h
  unfold System.K System.split at h
  rw [S.symm k i,S.norm r hr i j,S.norm r hr i k] at h
  rw [System.slope,div_le_iff₀ (S.pos _ hr)]
  linarith only [h]

theorem loss (hr : 0 ≤ r) (i j k l : Site n) :
    S.Z r * vertex S j k l i r - S.forcing i j k l r ≤ 6*a i*terms S i j k l r := by
  have p (b d e) := mul_le_mul_of_nonneg_left (sharp S hr i d e)
    (mul_nonneg (S.coeff i) (S.positive hr i b))
  have x := p j k l
  have y := p k l j
  have z := p l j k
  unfold System.forcing vertex terms
  simp only [S.norm r hr] at x y z ⊢
  linarith only [x,y,z]

def part (i j k l z : Site n) (r : Site n → ℝ) :=
  S.Q i j r*link S i k l z r + S.Q i k r*link S i l j z r + S.Q i l r*link S i j k z r

theorem chain (hr : 0 ≤ r) (i j k l z : Site n) :
    ∃ d, Step r i (vertex S j k l z) d ∧
      -(S.Q i z r * d) ≤ 12 * part S i j k l z r := by
  have h (b) : Step r i (S.D z b) (S.slope i z b r) := S.diff _ hr i z b
  have t := ((((HasDerivWithinAt.const_mul (6*a z) (h j)).mul (h k))).mul (h l))
  simp only [Pi.mul_apply,base] at t
  refine ⟨_,t,?_⟩
  have p (b d e) := mul_le_mul_of_nonneg_left (S.sandwich hr i z b)
    (mul_nonneg (mul_nonneg (mul_nonneg (S.positive hr i z) (S.coeff z))
      (S.first _ hr z d)) (S.first _ hr z e))
  have x := p j k l
  have y := p k l j
  have w := p l j k
  unfold part link
  simp only [S.norm r hr] at x y w ⊢
  linarith only [x,y,w]

theorem source (hr : 0 ≤ r) (i j k l : Site n) :
    ∃ v, Acts m a c i r (fun z s => tree S j k l z s - S.K j k l z s) v ∧
      v ≤ 18*a i*terms S i j k l r := by
  choose d h b using chain S hr i j k l
  have v := Acts.sum (U := fun z x s => S.Q x z s * vertex S j k l z s)
    (v := fun z => δ i z*S.Z r*vertex S j k l z r - a i*S.Q i z r*d z)
    (m := m) (a := a) (c := c) (i := i) (r := r) (fun z => (S.linear r hr i z).mul (h z))
  refine ⟨_,v.sub (S.equation hr i j k l),?_⟩
  rw [sum_sub_distrib,show (∑ z, δ i z*S.Z r*vertex S j k l z r) =
    S.Z r*vertex S j k l i r by simp [δ,Pi.single_apply,ite_mul]]
  have q := sum_le_sum (s := univ) (fun z _ => b z)
  rw [sum_neg_distrib,← mul_sum] at q
  have e : ∑ z, part S i j k l z r = terms S i j k l r := by
    simp only [part,terms,bubble,sum_add_distrib,mul_sum]
  rw [e] at q
  simp_rw [mul_assoc (a i) (S.Q i _ r),← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left q (S.coeff i),loss S hr i j k l]

theorem above (j k l : Site n) :
    ∃ M, ∀ i r, 0 ≤ r → tree S j k l i r ≤ M := by
  obtain ⟨A,b⟩ := S.finite
  refine ⟨∑ z, 6*a z*A*S.D z k 0*S.D z l 0,fun i r hr => ?_⟩
  apply sum_le_sum
  intro z _
  have f : 0 ≤ 6*a z := mul_nonneg (by norm_num) (S.coeff z)
  have w := (S.cov r hr i z z j).trans (b i z z j r hr)
  have p := mul_nonneg (S.positive hr i z) (S.first _ hr z j)
  have h := mul_le_mul_of_nonneg_left w f
  unfold vertex
  rw [show S.Q i z r*(6*a z*S.D z j r*S.D z k r*S.D z l r) =
    6*a z*(S.Q i z r*S.D z j r)*S.D z k r*S.D z l r by ring]
  exact mul_le_mul (mul_le_mul h (decrease S hr z k) (S.first _ hr _ _) ((mul_nonneg f p).trans h))
    (decrease S hr z l) (S.first _ hr _ _) (mul_nonneg ((mul_nonneg f p).trans h)
      (S.first _ le_rfl _ _))

def potential (f : Site n → ℝ) : Field n := fun i r => ∑ z, S.Q i z r * f z

theorem poisson (f : Site n → ℝ) (i : Site n) (hr : 0 ≤ r) :
    Acts m a c i r (potential S f) (S.Z r * f i) := by
  have w (z) : Acts m a c i r (fun x s => S.Q x z s * f z) (δ i z*S.Z r*f z) := by
    have d : Step r i (fun _ => f z) 0 := (hasDerivAt_const _ _).hasDerivWithinAt
    simpa only [mul_zero,sub_zero] using (S.linear r hr i z).mul d
  have t := Acts.sum (U := fun z x s => S.Q x z s * f z)
    (v := fun z => δ i z*S.Z r*f z) (i := i) (r := r) w
  simp only [δ,Pi.single_apply,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true] at t
  exact t

/-- A positive source bounds the error by a single convolution. -/
theorem lower (j k l : Site n) {f : Site n → ℝ} (hp : 0 ≤ f)
    (b : ∀ i r, 0 ≤ r → 18*a i*terms S i j k l r ≤ S.Z r*f i)
    (i : Site n) (hr : 0 ≤ r) :
    tree S j k l i r - S.K j k l i r ≤ potential S f i r := by
  apply sub_nonpos.mp
  obtain ⟨M,u⟩ := above S j k l
  refine comparison (F := fun x s => tree S j k l x s - S.K j k l x s - potential S f x s)
    S.mass S.coeff S.wick ?_ (M := M) ?_ ?_ i r hr
  · intro x
    apply ContinuousOn.sub _ (continuousOn_finsetSum _
      (fun z _ => (S.contQ x z).mul continuousOn_const))
    apply ContinuousOn.sub _ (S.cont j k l x)
    exact continuousOn_finsetSum _ fun z _ => (S.contQ x z).mul
      (((continuousOn_const.mul (S.contD z j)).mul (S.contD z k)).mul (S.contD z l))
  · intro x s hs
    have p : 0 ≤ potential S f x s :=
      sum_nonneg fun z _ => mul_nonneg (S.positive hs x z) (hp z)
    exact (sub_le_self _ p).trans ((sub_le_self _ (S.lebowitz j k l x hs)).trans (u x s hs))
  intro x s hs
  obtain ⟨v,h,p⟩ := source S hs x j k l
  exact (h.sub (poisson S f x hs)).nonpos (sub_nonpos.mpr (p.trans (b x s hs)))

end
end FromAxioms.SkeletonRemainder
