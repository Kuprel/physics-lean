import FromAxioms.ScalarClustering

/-!
# A comparison principle for the unnormalized field equations

Increasing the local quadratic potential differentiates a moment into
a higher moment. The resulting first-order system runs on an unbounded
orthant. A positive integrating factor absorbs the negative Wick mass
near each face and decays at infinity. Only an upper bound is needed.
-/
namespace FromAxioms.MassComparison
open Real Filter Set Finset QuarticLattice MassiveGreen Matrix
open scoped Topology
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def inc (r : I → ℝ) (i : I) (s : ℝ) (j : I) := r j + if j = i then s else 0

omit [Fintype I] in
@[simp] theorem base (r : I → ℝ) (i : I) : inc r i 0 = r := by ext; simp [inc]

omit [Fintype I] in
theorem raised {r : I → ℝ} {s : ℝ} (hr : 0 ≤ r) (i : I) (hs : 0 ≤ s) :
    0 ≤ inc r i s := by
  intro j
  exact add_nonneg (hr j) (by split <;> first | assumption | exact le_rfl)

def Step (r : I → ℝ) (i : I) (F : (I → ℝ) → ℝ) (d : ℝ) : Prop :=
  HasDerivWithinAt (fun s => F (inc r i s)) d (Ici 0) 0

def cost (A : I → ℝ) (r : I → ℝ) := ∑ i, (r i + A i / (1 + r i))

omit [DecidableEq I] in
theorem grow {A r : I → ℝ} (ha : 0 ≤ A) (hr : 0 ≤ r) (i : I) : r i ≤ cost A r := by
  have p (j : I) : 0 ≤ A j / (1 + r j) := div_nonneg (ha j) (add_nonneg zero_le_one (hr j))
  exact (le_add_of_nonneg_right (p i)).trans
    (single_le_sum (f := fun j => r j + A j / (1 + r j))
      (fun j _ => add_nonneg (hr j) (p j)) (mem_univ i))

theorem slope_cost (A : I → ℝ) {r : I → ℝ} (hr : 0 ≤ r) (i : I) :
    Step r i (cost A) (1 - A i / (1 + r i)^2) := by
  have eq (s : ℝ) : cost A (inc r i s) =
      cost A r - (r i + A i / (1+r i)) +
        (r i + s + A i / (1+(r i+s))) := by
    unfold cost
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => r j + _) (mem_univ i)]
    have e : ∑ j ∈ univ.erase i, (inc r i s j + A j / (1 + inc r i s j)) =
        ∑ j ∈ univ.erase i, (r j + A j / (1 + r j)) :=
      sum_congr rfl fun j hj => by simp [inc,(mem_erase.mp hj).1]
    rw [e]
    simp only [inc,if_true]
    ring
  unfold Step
  simp_rw [eq]
  have h := (hasDerivAt_id' (0:ℝ)).const_add (r i)
  have k := (h.add ((hasDerivAt_const (0:ℝ) (A i)).div (h.const_add 1)
    (by simpa using (add_pos_of_pos_of_nonneg zero_lt_one (hr i)).ne'))).const_add
      (cost A r - (r i + A i / (1+r i)))
  simpa [sub_eq_add_neg,neg_div] using k.hasDerivWithinAt (s := Ici 0)

theorem at_peak {r A : I → ℝ} (hr : 0 ≤ r) {i : I} {F : (I → ℝ) → ℝ} {d : ℝ}
    (h : Step r i F d)
    (p : ∀ u, 0 ≤ u → F u * exp (-cost A u) ≤ F r * exp (-cost A r)) :
    d ≤ (1 - A i / (1+r i)^2) * F r := by
  have v := slope_cost A hr i
  unfold Step at h v
  have w := h.mul v.neg.exp
  rw [hasDerivWithinAt_iff_tendsto_slope,show Ici (0:ℝ) \ {0} = Set.Ioi 0 by
    ext; simp [lt_iff_le_and_ne,ne_comm]] at w
  have y := le_of_tendsto w (b := 0) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field,Pi.mul_apply,Pi.neg_apply,base,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (p _ (raised hr i (le_of_lt hs))))
      (le_of_lt hs))
  simp only [Pi.neg_apply,base] at y
  apply le_of_mul_le_mul_right _ (exp_pos (-cost A r))
  linarith only [y]

omit [DecidableEq I] in
theorem peak {A : I → ℝ} (ha : 0 ≤ A) {F : I → (I → ℝ) → ℝ}
    (c : ∀ i, ContinuousOn (F i) (Set.Ici 0))
    {M : ℝ} (b : ∀ i r, 0 ≤ r → F i r ≤ M)
    {j : I} {u : I → ℝ} (hu : 0 ≤ u) (p : 0 < F j u) :
    ∃ i r, 0 ≤ r ∧ 0 < F i r ∧ ∀ k v, 0 ≤ v →
      F k v * exp (-cost A v) ≤ F i r * exp (-cost A r) := by
  let H := fun i r => F i r * exp (-cost A r)
  have hp : 0 < H j u := mul_pos p (exp_pos _)
  let R := M / H j u
  have pos : 0 ≤ R := (div_pos (p.trans_le (b j u hu)) hp).le
  have small (i : I) (v : I → ℝ) (hv : 0 ≤ v) (h : H j u ≤ H i v) (k : I) :
      v k ≤ R := by
    unfold H at h
    rw [exp_neg (cost A v),← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h
    apply (grow ha hv k).trans
    apply le_div_iff₀ hp |>.mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp (cost A v))) hp.le).trans (h.trans (b i v hv))
  let K := Set.Icc (0 : I → ℝ) (fun _ => R)
  have cl (i : I) : ContinuousOn (H i) K := by
    apply ((c i).mono Set.Icc_subset_Ici_self).mul
    apply ContinuousOn.rexp
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro k _
    exact (continuous_apply k).continuousOn.add
      (continuousOn_const.div (continuousOn_const.add (continuous_apply k).continuousOn)
        (fun v hv => (add_pos_of_pos_of_nonneg zero_lt_one (hv.1 k)).ne'))
  have ex (i : I) := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0,le_rfl,fun _ => pos⟩) (cl i)
  choose x hx w using ex
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => H k (x k)) ⟨j,mem_univ _⟩
  have e : H j u ≤ H i (x i) := (w j (show u ∈ K from ⟨hu,small j u hu le_rfl⟩)).trans
    (hi j (mem_univ _))
  refine ⟨i,x i,(hx i).1,pos_of_mul_pos_left (hp.trans_le e) (exp_pos _).le,fun k v hv => ?_⟩
  rcases le_total (H k v) (H j u) with a|a
  · exact a.trans e
  exact (w k (show v ∈ K from ⟨hv,small k v hv a⟩)).trans (hi k (mem_univ _))

variable {n : ℕ} {m : ℝ}

theorem row_pos (hm : 0 < m) {i : Site n} {u : Site n → ℝ} (p : 0 < u i)
    (e : ∀ k, u k ≤ u i) : 0 < ∑ k, precision n m i k * u k := by
  change 0 < (precision n m *ᵥ u) i
  rw [← dotProduct_single_one (precision n m *ᵥ u) i,dotProduct_comm,
    precision,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial,vecMul_transpose,gradient_eq,gradient_eq]
  apply add_pos_of_pos_of_nonneg
  · rw [dotProduct_comm,dotProduct_single_one]
    exact mul_pos (pow_pos (mul_pos hm (spacing_pos n)) _) p
  apply sum_nonneg
  intro a _
  by_cases l : nextSite a = i
  · by_cases r : a.1 = i
    · simp [diff,l,r]
    simpa [diff,l,r] using e a.1
  by_cases r : a.1 = i
  · simpa [diff,l,r] using e (nextSite a)
  simp [diff,l,r]

def barrier (a c : ℝ) := (1+c)*(1+a*(1+c))^2

theorem absorb {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    a * (1 - barrier a c / (1+x)^2) ≤ 2*x - a*c := by
  have p := div_nonneg (show 0 ≤ barrier a c by unfold barrier; positivity) (sq_nonneg (1+x))
  rcases le_total (a*(1+c)) x with b|b
  · linarith [mul_nonneg ha p]
  have k : 1+c ≤ barrier a c / (1+x)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  linarith [mul_le_mul_of_nonneg_left k ha]

/-- The first-order operator for a raw moment, with the derivative supplied explicitly. -/
def op (m : ℝ) (a c : Site n → ℝ) (i : Site n) (r u : Site n → ℝ) (d : ℝ) :=
  (∑ k, precision n m i k * u k) + (2*r i - a i*c i)*u i - a i*d

theorem comparison (hm : 0 < m) {a c : Site n → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    {F : Site n → (Site n → ℝ) → ℝ} (cont : ∀ i, ContinuousOn (F i) (Set.Ici 0))
    {M : ℝ} (b : ∀ i r, 0 ≤ r → F i r ≤ M)
    (sub : ∀ i r, 0 ≤ r → ∃ d, Step r i (F i) d ∧ op m a c i r (fun k => F k r) d ≤ 0)
    (j : Site n) (u : Site n → ℝ) (hu : 0 ≤ u) : F j u ≤ 0 := by
  by_contra! bad
  let A i := barrier (a i) (c i)
  have pa : 0 ≤ A := fun i => mul_nonneg (add_nonneg zero_le_one (hc i)) (sq_nonneg _)
  obtain ⟨i,r,hr,p,h⟩ := peak pa cont b hu bad
  obtain ⟨d,hd,e⟩ := sub i r hr
  have mm (k) := le_of_mul_le_mul_right (h k r hr) (exp_pos _)
  have dp := at_peak (A := A) hr hd (h i)
  have w := mul_le_mul_of_nonneg_left dp (ha i)
  rw [← mul_assoc] at w
  have z := w.trans (mul_le_mul_of_nonneg_right (absorb (ha i) (hc i) (hr i)) p.le)
  unfold op at e
  linarith only [e,z,row_pos (u := fun k => F k r) hm p mm]

end
end FromAxioms.MassComparison

/-!
# The Lebowitz and tree inequalities from the field equations

Write Q and H for raw second and fourth moments, D for Q divided by
the partition function. Derivatives are with respect to local quadratic
penalties. The two comparison arguments use only the second Griffiths
inequality and the exact equations with linear and cubic insertions.
-/
namespace FromAxioms.SkeletonBound
open MassComparison QuarticLattice Finset
noncomputable section
variable {n : ℕ} {m : ℝ} {a c : Site n → ℝ}
abbrev Field (n : ℕ) := Site n → (Site n → ℝ) → ℝ

def Acts (m : ℝ) (a c : Site n → ℝ) (i : Site n) (r : Site n → ℝ)
    (F : Field n) (v : ℝ) : Prop :=
  ∃ d, Step r i (F i) d ∧ op m a c i r (fun k => F k r) d = v

namespace Acts
variable {i : Site n} {r : Site n → ℝ} {F G : Field n} {x y : ℝ}

theorem add (h : Acts m a c i r F x) (g : Acts m a c i r G y) :
    Acts m a c i r (fun j s => F j s + G j s) (x+y) := by
  obtain ⟨d,p,rfl⟩ := h
  obtain ⟨e,q,rfl⟩ := g
  refine ⟨d+e,HasDerivWithinAt.add p q,?_⟩
  simp only [op,mul_add,sum_add_distrib]
  ring

theorem sub (h : Acts m a c i r F x) (g : Acts m a c i r G y) :
    Acts m a c i r (fun j s => F j s - G j s) (x-y) := by
  obtain ⟨d,p,rfl⟩ := h
  obtain ⟨e,q,rfl⟩ := g
  refine ⟨d-e,HasDerivWithinAt.sub p q,?_⟩
  simp only [op,mul_sub,sum_sub_distrib]
  ring

theorem mul {f : (Site n → ℝ) → ℝ} (h : Acts m a c i r F x) (g : Step r i f y) :
    Acts m a c i r (fun j s => F j s * f s) (x*f r - a i*F i r*y) := by
  obtain ⟨d,p,rfl⟩ := h
  have v := HasDerivWithinAt.mul p g
  rw [base] at v
  refine ⟨_,v,?_⟩
  simp only [op,← mul_assoc,← sum_mul]
  ring

theorem sum {U : Site n → Field n} {v : Site n → ℝ}
    (h : ∀ k, Acts m a c i r (U k) (v k)) :
    Acts m a c i r (fun j s => ∑ k, U k j s) (∑ k, v k) := by
  choose d hd e using h
  refine ⟨∑ k, d k,HasDerivWithinAt.fun_sum (fun k _ => hd k),?_⟩
  simp_rw [← e]
  simp only [op,mul_sum,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm]

theorem nonpos (h : Acts m a c i r F x) (p : x ≤ 0) :
    ∃ d, Step r i (F i) d ∧ op m a c i r (fun k => F k r) d ≤ 0 := by
  obtain ⟨d,q,rfl⟩ := h
  exact ⟨d,q,p⟩
end Acts

def δ (i j : Site n) := (Pi.single i 1 : Site n → ℝ) j

structure System (m : ℝ) (a c : Site n → ℝ) where
  mass : 0 < m
  coeff : 0 ≤ a
  wick : 0 ≤ c
  Z : (Site n → ℝ) → ℝ
  Q : Site n → Site n → (Site n → ℝ) → ℝ
  D : Site n → Site n → (Site n → ℝ) → ℝ
  H : Site n → Site n → Site n → Site n → (Site n → ℝ) → ℝ
  pos : ∀ r, 0 ≤ r → 0 < Z r
  first : ∀ r, 0 ≤ r → ∀ i j, 0 ≤ D i j r
  norm : ∀ r, 0 ≤ r → ∀ i j, Q i j r = Z r * D i j r
  cov : ∀ r, 0 ≤ r → ∀ i j k l, Q i j r * D k l r ≤ H i j k l r
  symm : ∀ i j r, D i j r = D j i r
  cyclic : ∀ i j k l r, H i j k l r = H i k l j r
  contQ : ∀ i j, ContinuousOn (Q i j) (Set.Ici 0)
  contD : ∀ i j, ContinuousOn (D i j) (Set.Ici 0)
  contH : ∀ i j k l, ContinuousOn (H i j k l) (Set.Ici 0)
  finite : ∃ M, ∀ i j k l r, 0 ≤ r → H i j k l r ≤ M
  diff : ∀ r, 0 ≤ r → ∀ i j k, Step r i (D j k)
    ((Q i i r * D j k r - H i i j k r) / Z r)
  linear : ∀ r, 0 ≤ r → ∀ i j, Acts m a c i r (fun k => Q k j) (δ i j * Z r)
  cubic : ∀ r, 0 ≤ r → ∀ i j k l, Acts m a c i r (fun z => H z j k l)
    (δ i j * Q k l r + δ i k * Q l j r + δ i l * Q j k r)

namespace System
variable (S : System m a c) {r : Site n → ℝ}

def slope (i j k : Site n) (r : Site n → ℝ) :=
  (S.Q i i r * S.D j k r - S.H i i j k r) / S.Z r

theorem falling (hr : 0 ≤ r) (i j k : Site n) : S.slope i j k r ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (S.cov _ hr _ _ _ _)) (S.pos r hr).le

theorem positive (hr : 0 ≤ r) (i j : Site n) : 0 ≤ S.Q i j r := by
  rw [S.norm _ hr]
  exact mul_nonneg (S.pos _ hr).le (S.first _ hr _ _)

def split (j k l : Site n) : Field n := fun i r =>
  S.Q i j r*S.D k l r + S.Q i k r*S.D l j r + S.Q i l r*S.D j k r

def K (j k l : Site n) : Field n := fun i r => S.split j k l i r - S.H i j k l r

theorem cont (j k l i : Site n) : ContinuousOn (S.K j k l i) (Set.Ici 0) :=
  ((((S.contQ i j).mul (S.contD k l)).add ((S.contQ i k).mul (S.contD l j))).add
    ((S.contQ i l).mul (S.contD j k))).sub (S.contH i j k l)

def forcing (i j k l : Site n) (r : Site n → ℝ) :=
  -(a i*S.Q i j r*S.slope i k l r + a i*S.Q i k r*S.slope i l j r +
    a i*S.Q i l r*S.slope i j k r)

theorem equation (hr : 0 ≤ r) (i j k l : Site n) :
    Acts m a c i r (S.K j k l) (S.forcing i j k l r) := by
  have p (b d e : Site n) : Acts m a c i r (fun z s => S.Q z b s*S.D d e s)
      (δ i b*S.Q d e r - a i*S.Q i b r*S.slope i d e r) := by
    rw [S.norm r hr d e,← mul_assoc]
    exact (S.linear r hr i b).mul (S.diff r hr i d e)
  have h := (((p j k l).add (p k l j)).add (p l j k)).sub (S.cubic r hr i j k l)
  convert h using 1
  · rfl
  unfold forcing
  ring

theorem lebowitz (j k l i : Site n) (hr : 0 ≤ r) : 0 ≤ S.K j k l i r := by
  obtain ⟨M,b⟩ := S.finite
  apply neg_nonpos.mp
  refine comparison (F := fun z s => -S.K j k l z s) S.mass S.coeff S.wick
    (fun z => (S.cont j k l z).neg) (M := M) ?_ ?_ i r hr
  · intro z s hs
    have q (d e f : Site n) := mul_nonneg (S.positive hs z d) (S.first s hs e f)
    unfold K split
    linarith only [q j k l,q k l j,q l j k,b z j k l s hs]
  intro z s hs
  obtain ⟨d,v,w⟩ := S.equation hs z j k l
  refine ⟨-d,HasDerivWithinAt.neg v,?_⟩
  have q (b e f : Site n) := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (S.coeff z) (S.positive hs z b)) (S.falling hs z e f)
  simp only [op,forcing,mul_neg,sum_neg_distrib] at w ⊢
  linarith only [w,q j k l,q k l j,q l j k]

theorem sandwich (hr : 0 ≤ r) (i j k : Site n) :
    -(2*S.D i j r*S.D i k r) ≤ S.slope i j k r := by
  unfold slope
  rw [le_div_iff₀ (S.pos r hr)]
  have h := S.lebowitz i j k i hr
  unfold K split at h
  rw [S.symm k i,S.norm r hr i j,S.norm r hr i k] at h
  linarith only [h]
end System

end
end FromAxioms.SkeletonBound

namespace FromAxioms.TreeMajorant
open SkeletonBound MassComparison QuarticLattice Finset
noncomputable section
variable {n : ℕ} {m : ℝ} {a c : Site n → ℝ}
variable (S : System m a c) {r : Site n → ℝ}

def vertex (j k l z : Site n) (r : Site n → ℝ) :=
  6*a z*S.D z j r*S.D z k r*S.D z l r

def tree (j k l : Site n) : Field n := fun i r =>
  ∑ z, S.Q i z r * vertex S j k l z r

theorem major (hr : 0 ≤ r) (i j k l : Site n) :
    S.forcing i j k l r ≤ S.Z r * vertex S j k l i r := by
  have p (b d e) := mul_le_mul_of_nonneg_left (S.sandwich hr i d e)
    (mul_nonneg (S.coeff i) (S.positive hr i b))
  have x := p j k l
  have y := p k l j
  have z := p l j k
  unfold System.forcing vertex
  simp only [S.norm r hr] at x y z ⊢
  linarith only [x,y,z]

theorem decreasing (hr : 0 ≤ r) (i j k l z : Site n) :
    ∃ d, Step r i (vertex S j k l z) d ∧ d ≤ 0 := by
  have u := S.diff r hr i z
  have h := ((((u j).const_mul (6*a z)).mul (u k)).mul (u l))
  simp only [Pi.mul_apply,base] at h
  refine ⟨_,h,?_⟩
  have A := mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (S.coeff z)
  have B := mul_nonneg A (S.first r hr z j)
  have C := mul_nonneg B (S.first r hr z k)
  have w (b) := S.falling hr i z b
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos A (w j)) (S.first r hr z k))
    (mul_nonpos_of_nonneg_of_nonpos B (w k))) (S.first r hr z l))
    (mul_nonpos_of_nonneg_of_nonpos C (w l))

theorem source (hr : 0 ≤ r) (i j k l : Site n) :
    ∃ v, Acts m a c i r (tree S j k l) v ∧ S.forcing i j k l r ≤ v := by
  choose d h p using decreasing S hr i j k l
  refine ⟨_,Acts.sum (U := fun z b s => S.Q b z s * vertex S j k l z s)
    (v := fun z => δ i z*S.Z r*vertex S j k l z r - a i*S.Q i z r*d z)
    (fun z => (S.linear r hr i z).mul (h z)),(major S hr i j k l).trans ?_⟩
  rw [sum_sub_distrib,show (∑ z, δ i z*S.Z r*vertex S j k l z r) =
    S.Z r*vertex S j k l i r by simp [δ,Pi.single_apply,ite_mul]]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (sum_nonpos fun z _ =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (S.coeff i) (S.positive hr i z)) (p z)))

theorem bound (j k l i : Site n) (hr : 0 ≤ r) : S.K j k l i r ≤ tree S j k l i r := by
  obtain ⟨M,b⟩ := S.finite
  apply sub_nonpos.mp
  refine comparison (F := fun z s => S.K j k l z s - tree S j k l z s)
    S.mass S.coeff S.wick ?_ (M := M+M) ?_ ?_ i r hr
  · intro z
    apply (S.cont j k l z).sub
    exact continuousOn_finsetSum _ fun x _ => (S.contQ z x).mul
      (((continuousOn_const.mul (S.contD x j)).mul (S.contD x k)).mul (S.contD x l))
  · intro z s hs
    have t : 0 ≤ tree S j k l z s := sum_nonneg fun x _ =>
      mul_nonneg (S.positive hs z x) (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (S.coeff x)) (S.first s hs x j)) (S.first s hs x k))
        (S.first s hs x l))
    unfold System.K System.split
    linarith only [t,S.cov s hs z j k l,(S.cov s hs z k l j).trans (b z k l j s hs),
      (S.cov s hs z l j k).trans (b z l j k s hs)]
  intro z s hs
  obtain ⟨v,h,p⟩ := source S hs z j k l
  exact ((S.equation hs z j k l).sub h).nonpos (sub_nonpos.mpr p)

end
end FromAxioms.TreeMajorant
