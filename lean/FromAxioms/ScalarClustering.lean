import FromAxioms.GreenScales
import FromAxioms.LatticeGriffiths

/-!
# Exponential integrability of the massive two-dimensional Green function

Use (exp(d/8) − 1)² G as a test in the weak equation. Vanishing at
the source avoids any factor of the logarithmically divergent on-site
variance. The distance can be any function with adjacent differences
bounded by one lattice spacing.
-/
namespace FromAxioms.ScaledGreen
open QuarticLattice MassiveGreen UniformGreen Finset Real
noncomputable section
variable {h : ℝ} {n : ℕ} {m : ℝ} {d : Site n → ℝ}

def Lipschitz (d : Site n → ℝ) := ∀ e, |diff d e| ≤ spacing n

theorem small (n : ℕ) : spacing n ≤ 1 := by
  unfold spacing
  exact inv_le_one_of_one_le₀ (by simp)

private theorem delta {a b h : ℝ} (hs : h ≤ 1) (hc : |a-b| ≤ h) :
    |exp (a/8) - exp (b/8)| ≤ h / 4 * exp (b/8) := by
  have z : |a/8-b/8| ≤ h/8 := by
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith only [hc]
  have e := abs_exp_sub_one_le (x := a/8-b/8) (by linarith only [hs,z])
  have f : exp (a/8) - exp (b/8) = (exp (a/8-b/8) - 1) * exp (b/8) := by
    rw [exp_sub,sub_mul,div_mul_cancel₀ _ (exp_pos _).ne',one_mul]
  rw [f,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by linarith only [e,z]) (exp_pos _).le

def weight (d : Site n → ℝ) (i : Site n) := exp (d i/8)
def test (d : Site n → ℝ) (i : Site n) := weight d i - 1

theorem variation (hs : h ≤ 1) (hd : ∀ e, |diff d e| ≤ h) (e : Bond n) :
    diff (test d) e ^ 2 ≤ h ^ 2/16 * (weight d (nextSite e) * weight d e.1) := by
  let a := d (nextSite e)
  let b := d e.1
  have hc : |a-b| ≤ h := hd e
  have x := delta hs hc
  have y := delta hs ((abs_sub_comm b a).trans_le hc)
  rw [abs_sub_comm] at y
  have z := mul_le_mul y x (abs_nonneg _) ((abs_nonneg _).trans y)
  rw [← sq,sq_abs] at z
  simp only [diff,test,sub_sub_sub_cancel_right]
  change (exp (a/8) - exp (b/8))^2 ≤ h ^ 2/16 * (exp (a/8) * exp (b/8))
  linarith only [z]

theorem bond (hm : 0 < m) (hs : h ≤ 1) (hd : ∀ e, |diff d e| ≤ h) (j : Site n) (e : Bond n) :
    let g := green m j
    let p := fun i => (weight d i * g i)^2
    (-(h^2/32 * (p (nextSite e) + p e.1)) ≤
      diff (fun i => test d i ^ 2 * g i) e * diff g e) := by
  have z := mul_le_mul_of_nonneg_right (variation hs hd e)
    (mul_nonneg (nonneg hm j (nextSite e)) (nonneg hm j e.1))
  dsimp only
  unfold diff at z ⊢
  linarith only [z,sq_nonneg (test d (nextSite e)*green m j (nextSite e)-test d e.1*green m j e.1),
    mul_nonneg (sq_nonneg (h)) (sq_nonneg
      (weight d (nextSite e)*green m j (nextSite e)-weight d e.1*green m j e.1))]

theorem weighted (hm : 1 ≤ m) (hs : h ≤ 1) (hh : 0 ≤ h) (hu : h ≤ m*spacing n)
    (hd : ∀ e, |diff d e| ≤ h) (j : Site n) (hj : d j = 0) :
    (m*spacing n)^2 * (∑ i, (weight d i * green m j i)^2) ≤ 4096 := by
  have hp := zero_lt_one.trans_le hm
  let g := green m j
  let p := fun i => (weight d i * g i)^2
  let u := fun i => test d i ^ 2 * g i
  have a : (m*spacing n)^2 * (∑ i, u i*g i) +
      (∑ e, diff u e * diff g e) = 0 := by
    have h := weak hp j u
    rw [show u j = 0 by simp [u,test,weight,hj]] at h
    exact h
  have e : -(h^2/32 * (4*∑ i,p i)) ≤ ∑ e, diff u e * diff g e := by
    rw [← count p,Finset.mul_sum,← sum_neg_distrib]
    exact sum_le_sum fun b _ => bond hp hs hd j b
  have b : (m * spacing n)^2 * (∑ i, (g i)^2) ≤ 1024 := by
    have h := UniformGreen.bound hp (fits hm n) j 0
    norm_num [GreenPowers.level] at h
    exact h
  have r (i) : p i ≤ 2*(u i*g i) + 2*(g i)^2 := by
    unfold p u test
    linarith only [sq_nonneg (weight d i*g i-2*g i)]
  have c := sum_le_sum (s := univ) fun i _ => r i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at c
  have k := mul_le_mul_of_nonneg_left c (sq_nonneg (m*spacing n))
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hu 2)
    (sum_nonneg (s := univ) (fun i _ => show 0 ≤ p i from sq_nonneg _))
  change (m*spacing n)^2 * (∑ i,p i) ≤ _
  linarith only [a,e,b,k,v]

theorem heavy (hm : 1 ≤ m) (hd : Lipschitz d) (j i : Site n) (hj : d j = 0)
    (h : 1 ≤ m*spacing n) : green m j i ≤ 64 * exp (-d i / 8) := by
  have u := spacing_pos n
  have b := weighted hm (small n) u.le (le_mul_of_one_le_left u.le hm) hd j hj
  have p : (weight d i * green m j i)^2 ≤ 4096 :=
    (single_le_sum (s := univ) (f := fun k => (weight d k * green m j k)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      ((le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ h)).trans b)
  rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  unfold weight at p
  nlinarith only [p]

theorem octave (hm : 1 ≤ m) (hd : Lipschitz d) (j i : Site n) (hj : d j = 0)
    (h : m*spacing n ≤ 1) :
    green m j i - green (2*m) j i ≤ 12288 * exp (-(m*d i/8)) := by
  let a (k : Site n) := m*d k
  let b (k : Site n) := m*(d i - d k)
  have hp := zero_lt_one.trans_le hm
  have p := mul_pos hp (spacing_pos n)
  have l (e) : |diff a e| ≤ m*spacing n := by
    unfold diff a
    rw [← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hd e) hp.le
  have r (e) : |diff b e| ≤ m*spacing n := by
    unfold diff b
    rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos hp,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hd e) hp.le
  have f := weighted hm h p.le le_rfl l j (by simp [a,hj])
  have g := weighted hm h p.le le_rfl r i (by simp [b])
  have q (k) : exp (m*d i/8) * (green m i k * green (2*m) j k) ≤
      ((weight a k * green m j k)^2 + (weight b k * green m i k)^2)/2 := by
    have t : exp (m*d i/8) = weight a k * weight b k := by
      unfold weight a b
      rw [← exp_add]
      congr 1
      ring
    have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (GreenScales.anti hp (by linarith : m ≤ 2*m) j k) (nonneg hp i k)) (exp_pos (m*d i/8)).le
    apply v.trans
    rw [t]
    linarith only [sq_nonneg (weight a k * green m j k - weight b k * green m i k)]
  have z := sum_le_sum (s := univ) fun k _ => q k
  rw [← mul_sum,← sum_div,sum_add_distrib] at z
  rw [GreenScales.difference hp (by positivity),exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [f,g,mul_le_mul_of_nonneg_left z (sq_nonneg (m*spacing n))]

private theorem iterate (hd : Lipschitz d) (j i : Site n) (hj : d j = 0)
    (hi : 1 ≤ d i) (k : ℕ) (hm : 1 ≤ m) (h : 1 ≤ 2^k * (m*spacing n)) :
    green m j i ≤ 64*exp (-d i / 8) + 110592*exp (-(m*d i/8)) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact (heavy hm hd j i hj h).trans (le_add_of_nonneg_right (by positivity))
  | succ k ih =>
    rcases le_total 1 (m*spacing n) with u|u
    · exact (heavy hm hd j i hj u).trans (le_add_of_nonneg_right (by positivity))
    have y := ih (m := 2*m) (by linarith) (by
      convert h using 1
      ring)
    have a : exp (-(m*d i/8)) ≤ 8/9 := by
      rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith only [add_one_le_exp (m*d i/8),one_le_mul_of_one_le_of_one_le hm hi]
    rw [show -(2*m*d i/8) = -(m*d i/8) + -(m*d i/8) by ring,exp_add] at y
    linarith only [y,octave hm hd j i hj u,mul_le_mul_of_nonneg_left a (exp_pos (-(m*d i/8))).le]

theorem exponential (hm : 1 ≤ m) (hd : Lipschitz d) (j i : Site n)
    (hj : d j = 0) (hi : 1 ≤ d i) :
    green m j i ≤ 110656 * exp (-d i / 8) := by
  have p := mul_pos (zero_lt_one.trans_le hm) (spacing_pos n)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / (m*spacing n))
    (by norm_num : (1:ℝ) < 2)
  have a : exp (-(m*d i/8)) ≤ exp (-d i/8) := by
    apply exp_le_exp.mpr
    linarith only [le_mul_of_one_le_left (zero_le_one.trans hi) hm]
  linarith only [a,iterate hd j i hj hi k hm ((div_lt_iff₀ p).mp hk).le]

def steps (i : Axis n) := min i.val ((n+1)*(n+1)-i.val)

theorem adjacent (i : Axis n) : steps (i+1) ≤ steps i + 1 ∧ steps i ≤ steps (i+1)+1 := by
  have e := Fin.val_add_one (n := (n+1)*n+n) i
  have r : i = Fin.last ((n+1)*n+n) ↔ i.val+1 = (n+1)*(n+1) := by
    rw [Fin.ext_iff,Fin.val_last]
    exact ⟨fun x => congrArg Nat.succ x,fun x => Nat.succ.inj x⟩
  simp only [r] at e
  unfold steps
  rw [e]
  split <;> omega

/-- Physical time separation with periodic boundary conditions. -/
def time (j i : Site n) := (steps (i.1-j.1) : ℝ) * spacing n

theorem time_zero (j : Site n) : time j j = 0 := by simp [time,steps]

theorem time_lip (j : Site n) : Lipschitz (time j) := by
  intro e
  unfold diff nextSite neighbor time
  split
  · simp only [add_sub_right_comm _ (1 : Axis n)]
    have r (a b : ℕ) (h : a ≤ b+1) :
        (a:ℝ)*spacing n - b*spacing n ≤ spacing n := by
      have y : (a:ℝ) ≤ b+1 := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right y (spacing_pos n).le]
    exact abs_sub_le_iff.mpr ⟨r _ _ (adjacent _).1,r _ _ (adjacent _).2⟩
  · simp only [sub_self,abs_zero]
    exact (spacing_pos n).le

end
end FromAxioms.ScaledGreen

/-!
# Exact field equation and a two-point comparison

The integration by parts identity retains both the cubic term and
its counterterm. Dropping only the nonnegative cubic gives a comparison
with a free Green function at any mass left after this subtraction.
-/
namespace FromAxioms.TwoPointComparison
open QuarticLattice MassiveGreen LocalQuartic NelsonStability QuarticGibbs
open StableTilt GaussianVertex MeasureTheory ProbabilityTheory Finset Matrix
open LatticeGriffiths (two)
noncomputable section
variable {n : ℕ} {m M t : ℝ} {w : Site n → ℝ}

def triple (m t : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :=
  mean (law n m) (localGrid m w hw).action (fun x => (x i)^3 * x j) t

theorem equation (hm : 0 < m) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i)
    (j : Site n) (f : Site n → ℝ) :
    (∑ i, (f ᵥ* precision n m) i * two m t w hw i j) =
      f j - t * ∑ i, 4*w i*f i * (triple m t w hw i j - 3*green m i i * two m t w hw i j) := by
  let G := localGrid m w hw
  let Y := G.field j
  let v := vector f
  let X := probe n m f
  let a (i : Site n) := 4*w i*f i
  let R (i : Site n) (x : Space n) :=
    (x i)^3 * x j - 3*green m i i * (x i*x j)
  have o (i) := dual (law n m) (G.field i)
  have b (i) : Observable (law n m) (R i) :=
    (((o i).pow 3).mul (o j)).sub ((Observable.const _ _).mul ((o i).mul (o j)))
  have u (i : Site n) : Var[G.field i; law n m] = green m i i :=
    variance_eval_multivariateGaussian (positive n hm).inv.posSemidef i
  have e (x : Space n) : t * Y x * cubic G v x = t * ∑ i, a i * R i x := by
    rw [cubic,mul_assoc,Finset.mul_sum (a := Y x)]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [u]
    change x j * (4*w i*f i * (x i^3-3*green m i i*x i)) = a i * R i x
    unfold a R
    ring
  have d (x : Space n) : X x * Y x = ∑ i, (f ᵥ* precision n m) i * (G.field i x * Y x) := by
    unfold X
    rw [probe,_root_.sum_apply,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    rfl
  have h := derivatives G v
  have r := GibbsShift.parts (centered n m) X (pairing hm f) G.stable h.first h.a
    (GibbsShift.direction Y v) (GibbsShift.Test.linear _ _ _) (GibbsShift.Test.const _ _ _) ht
  have oR := Observable.sum (F := fun i x => a i * R i x)
    (fun i => (Observable.const _ _).mul (b i))
  simp_rw [d,e] at r
  rw [StableTilt.linear G.stable ht _ (F := fun i x => G.field i x * Y x) (fun i => (o i).mul (o j)),
    HermiteResponse.sub G.stable ht (Observable.const _ _) ((Observable.const _ _).mul oR),
    HermiteResponse.const G.stable ht,HermiteResponse.scale,StableTilt.linear G.stable ht a b] at r
  refine r.trans ?_
  apply congrArg (fun s => f j - t*s)
  apply sum_congr rfl
  intro i _
  apply congrArg (a i * ·)
  change mean (law n m) G.action (fun x => G.field i x ^ 3 * G.field j x -
    3 * green m i i * (G.field i x * G.field j x)) t = _
  rw [HermiteResponse.sub G.stable ht (((o i).pow 3).mul (o j))
    ((Observable.const _ _).mul ((o i).mul (o j))),HermiteResponse.scale]
  rfl

def Reserve (m M t : ℝ) (w : Site n → ℝ) : Prop :=
  ∀ i, 12*t*w i*green m i i ≤ (m^2-M^2) * spacing n^2

theorem comparison (hm : 0 < m) (hM : 0 < M) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i)
    (r : Reserve m M t w) (i j : Site n) :
    two m t w hw i j ≤ green M i j := by
  let f := green M i
  let b := (m^2-M^2)*spacing n^2
  have a : f ᵥ* precision n M = Pi.single i 1 := by
    have k : f = (precision n M)⁻¹.row i := by funext k; exact GreenScales.symmetric hM k i
    rw [k,← single_one_vecMul,vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (positive n hM).det_pos.ne'),vecMul_one]
  have e : precision n m = precision n M + b • (1 : Matrix (Site n) (Site n) ℝ) := by
    rw [← sub_eq_iff_eq_add',precision,precision,add_sub_add_right_eq_sub,← sub_smul]
    unfold b
    rw [mul_pow,mul_pow,sub_mul]
  have h := equation hm ht hw j f
  rw [e,vecMul_add,a,vecMul_smul,vecMul_one] at h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true] at h
  have z (k : Site n) : 0 ≤ b*f k*two m t w hw k j +
      t*(4*w k*f k * (triple m t w hw k j - 3*green m k k*two m t w hw k j)) := by
    have p : 0 ≤ f k := nonneg hM i k
    have q := LatticeGriffiths.positive hm ht hw k j
    have c : 0 ≤ triple m t w hw k j := LatticeGriffiths.cubic hm ht hw k j
    have s : 12*t*w k*green m k k ≤ b := r k
    linarith only [mul_le_mul_of_nonneg_right s (mul_nonneg p q),
      mul_nonneg (mul_nonneg ht (hw k)) (mul_nonneg p c)]
  have y := sum_nonneg (s := univ) (fun k _ => z k)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at y
  change _ ≤ f j
  linarith only [y,h]

end
end FromAxioms.TwoPointComparison

/-!
# A volume-uniform interval of exponential two-point clustering

At fixed lattice spacing the interaction may range from a single
site to the whole torus. The decay length is measured in physical
units. The sufficient coupling interval here deteriorates logarithmically
as the spacing goes to zero.
-/
namespace FromAxioms.ScalarClustering
open QuarticLattice MassiveGreen ScaledGreen TwoPointComparison
open LatticeGriffiths (two)
open Real Finset
noncomputable section
variable {n : ℕ} {m M t : ℝ} {w : Site n → ℝ}

theorem clustering (hm : 0 < m) (hM : 1 ≤ M) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i)
    (r : Reserve m M t w) (i j : Site n) (h : 1 ≤ time i j) :
    0 ≤ two m t w hw i j ∧ two m t w hw i j ≤ 110656 * exp (-time i j / 8) :=
  ⟨LatticeGriffiths.positive hm ht hw i j,
    (comparison hm (zero_lt_one.trans_le hM) ht hw r i j).trans
      (exponential hM (time_lip i) i j (time_zero i) h)⟩

theorem diagonal (hm : 1 ≤ m) (k : ℕ) (hk : (n:ℝ)+1 ≤ 2^k) (i : Site n) :
    green m i i ≤ 3072*k + 1 := by
  have h := GreenScales.diagonal hm i k
  have p := zero_lt_one.trans_le hm
  have r : 1 ≤ 2^k*m * spacing n := by
    rw [spacing,← div_eq_mul_inv,one_le_div (by positivity)]
    exact hk.trans (le_mul_of_one_le_right (by positivity) hm)
  have s := mass (show 0 < 2^k*m by positivity) i
  have b : green (2^k*m) i i ≤ 1 := by
    apply (single_le_sum (s := univ) (f := green (2^k*m) i)
      (fun j _ => nonneg (by positivity) i j) (mem_univ i)).trans
    rw [← s]
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => nonneg (by positivity) _ _) (one_le_pow₀ r)
  linarith only [h,b]

def interval (n : ℕ) : ℝ := 1 / (4 * (3072 * (Nat.clog 2 (n+1) : ℝ) + 1))

theorem interval_pos (n : ℕ) : 0 < interval n := by unfold interval; positivity

theorem reserve (hm : 2 ≤ m) (ht : 0 ≤ t) (hu : t ≤ interval n)
    (hw : ∀ i, w i ≤ spacing n ^ 2) : Reserve m 1 t w := by
  intro i
  have k : (n:ℝ)+1 ≤ 2^(Nat.clog 2 (n+1)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  have a := diagonal (by linarith : 1 ≤ m) _ k i
  have g := nonneg (by linarith : 0 < m) i i
  rw [interval,le_div_iff₀ (by positivity)] at hu
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i)
    (by positivity : 0 ≤ 12*t)) g).trans
  have r : 12*t*green m i i ≤ m^2-1^2 := by
    nlinarith only [hu,mul_le_mul_of_nonneg_left a ht,hm,sq_nonneg (m-2)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right r (sq_nonneg _)

/-- No interaction-area bound, even for the fully interacting torus. -/
theorem uniform (hm : 2 ≤ m) (ht : 0 ≤ t) (hu : t ≤ interval n) (hw : ∀ i, 0 ≤ w i)
    (cell : ∀ i, w i ≤ spacing n^2) (i j : Site n) (h : 1 ≤ time i j) :
    0 ≤ two m t w hw i j ∧ two m t w hw i j ≤ 110656 * exp (-time i j / 8) :=
  clustering (by linarith) le_rfl ht hw (reserve hm ht hu cell) i j h

end
end FromAxioms.ScalarClustering
