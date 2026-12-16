import FromAxioms.SecondGriffiths
import FromAxioms.SkeletonBound

/-!
# Varying the local mass in the interacting lattice measure

The base potential is the Wick polynomial at the original covariance
even after a mass shift. All estimates in this file hold on the entire
closed positive orthant, at arbitrary nonnegative coupling.
-/
namespace FromAxioms.QuadraticTilt
open StableTilt GaussianVertex QuarticGibbs QuarticLattice NelsonStability
open Real MeasureTheory ProbabilityTheory MassComparison SecondGriffiths
open scoped Topology
noncomputable section
variable {n : ℕ}

structure Model (n : ℕ) where
  m : ℝ
  t : ℝ
  w : Site n → ℝ
  hm : 0 < m
  ht : 0 ≤ t
  hw : ∀ i, 0 ≤ w i

namespace Model
variable (P : Model n) {r : Site n → ℝ} {F G : Space n → ℝ}

def V (r : Site n → ℝ) (x : Space n) :=
  P.t * (localGrid P.m P.w P.hw).action x + ∑ i, r i * pair i i x

def E (r : Site n → ℝ) (F : Space n → ℝ) := raw (law n P.m) (P.V r) F 1
def Z (r : Site n → ℝ) := P.E r (fun _ => 1)
def Q (i j : Site n) (r : Site n → ℝ) := P.E r (pair i j)
def D (i j : Site n) (r : Site n → ℝ) := P.Q i j r / P.Z r
def H (i j k l : Site n) (r : Site n → ℝ) :=
  P.E r (fun x => pair i j x * pair k l x)

theorem site (r : Site n → ℝ) : Sitewise (P.V r) := by
  let G := localGrid P.m P.w P.hw
  refine ⟨fun i y => P.t * (P.w i * wick (Var[G.field i; law n P.m]) y) +
      r i * (y*y),fun i y => ?_,fun x => ?_⟩
  · unfold wick; ring
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

theorem lower : ∃ B : ℝ, 0 ≤ B ∧ ∀ r, 0 ≤ r → ∀ x, -B ≤ P.V r x := by
  obtain ⟨B,hb,h⟩ := (localGrid P.m P.w P.hw).stable.bound
  refine ⟨P.t*B,mul_nonneg P.ht hb,fun r hr x => ?_⟩
  rw [V,← mul_neg]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h x) P.ht)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (mul_self_nonneg _))

theorem stable (hr : 0 ≤ r) : Stable (law n P.m) (P.V r) := by
  obtain ⟨B,hb,h⟩ := P.lower
  exact ⟨((Observable.const _ _).mul (localGrid P.m P.w P.hw).stable.toObservable).add
    (Observable.sum (F := fun i x => r i * pair i i x)
      (fun i => (Observable.const _ _).mul (obs _ _ _))),B,hb,h r hr⟩

theorem pos (hr : 0 ≤ r) : 0 < P.Z r := (P.stable hr).partition zero_le_one

theorem norm (hr : 0 ≤ r) (i j : Site n) : P.Q i j r = P.Z r * P.D i j r := by
  rw [D,mul_div_cancel₀ _ (P.pos hr).ne']

theorem majorant (f : Observable (law n P.m) F) :
    ∃ g : Space n → ℝ, Integrable g (law n P.m) ∧ ∀ r, 0 ≤ r → ∀ x,
      ‖F x * exp (-1 * P.V r x)‖ ≤ g x := by
  obtain ⟨B,_,b⟩ := P.lower
  refine ⟨_, f.int.norm.mul_const (exp B), fun r hr x => ?_⟩
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [b r hr x])) (norm_nonneg _)

theorem cont (f : Observable (law n P.m) F) :
    ContinuousOn (fun r => P.E r F) (Set.Ici 0) := by
  obtain ⟨g,h,u⟩ := P.majorant f
  apply continuousOn_of_dominated
    (F := fun r x => F x * exp (-1*P.V r x))
    (fun r hr => ((P.stable hr).weighted f zero_le_one).aestronglyMeasurable)
    (fun r hr => Filter.Eventually.of_forall (u r hr)) h
  filter_upwards with x
  unfold V
  fun_prop

theorem finite : ∃ M, ∀ i j k l r, 0 ≤ r → P.H i j k l r ≤ M := by
  choose g h q using fun i j k l => P.majorant ((obs P.m i j).mul (obs P.m k l))
  let L := fun i j k l => ∫ x, g i j k l x ∂law n P.m
  obtain ⟨M,b⟩ := (Set.finite_range (fun z : Site n × Site n × Site n × Site n =>
    L z.1 z.2.1 z.2.2.1 z.2.2.2)).bddAbove
  refine ⟨M,fun i j k l r hr => le_trans ?_ (b ⟨(i,j,k,l),rfl⟩)⟩
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le (h i j k l)
    (Filter.Eventually.of_forall (q i j k l r hr)))

theorem shift (r : Site n → ℝ) (i : Site n) (s : ℝ) (x : Space n) :
    P.V (inc r i s) x = P.V r x + s * pair i i x := by
  simp [V,inc,add_mul,ite_mul,Finset.sum_add_distrib,add_assoc]

theorem derivative (hr : 0 ≤ r) (f : Observable (law n P.m) F) (i : Site n) :
    Step r i (fun u => P.E u F) (-P.E r (fun x => F x * pair i i x)) := by
  let μ := law n P.m
  let U (x : Space n) := exp (-1 * P.V r x)
  have o : Observable μ U := by
    have c := (P.stable hr).cont
    have k : Continuous U := by unfold U; fun_prop
    obtain ⟨B,_,b⟩ := P.lower
    refine ⟨k,fun _ _ => MemLp.of_bound k.aestronglyMeasurable (exp B) ?_⟩
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by linarith only [b r hr x])
  have v : Stable μ (pair i i) := ⟨obs _ _ _,0,le_rfl,fun x => by
    rw [neg_zero]; exact mul_self_nonneg _⟩
  have e (s : ℝ) : P.E (inc r i s) F = raw μ (pair i i) (fun x => F x*U x) s := by
    unfold E raw U
    simp_rw [shift,neg_one_mul,neg_add,exp_add,neg_mul,← mul_assoc]
    rfl
  unfold Step
  simp_rw [e]
  convert v.derivative (f.mul o) (show (0:ℝ) ≤ 0 from le_rfl) using 1
  simp only [E,raw,U,neg_zero,zero_mul,exp_zero,mul_one]
  simp only [mul_right_comm (F _) (pair i i _)]
  rfl

theorem first (hr : 0 ≤ r) (i j : Site n) : 0 ≤ P.D i j r := by
  apply LatticeGriffiths.first P.hm zero_le_one (P.stable hr) _ (obs _ i j)
    (fun _ h => mul_nonneg (h i) (h j)) (SpinSigns.edge i j) (SpinSigns.hom i j)
  · intro s x
    simp only [pair,SpinSigns.turn,WithLp.ofLp_toLp,SpinSigns.edge]
    ring
  intro s x
  obtain ⟨g,h,v⟩ := P.site r
  rw [v,v]
  apply Finset.sum_congr rfl
  intro k _
  simp only [SpinSigns.turn,WithLp.ofLp_toLp]
  rcases SpinSigns.both (s k) with e|e <;> simp [e,h]

theorem covariance (hr : 0 ≤ r) (i j k l : Site n) :
    P.Q i j r * P.D k l r ≤ P.H i j k l r := by
  have g : P.D i j r * P.D k l r ≤ P.H i j k l r / P.Z r :=
    second P.hm (P.stable hr) (P.site r) i j k l
  rw [P.norm hr,mul_assoc]
  exact (le_div_iff₀' (P.pos hr)).mp g

theorem diff (hr : 0 ≤ r) (i j k : Site n) :
    Step r i (P.D j k) ((P.Q i i r * P.D j k r - P.H i i j k r) / P.Z r) := by
  have q : Step r i (P.Q j k) (-P.H i i j k r) := by
    unfold H
    simp_rw [mul_comm (pair i i _)]
    exact P.derivative hr (obs P.m j k) i
  have z : Step r i P.Z (-P.Q i i r) := by
    have k := P.derivative hr (Observable.const _ 1) i
    simp only [one_mul] at k
    exact k
  have h := HasDerivWithinAt.div q z (by rw [base]; exact (P.pos hr).ne')
  rw [base] at h
  unfold Step D
  convert h using 1 <;> try rfl
  field_simp [(P.pos hr).ne']
  ring

theorem scale (r : Site n → ℝ) (a : ℝ) (F : Space n → ℝ) :
    P.E r (fun x => a * F x) = a * P.E r F := by
  unfold E raw
  simp_rw [mul_assoc]
  rw [integral_const_mul]

theorem add (hr : 0 ≤ r) (f : Observable (law n P.m) F) (g : Observable (law n P.m) G) :
    P.E r (fun x => F x + G x) = P.E r F + P.E r G := by
  unfold E raw
  simp_rw [add_mul]
  exact integral_add ((P.stable hr).weighted f zero_le_one) ((P.stable hr).weighted g zero_le_one)

theorem sub (hr : 0 ≤ r) (f : Observable (law n P.m) F) (g : Observable (law n P.m) G) :
    P.E r (fun x => F x - G x) = P.E r F - P.E r G := by
  unfold E raw
  simp_rw [sub_mul]
  exact integral_sub ((P.stable hr).weighted f zero_le_one) ((P.stable hr).weighted g zero_le_one)

theorem linear (hr : 0 ≤ r) (w : Site n → ℝ) {f : Site n → Space n → ℝ}
    (h : ∀ j, Observable (law n P.m) (f j)) :
    P.E r (fun x => ∑ j, w j * f j x) = ∑ j, w j * P.E r (f j) := by
  simp_rw [← P.scale]
  unfold E raw
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ (fun j _ =>
    (P.stable hr).weighted ((Observable.const _ _).mul (h j)) zero_le_one)

end Model
end
end FromAxioms.QuadraticTilt

/-!
# Skeleton inequalities for the Wick-ordered finite lattice

The precision, Gaussian law, Wick counterterm, quadrature and coupling
are exactly those of the original scalar model. The auxiliary quadratic
potentials vanish in the final bound.
-/
namespace FromAxioms.LatticeSkeleton
open StableTilt GaussianVertex QuarticGibbs QuarticLattice NelsonStability
open Real MeasureTheory ProbabilityTheory MassComparison SecondGriffiths
open QuadraticTilt SkeletonBound LocalQuartic GibbsShift Matrix Finset
open MassiveGreen (green)
noncomputable section
variable {n : ℕ} (P : Model n) {r : Site n → ℝ} {F G : Space n → ℝ}

def a (i : Site n) := 4*P.t*P.w i
def c (i : Site n) := 3*green P.m i i
def e (i : Site n) := vector (Pi.single i 1)
def force (r : Site n → ℝ) (i : Site n) (x : Space n) :=
  (2*r i-a P i*c P i)*x i + a P i * (x i * pair i i x)

theorem coord (i j : Site n) : Test (law n P.m) (e i) (fun x => x j) :=
  Test.linear _ _ ((grid n P.m).field j)

theorem tf (r : Site n → ℝ) (i : Site n) : Test (law n P.m) (e i) (force P r i) := by
  have y := coord P i i
  exact ((Test.const _ _ _).mul y).add ((Test.const _ _ _).mul (y.mul (y.mul y)))

theorem gradient (r : Site n → ℝ) (i : Site n) : Along (e i) (P.V r) (force P r i) := by
  intro x s
  let G := localGrid P.m P.w P.hw
  let y := x + s • e i
  have h := ((derivatives G (e i)).first x s).const_mul P.t
  have d (j : Site n) : HasDerivAt (fun u : ℝ => r j * pair j j (x + u • e i))
      (r j * ((e i) j * y j + y j * (e i) j)) s := by
    have u := direction (G.field j) (e i) x s
    exact (u.mul u).const_mul (r j)
  have b := h.fun_add (HasDerivAt.fun_sum (A := fun j u => r j * pair j j (x + u • e i))
    (fun j (_ : j ∈ univ) => d j))
  have v : Var[G.field i; law n P.m] = green P.m i i :=
    variance_eval_multivariateGaussian (QuarticLattice.positive _ P.hm).inv.posSemidef i
  have f (j : Site n) : G.field j (e i) = if j = i then 1 else 0 := by
    change (Pi.single i 1 : Site n → ℝ) j = _
    simp [Pi.single_apply]
  have k (j : Site n) : (e i) j = if j = i then 1 else 0 := f j
  convert b using 1 <;> try rfl
  rw [cubic,sum_eq_single i,sum_eq_single i]
  · rw [v,k,f,if_pos rfl]
    change (2*r i - 4*P.t*P.w i*(3*green P.m i i))*y i +
      4*P.t*P.w i*(y i*(y i*y i)) = P.t*(4*P.w i*1*(y i^3-3*green P.m i i*y i)) +
      r i * (1*y i + y i*1)
    ring
  · intro j _ hj; simp [k,hj]
  · simp
  · intro j _ hj; simp [f,hj]
  · simp

theorem parts (hr : 0 ≤ r) (i : Site n)
    (f : Test (law n P.m) (e i) F) (g : Test (law n P.m) (e i) G) (d : Along (e i) F G) :
    Acts P.m (a P) (c P) i r (fun j s => P.E s (fun x => x j * F x)) (P.E r G) := by
  let X := probe n P.m (Pi.single i 1)
  let B := 2*r i-a P i*c P i
  let U (j : Site n) (x : Space n) := x j * F x
  let W (x : Space n) := U i x * pair i i x
  have b (j) : Observable (law n P.m) (U j) := ((coord P i j).mul f).obs
  have w : Observable (law n P.m) W := (b i).mul (obs P.m i i)
  have t := GibbsShift.parts (centered n P.m) X (pairing P.hm (Pi.single i 1))
    (P.stable hr) (gradient P r i) (tf P r i) d f g zero_le_one
  have l (x : Space n) : X x * F x = ∑ j, precision n P.m i j * U j x := by
    unfold X
    rw [probe,_root_.sum_apply,single_one_vecMul,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc]
    rfl
  have q (x : Space n) : 1*F x*force P r i x = B*U i x + a P i * W x := by
    unfold force B W U
    ring
  change P.E r (fun x => X x * F x) / P.Z r = P.E r
    (fun x => G x - 1*F x*force P r i x) / P.Z r at t
  have h := (div_left_inj' (P.pos hr).ne').mp t
  simp_rw [l,q] at h
  have u := (Observable.const _ B).mul (b i)
  have v := (Observable.const _ (a P i)).mul w
  rw [P.linear hr _ b,P.sub hr g.obs (u.add v),P.add hr u v,P.scale,P.scale] at h
  refine ⟨-P.E r W,P.derivative hr (b i) i,?_⟩
  change (∑ j, precision n P.m i j * P.E r (U j)) + B*P.E r (U i) -
    a P i * (-P.E r W) = _
  linarith only [h]

theorem linear (hr : 0 ≤ r) (i j : Site n) :
    Acts P.m (a P) (c P) i r (fun k => P.Q k j) (δ i j * P.Z r) := by
  have d : Along (e i) (fun x => x j) (fun _ => δ i j) :=
    direction ((grid n P.m).field j) (e i)
  have h := parts P hr i (coord P i j) (Test.const _ _ _) d
  have k := P.scale r (δ i j) (fun _ => 1)
  simp only [mul_one] at k
  rw [k] at h
  exact h

theorem cubic (hr : 0 ≤ r) (i j k l : Site n) :
    Acts P.m (a P) (c P) i r (fun z => P.H z j k l)
      (δ i j * P.Q k l r + δ i k * P.Q l j r + δ i l * P.Q j k r) := by
  let f (x : Space n) := x j * pair k l x
  let g (x : Space n) := δ i j * pair k l x + δ i k * pair l j x + δ i l * pair j k x
  have u (z y b) : Test (law n P.m) (e i) (fun x => δ i z * pair y b x) :=
    (Test.const _ _ _).mul ((coord P i y).mul (coord P i b))
  have d : Along (e i) f g := by
    intro x s
    have t (b) : HasDerivAt (fun w : ℝ => (x + w • e i) b) (δ i b) s :=
      direction ((grid n P.m).field b) (e i) x s
    convert (t j).fun_mul ((t k).fun_mul (t l)) using 1 <;> try rfl
    unfold g pair
    ring
  have h := parts P hr i (F := f)
    ((coord P i j).mul ((coord P i k).mul (coord P i l)))
    (((u j k l).add (u k l j)).add (u l j k)) d
  have v (x : Space n) (z : Site n) : x z * f x = pair z j x * pair k l x :=
    (mul_assoc _ _ _).symm
  simp_rw [v] at h
  rw [P.add hr ((u j k l).obs.add (u k l j).obs) (u l j k).obs,
      P.add hr (u j k l).obs (u k l j).obs,P.scale,P.scale,P.scale] at h
  exact h

def system : System P.m (a P) (c P) where
  mass := P.hm
  coeff := fun i => mul_nonneg (mul_nonneg (by norm_num) P.ht) (P.hw i)
  wick := fun i => mul_nonneg (by norm_num) (MassiveGreen.nonneg P.hm i i)
  Z := P.Z
  Q := P.Q
  D := P.D
  H := P.H
  pos := fun _ hr => P.pos hr
  first := fun _ hr => P.first hr
  norm := fun _ hr => P.norm hr
  cov := fun _ hr => P.covariance hr
  symm := by
    intro i j r
    unfold Model.D Model.Q pair
    have h (x : Space n) : x i * x j = x j * x i := mul_comm _ _
    simp_rw [h]
  cyclic := by
    intro i j k l r
    unfold Model.H
    apply congrArg (P.E r)
    ext x
    unfold pair
    ring
  contQ := fun i j => P.cont (obs P.m i j)
  contD := fun i j => (P.cont (obs P.m i j)).div (P.cont (Observable.const _ 1))
    (fun _ hr => (P.pos hr).ne')
  contH := fun i j k l => P.cont ((obs P.m i j).mul (obs P.m k l))
  finite := P.finite
  diff := fun _ hr => P.diff hr
  linear := fun _ hr => linear P hr
  cubic := fun _ hr => cubic P hr

open LatticeGriffiths (two)

def four (m t : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) (i j k l : Site n) :=
  mean (law n m) (localGrid m w hw).action (fun x => pair i j x * pair k l x) t

/-- Minus the connected fourth moment. -/
def deficit (m t : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) (i j k l : Site n) :=
  let D := two m t w hw
  D i j*D k l + D i k*D l j + D i l*D j k - four m t w hw i j k l

theorem original (F : Space n → ℝ) :
    P.E 0 F / P.Z 0 = mean (law n P.m) (localGrid P.m P.w P.hw).action F P.t := by
  simp only [Model.Z,Model.E,Model.V,mean,raw,Pi.zero_apply,zero_mul,sum_const_zero,
    add_zero,one_mul,neg_mul]

theorem identity (i j k l : Site n) : (system P).K j k l i 0 =
    P.Z 0 * deficit P.m P.t P.w P.hw i j k l := by
  have d (x y : Site n) : P.D x y 0 = two P.m P.t P.w P.hw x y := original P (pair x y)
  have h : P.H i j k l 0 = P.Z 0 * four P.m P.t P.w P.hw i j k l := by
    unfold four
    rw [← original P,mul_div_cancel₀ _ (P.pos le_rfl).ne']
    rfl
  change P.Q i j 0*P.D k l 0 + P.Q i k 0*P.D l j 0 + P.Q i l 0*P.D j k 0 -
    P.H i j k l 0 = _
  simp only [deficit,h,P.norm (r := 0) le_rfl,d]
  ring

/-- Both inequalities have the same temperature and the same two-point
function on every leg. No restriction on area or counterterm size. -/
theorem skeleton {m t : ℝ} {w : Site n → ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (i j k l : Site n) :
    let D := two m t w hw
    0 ≤ deficit m t w hw i j k l ∧
      deficit m t w hw i j k l ≤ 24*t*∑ z, w z * D i z * D z j * D z k * D z l := by
  let R : Model n := ⟨m,t,w,hm,ht,hw⟩
  have p := R.pos (r := 0) le_rfl
  have h := (system R).lebowitz j k l i (r := 0) le_rfl
  have b := TreeMajorant.bound (system R) j k l i (r := 0) le_rfl
  rw [identity] at h b
  refine ⟨nonneg_of_mul_nonneg_right h p,le_of_mul_le_mul_left (b.trans_eq ?_) p⟩
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  change R.Q i z 0 * (6*(4*t*w z)*R.D z j 0*R.D z k 0*R.D z l 0) = R.Z 0 * _
  have d (x y : Site n) : R.D x y 0 = two m t w hw x y := original R (pair x y)
  simp only [R.norm (r := 0) le_rfl,d]
  ring

end
end FromAxioms.LatticeSkeleton
