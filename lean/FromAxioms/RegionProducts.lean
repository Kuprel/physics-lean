import FromAxioms.RegionLimit
import FromAxioms.FieldProducts

/-!
# Independence of the exterior for signed products

Polarize inside a subspace of the actual bulk algebra. The radius is
uniform in the mesh and both exterior interactions. No positivity or
ordering of the supports of the individual fields is required.
-/
namespace FromAxioms.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology
open QuarticTori (sizes)
open SchwingerLimit (along)
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t)

def expect {n : ℕ} {w : Site n → ℝ} (hw : Region w) : algebra ht →ₗ[ℝ] ℝ where
  toFun F := mean (law n 1) (ShellEstimates.V hw.pos) (F.val n) t
  map_add' F G := HermiteResponse.add (ShellEstimates.stable hw.pos) ht.1.le
    (obs ht F n) (obs ht G n)
  map_smul' r F := HermiteResponse.scale (V := ShellEstimates.V hw.pos) (t := t) (f := F.val n) r

def Insensitive (F : algebra ht) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ {n : ℕ} {w v : Site n → ℝ} (hw : Region w) (hv : Region v),
      (∀ z, radius z ≤ R → w z = v z) → |expect ht hw F - expect ht hv F| < ε

def good : Submodule ℝ (algebra ht) where
  carrier := {F | Insensitive ht F}
  zero_mem' := by
    intro ε u
    exact ⟨1,one_pos,fun _ _ _ => by simpa using u⟩
  add_mem' := by
    intro F G f g ε u
    obtain ⟨r,p,a⟩ := (show Insensitive ht F from f) (ε/2) (half_pos u)
    obtain ⟨s,_,b⟩ := (show Insensitive ht G from g) (ε/2) (half_pos u)
    refine ⟨max r s,p.trans_le (le_max_left _ _),?_⟩
    intro n w v hw hv e
    have x := a hw hv (fun z h => e z (h.trans (le_max_left _ _)))
    have y := b hw hv (fun z h => e z (h.trans (le_max_right _ _)))
    rw [map_add,map_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt (by linarith only [x,y])
  smul_mem' := by
    intro c F f ε u
    obtain ⟨r,p,a⟩ := (show Insensitive ht F from f) (ε/(|c|+1)) (by positivity)
    refine ⟨r,p,?_⟩
    intro n w v hw hv e
    have x := (lt_div_iff₀ (by positivity : 0 < |c|+1)).mp (a hw hv e)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul]
    linarith only [x,abs_nonneg (expect ht hw F - expect ht hv F)]

def Allowed (x : algebra ht) :=
  ∃ (M r : ℝ) (f : ∀ n, Site n → ℝ) (h : ∀ n, Sample M (f n)),
    (∀ n, Supported (f n) r) ∧ x = field ht h

theorem combine {x y : algebra ht} (a : Allowed ht x) (b : Allowed ht y)
    {s : ℝ} (p : 0 ≤ s) : Allowed ht (x+s • y) := by
  obtain ⟨M,r,f,u,d,rfl⟩ := a
  obtain ⟨N,q,g,v,e,rfl⟩ := b
  let z (n : ℕ) (i : Site n) := f n i+s*g n i
  have h (n : ℕ) : Sample (M+s*N) (z n) := by
    refine ⟨fun i => add_nonneg ((u n).pos i) (mul_nonneg p ((v n).pos i)),
      fun i => ?_,?_⟩
    · rw [add_mul,mul_assoc]
      exact add_le_add ((u n).cell i) (mul_le_mul_of_nonneg_left ((v n).cell i) p)
    simp only [z,sum_add_distrib,← mul_sum]
    exact add_le_add (u n).total (mul_le_mul_of_nonneg_left (v n).total p)
  refine ⟨_,max r q,z,h,?_,?_⟩
  · intro n i hi
    by_cases l : f n i = 0
    · have k : g n i ≠ 0 := by intro a; exact hi (by simp [z,l,a])
      exact (e n i k).trans (le_max_right _ _)
    exact (d n i l).trans (le_max_left _ _)
  apply Subtype.ext
  funext n x
  change PolynomialComparison.X (f n) x + s*PolynomialComparison.X (g n) x =
    PolynomialComparison.X (z n) x
  simp only [PolynomialComparison.X,z,add_mul,sum_add_distrib,mul_sum,mul_assoc]

def Rich (u : algebra ht) := ∀ x, Allowed ht x → ∀ k : ℕ, u*x^k ∈ good ht

theorem one (hs : 2*t ≤ UniformClustering.radius) : Rich ht 1 := by
  rintro _ ⟨M,r,f,h,a,rfl⟩ k
  rw [one_mul]
  intro ε u
  obtain ⟨R,p,z⟩ := RegionLimit.uniform ht.1.le hs M r k (h 0).nn u
  refine ⟨R,p,?_⟩
  intro n w v hw hv e
  exact z hw hv (h n) (a n) e

theorem more {u y : algebra ht} (p : Rich ht u) (q : Allowed ht y) : Rich ht (u*y) :=
  fun _ h _ => FieldProducts.extract _ _ _ _ _ (fun _ hs => p _ (combine ht h q hs) _)

def Compact (f : Test) := HasCompactSupport (fun z => f z)

theorem part_allowed {f : Test} (a : Compact f) :
    Allowed ht (field ht (samplePart f)) := by
  have c : IsCompact (tsupport fun z => f z) := a
  obtain ⟨r,u⟩ := c.isBounded.subset_closedBall 0
  refine ⟨_,2*r,_,samplePart f,?_,rfl⟩
  intro n i h
  have e : f (point i) ≠ 0 := by
    intro k
    exact h (by simp [BulkDistribution.part,BulkDistribution.coeff,k])
  have p := Metric.mem_closedBall.mp (u (subset_tsupport (fun z => f z) e))
  rw [dist_zero_right,point,Prod.norm_def,norm_eq_abs,norm_eq_abs] at p
  rw [radial]
  linarith only [(max_le_iff.mp p).1,(max_le_iff.mp p).2]

theorem next {u : algebra ht} (p : Rich ht u) {f : Test} (a : Compact f) :
    Rich ht (u*Φ ht f) := by
  have b : Compact (-f) := HasCompactSupport.neg a
  intro x h k
  change u*(field ht (samplePart f)-field ht (samplePart (-f)))*x^k ∈ _
  rw [mul_sub,sub_mul]
  exact (good ht).sub_mem (more ht p (part_allowed ht a) x h k)
    (more ht p (part_allowed ht b) x h k)

theorem products (hs : 2*t ≤ UniformClustering.radius) {I : Type} (s : Finset I)
    (f : I → Test) (h : ∀ i ∈ s, Compact (f i)) :
    Insensitive ht (∏ i ∈ s, Φ ht (f i)) := by
  classical
  have e : Rich ht (∏ i ∈ s, Φ ht (f i)) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty]; exact one ht hs
    | @insert i s a b =>
      rw [prod_insert a,mul_comm]
      exact next ht (b (fun j hj => h j (mem_insert_of_mem hj))) (h i (mem_insert_self _ _))
  have z : Compact 0 := HasCompactSupport.zero
  simpa only [pow_zero,mul_one] using
    (show Insensitive ht _ from e _ (part_allowed ht z) 0)

end
end FromAxioms.RegionProducts

/-!
# Moment bounds simultaneous over all exterior interactions
-/
namespace FromAxioms.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t)
variable {n : ℕ} {w : Site n → ℝ}

theorem normalized (hw : Region w) : expect ht hw 1 = 1 :=
  HermiteResponse.const (ShellEstimates.stable hw.pos) ht.1.le 1

theorem positive (hw : Region w) (F : algebra ht) : 0 ≤ expect ht hw (F^2) := by
  have h := (ShellEstimates.stable hw.pos).partition ht.1.le
  exact div_nonneg (MeasureTheory.integral_nonneg (fun x => mul_nonneg (sq_nonneg (F.val n x))
    (exp_pos _).le)) h.le

theorem schwarz (hw : Region w) (F G : algebra ht) :
    expect ht hw (F*G)^2 ≤ expect ht hw (F^2) * expect ht hw (G^2) := by
  have h (r : ℝ) : 0 ≤ expect ht hw (F^2)*(r*r) +
      (2 * expect ht hw (F*G))*r + expect ht hw (G^2) := by
    have e : (r • F + G)^2 = (r*r) • (F^2) + (2*r) • (F*G) + G^2 := by
      simp only [Algebra.smul_def,map_mul,map_ofNat]
      ring
    have z := positive ht hw (r • F + G)
    rw [e,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at z
    linarith only [z]
  have d := discrim_le_zero h
  unfold discrim at d
  linarith only [d]

def Bdd (F : algebra ht) :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {w : Site n → ℝ} (hw : Region w),
    expect ht hw ((F^k)^2) ≤ C

theorem bdd_one : Bdd ht 1 := by
  intro k
  refine ⟨1,zero_le_one,?_⟩
  intro n w hw
  rw [one_pow,one_pow,normalized]

theorem bdd_field {M : ℝ} {f : ∀ n, Site n → ℝ} (h : ∀ n, Sample M (f n)) :
    Bdd ht (field ht h) := by
  intro k
  refine ⟨PowerClustering.gauss (ShellEstimates.B M) (k*2),
    PowerClustering.gpos (ShellEstimates.posB _) _,?_⟩
  intro n w hw
  have a : WickTail.Local w (∑ i, w i) := ⟨hw.pos,hw.cell,le_rfl⟩
  rw [← pow_mul]
  exact (ShellEstimates.moment ht.1.le ht.2.1 a (h n) (k*2)).2

theorem Bdd.pow {F : algebra ht} (b : Bdd ht F) (p : ℕ) : Bdd ht (F^p) := by
  intro k
  simp_rw [← pow_mul F p k]
  exact b (p*k)

theorem Bdd.mul {F G : algebra ht} (u : Bdd ht F) (v : Bdd ht G) : Bdd ht (F*G) := by
  intro k
  obtain ⟨a,p,h⟩ := u (k*2)
  obtain ⟨b,q,g⟩ := v (k*2)
  refine ⟨a+b,add_nonneg p q,?_⟩
  intro n w hw
  have c := positive ht hw ((F^k)^2 - (G^k)^2)
  rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add] at c
  have y := h hw
  have z := g hw
  rw [pow_mul] at y z
  rw [mul_pow,mul_pow]
  linarith only [c,y,z,positive ht hw ((F^k)^2),positive ht hw ((G^k)^2)]

end
end FromAxioms.RegionProducts

/-!
# Removing the compact support requirement uniformly in the region
-/
namespace FromAxioms.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t)
open MassiveGreen
open PolynomialComparison (X form)
variable {n : ℕ} {w : Site n → ℝ} {M δ : ℝ}

include ht in
theorem row (hw : Region w) {f : Site n → ℝ} (m : ∑ j, |f j| ≤ M)
    (p : 0 < δ) (h : ∀ j, |f j| ≤ δ^2 * spacing n^2) (i : Site n) :
    ∑ j, |f j| * LatticeGriffiths.two 1 t w hw.pos i j ≤ δ^2 + δ*(M+324) := by
  have a (j : Site n) : |f j| * LatticeGriffiths.two 1 t w hw.pos i j ≤ δ^2*spacing n^2*green 1 i j +
      δ * (|f j| + spacing n^2 * TorusDecay.u i j ^ 2) := by
    have r := UniformClustering.trial le_rfl ht.1.le ht.2.1
      hw.pos hw.cell
    refine (mul_le_mul_of_nonneg_left (r.upper i j) (abs_nonneg (f j))).trans ?_
    rw [mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right (h j) (nonneg zero_lt_one i j))
    rcases le_total (TorusDecay.u i j) δ with w|w
    · rw [mul_comm |f j|]
      exact mul_le_mul w (le_add_of_nonneg_right (by positivity)) (abs_nonneg _) p.le
    have k : 0 ≤ TorusDecay.u i j := p.le.trans w
    refine (mul_le_mul_of_nonneg_right (h j) k).trans ?_
    rw [mul_add]
    apply le_add_of_nonneg_of_le (by positivity)
    have e := mul_le_mul_of_nonneg_left w (mul_nonneg
      (mul_nonneg p.le (sq_nonneg (spacing n))) k)
    linarith only [e]
  have q := sum_le_sum (s := univ) fun j _ => a j
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,mul_assoc] at q
  have c := MassiveGreen.mass zero_lt_one i
  rw [one_mul] at c
  rw [c,mul_one] at q
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add m (TorusDecay.volume i)) p.le))


theorem small {g : ∀ n, Site n → ℝ} (a : ∀ n, Sample M (g n))
    (hw : Region w) (p : 0 < δ) (h : ∀ j, g n j ≤ δ^2 * spacing n^2) :
    expect ht hw (field ht a ^ 2) ≤ M * (δ^2 + δ*(M+324)) := by
  let P := ShellProbes.model ht.1.le hw.pos
  have q := a n
  have m := q.nn
  have b : form P (g n) (g n) ≤ M * (δ^2 + δ*(M+324)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q.total (by positivity))
    unfold P form
    simp_rw [ShellProbes.pair]
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (q.pos i)
    have r := row ht hw (f := g n) (M := M) (by simpa only [abs_of_nonneg (q.pos _)]
      using q.total) p (fun j => by rw [abs_of_nonneg (q.pos j)]; exact h j) i
    simpa only [abs_of_nonneg (q.pos _),mul_comm (g n _)] using r
  change mean (law n 1) (ShellEstimates.V hw.pos) (ShellEstimates.Y (g n) 2) t ≤ _
  rw [ShellEstimates.identity ht.1.le]
  refine (PowerClustering.moments P q.pos b 2 le_rfl).trans_eq ?_
  norm_num [PowerClustering.gauss]

def front (f : Test) (r : ℝ) (n : ℕ) (i : Site n) :=
  if radius i ≤ r then BulkDistribution.part f i else 0

def rest (f : Test) (r : ℝ) (n : ℕ) (i : Site n) :=
  if radius i ≤ r then 0 else BulkDistribution.part f i

theorem sample {f g : Site n → ℝ} (a : Sample M f) (p : 0 ≤ g) (q : g ≤ f) : Sample M g :=
  ⟨p,fun i => (q i).trans (a.cell i),(sum_le_sum fun i _ => q i).trans a.total⟩

theorem front_bound (f : Test) (r : ℝ) (n : ℕ) : Sample (16*size f) (front f r n) := by
  have p := (samplePart f n).pos
  apply sample (samplePart f n)
  · intro i; unfold front; split; exacts [p i,le_rfl]
  intro i; unfold front; split; exacts [le_rfl,p i]

theorem rest_bound (f : Test) (r : ℝ) (n : ℕ) : Sample (16*size f) (rest f r n) := by
  have p := (samplePart f n).pos
  apply sample (samplePart f n)
  · intro i; unfold rest; split; exacts [le_rfl,p i]
  intro i; unfold rest; split; exacts [p i,le_rfl]

theorem split (f : Test) (r : ℝ) :
    field ht (samplePart f) = field ht (front_bound f r) + field ht (rest_bound f r) := by
  apply Subtype.ext
  funext n x
  change X (BulkDistribution.part f) x = X (front f r n) x + X (rest f r n) x
  rw [X,X,X,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold front rest
  split <;> simp

theorem front_allowed (f : Test) (r : ℝ) : Allowed ht (field ht (front_bound f r)) := by
  refine ⟨_,r,_,front_bound f r,?_,rfl⟩
  intro n i h
  exact le_of_not_gt (fun p => h (if_neg p.not_ge))

theorem tiny (f : Test) (p : 0 < δ) :
    ∃ r : ℝ, ∀ {n : ℕ} (i : Site n), rest f r n i ≤ δ^2 * spacing n^2 := by
  obtain ⟨r,u⟩ := BulkTransport.far f (sq_pos_of_pos p)
  refine ⟨2*r,?_⟩
  intro n i
  unfold rest
  split
  · positivity
  next b =>
    have a : r < ‖point i‖ := by
      rw [radial] at b
      rw [point,Prod.norm_def,norm_eq_abs,norm_eq_abs]
      exact lt_of_not_ge (fun v => b (by linarith only [(max_le_iff.mp v).1,(max_le_iff.mp v).2]))
    unfold BulkDistribution.part BulkDistribution.coeff
    apply max_le _ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (u _ a)) (sq_nonneg _)

end
end FromAxioms.RegionProducts

/-!
# Arbitrary finite products of real Schwartz fields
-/
namespace FromAxioms.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t)

theorem approximate {F : algebra ht} (a : Bdd ht F) (f : Test) {ε : ℝ} (p : 0 < ε) :
    ∃ r : ℝ, ∀ {n : ℕ} {w : Site n → ℝ} (hw : Region w),
      |expect ht hw (field ht (rest_bound f r) * F)| < ε := by
  obtain ⟨B,b,c⟩ := a 1
  simp only [pow_one] at c
  let M := 16*size f
  have z : 0 ≤ M := (samplePart f 0).nn
  have q : Tendsto (fun δ : ℝ => √(M * (δ^2 + δ*(M+324)) * B)) (𝓝[>] 0) (𝓝 0) := by
    have k : Continuous (fun δ : ℝ => √(M * (δ^2 + δ*(M+324)) * B)) := by fun_prop
    simpa using (k.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have k : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,u,e⟩ := (k.and (q.eventually (gt_mem_nhds p))).exists
  change 0 < δ at u
  obtain ⟨r,h⟩ := tiny f u
  refine ⟨r,?_⟩
  intro n w hw
  refine lt_of_le_of_lt ?_ e
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (schwarz ht hw _ _).trans (mul_le_mul (small ht (rest_bound f r) hw u h)
    (c hw) (positive ht hw _) (by change 0 ≤ M * _; positivity))

theorem extend {u : algebra ht} (a : Rich ht u) (b : Bdd ht u) (f : Test) :
    Rich ht (u * field ht (samplePart f)) := by
  intro x h k
  have d : Bdd ht x := by
    obtain ⟨M,r,g,y,z,rfl⟩ := h
    exact bdd_field ht y
  intro ε p
  have l : 0 < ε/3 := by positivity
  obtain ⟨r,v⟩ := approximate ht (Bdd.mul ht b (Bdd.pow ht d k)) f l
  have i : Insensitive ht (u * field ht (front_bound f r) * x^k) :=
    more ht a (front_allowed ht f r) x h k
  obtain ⟨R,z,g⟩ := i (ε/3) l
  refine ⟨R,z,?_⟩
  intro n w y hw hy e
  have q : u * field ht (samplePart f) * x^k =
      u * field ht (front_bound f r) * x^k + field ht (rest_bound f r) * (u*x^k) := by
    rw [split ht f r]
    ring
  rw [q,map_add,map_add,add_sub_add_comm]
  refine (abs_add_le _ _).trans_lt ?_
  have m := g hw hy e
  have j := (abs_sub_le (expect ht hw (field ht (rest_bound f r) * (u*x^k))) 0
    (expect ht hy (field ht (rest_bound f r) * (u*x^k))))
  rw [sub_zero,zero_sub,abs_neg] at j
  linarith only [m,j,v hw,v hy]

theorem finite (hs : 2*t ≤ UniformClustering.radius) {I : Type} (s : Finset I) (f : I → Test) :
    Insensitive ht (∏ i ∈ s, Φ ht (f i)) := by
  classical
  have a (u : algebra ht) (a : Rich ht u) (b : Bdd ht u) :
      u * (∏ i ∈ s, Φ ht (f i)) ∈ good ht := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      have z : Compact 0 := HasCompactSupport.zero
      simpa only [prod_empty,pow_zero] using a _ (part_allowed ht z) 0
    | @insert i s h ih =>
      rw [prod_insert h,← mul_assoc]
      change u*(field ht (samplePart (f i))-field ht (samplePart (-(f i))))* _ ∈ _
      rw [mul_sub,sub_mul]
      exact (good ht).sub_mem
        (ih _ (extend ht a b _) (Bdd.mul ht b (bdd_field ht _)))
        (ih _ (extend ht a b _) (Bdd.mul ht b (bdd_field ht _)))
  have q := a 1 (one ht hs) (bdd_one ht)
  rw [one_mul] at q
  exact q

end
end FromAxioms.RegionProducts

/-!
# Replacing the full torus by any growing interaction region

The observation, state and weak coupling are those used in the
Hamiltonian construction. The interaction can grow in any shape and
at any speed. The filter choosing the bulk state stays fixed.
-/
namespace FromAxioms.RegionProducts
open QuarticLattice StableTilt BulkDistribution BulkState
open WindowGeometry
open BulkCorrelations (Sample)
open Finset Real Filter Topology
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t)
open QuarticTori (sizes)
open SchwingerLimit (along)

def whole (n : ℕ) (_ : Site n) := spacing n ^ 2

theorem every (n : ℕ) : Region (whole n) :=
  ⟨fun _ => sq_nonneg _,fun _ => le_rfl⟩

def Growing (w : ∀ n, Site n → ℝ) :=
  ∀ R : ℝ, 0 < R → ∀ᶠ n in along QuarticTori.sizes,
    ∀ i, radius i ≤ R → w n i = spacing n ^ 2

variable {w : ∀ n, Site n → ℝ}

theorem same (hs : 2*t ≤ UniformClustering.radius) (hw : ∀ n, Region (w n))
    (a : Growing w) {I : Type} (s : Finset I) (f : I → Test) :
    Tendsto (fun n => expect ht (hw n) (∏ i ∈ s, Φ ht (f i)))
      (along QuarticTori.sizes) (𝓝 (state ht (∏ i ∈ s, Φ ht (f i)))) := by
  let F := ∏ i ∈ s, Φ ht (f i)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε u
  obtain ⟨R,p,b⟩ := finite ht hs s f (ε/2) (half_pos u)
  have e := Metric.tendsto_nhds.mp (BulkState.tendsto ht F) (ε/2) (half_pos u)
  filter_upwards [a R p,e] with n h k
  have z : dist (expect ht (hw n) F) (eval ht F n) < ε/2 := by
    rw [Real.dist_eq]
    exact b (hw n) (every n) h
  exact (dist_triangle _ (eval ht F n) _).trans_lt (by
    change dist (expect ht (hw n) F) (eval ht F n) + dist (eval ht F n) (state ht F) < ε
    linarith only [z,k])

def moment {n : ℕ} {w : Site n → ℝ} (hw : Region w) (t : ℝ)
    {I : Type} (s : Finset I) (f : I → Test) :=
  mean (law n 1) (ShellEstimates.V hw.pos)
    (fun x => ∏ i ∈ s, PolynomialComparison.X (BulkDistribution.coeff (f i)) x) t

theorem apply {n : ℕ} {v : Site n → ℝ} (hv : Region v) {I : Type}
    (s : Finset I) (f : I → Test) :
    expect ht hv (∏ i ∈ s, Φ ht (f i)) = moment hv t s f := by
  classical
  have e (x : Space n) :
      (∏ i ∈ s, Φ ht (f i)).val n x =
        ∏ i ∈ s, PolynomialComparison.X (BulkDistribution.coeff (f i)) x := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty,prod_empty]; rfl
    | @insert i s p u =>
      rw [prod_insert p,prod_insert p]
      change (smear ht (f i)).val n x * (∏ j ∈ s, Φ ht (f j)).val n x = _
      rw [read,u]
  change mean _ _ _ _ = _
  unfold moment
  rw [funext e]

theorem growing (hs : 2*t ≤ UniformClustering.radius) (hw : ∀ n, Region (w n))
    (a : Growing w) {I : Type} (s : Finset I) (f : I → Test) :
    Tendsto (fun n => moment (hw n) t s f) (along QuarticTori.sizes)
      (𝓝 (state ht (∏ i ∈ s, Φ ht (f i)))) := by
  simp_rw [← apply ht]
  exact same ht hs hw a s f

end
end FromAxioms.RegionProducts
