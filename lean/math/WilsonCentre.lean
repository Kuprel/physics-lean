import math.WilsonHandles
import math.WilsonRare
import math.WilsonCovariants
import math.WilsonPotential

/-!
# The string tension depends only on the action of the centre

Let P be a limit of the Wilson theories on cubic periodic lattices of even side in d ≥ 3 dimensions
(`Limit`), with a compact gauge group G, a faithful unitary representation ρ in the action and any
β > 0. Let S and S' be unitary representations of G such that every element of the centre of G acts
in S and in S' as the same scalar. Then S and S' have the same string tension
(`Limit.centre_tension` in `math.WilsonCentreTension`). If the centre acts trivially in S, then the
string tension of S is zero (`Limit.centre_zero`).

The loops of S' are compared with the loops of S as follows. By `exists_cover` there are local
fields Y_j in one slice with the charge S and the opposite charge of S' such that Σ Y_j* Y_j is
invertible somewhere. Moved copies of them are handles (`Cover.handle`). By `Handle.grow` the
functions Y_j* X grow at most like exp(-σ(T+1/2)n) along two rails of S' at the distance T+1, where
σ is the string tension of S. The sum of Y_j* Y_j adj(Σ Y_i* Y_i) over j is the determinant of
Σ Y_i* Y_i times the unit matrix. Hence 1 - ∏_{i<K} (1 - f_i) times the unit matrix has the same
growth, where f_i are translates of the determinant, scaled to values in [0,1] (`growth_trials`).
By `Limit.rare` the product tends to zero in the mean. So the constant function has this growth, and
this is a bound for the loops of S' (`Limit.centre_loops`).

The theorem says nothing about the size of the tension, and nothing about the continuum limit.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling
open Theory.WilsonPotential
open Theory.WilsonRail hiding Half
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

/-! ## Determinants of sums of squares -/

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem cancel_middle {b x c c' : Matrix I I ℂ} {Y : Matrix I J ℂ} {d d' q e : Matrix J J ℂ}
    (h1 : c' * c = 1) (h2 : d' * d = 1) :
    b * x * c' * (c * Y * d') * (d * q * e) = b * (x * Y * q) * e := by
  calc _ = b * x * (c' * c) * Y * (d' * d) * q * e := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h1,h2,Matrix.mul_one,Matrix.mul_one]
      simp only [Matrix.mul_assoc]

/-- The sum of the squares Y_j* Y_j. -/
def gram (Y : J → Matrix I J ℂ) : Matrix J J ℂ := ∑ j, (Y j)ᴴ * Y j

omit [DecidableEq I] in
/-- Its determinant is a nonnegative real number. -/
theorem gram_det (Y : J → Matrix I J ℂ) :
    0 ≤ (gram Y).det.re ∧ ((gram Y).det.re : ℂ) = (gram Y).det := by
  have p : (gram Y).PosSemidef := Matrix.posSemidef_sum _ fun j _ =>
    Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨a,b⟩ := Complex.nonneg_iff.mp p.det_nonneg
  exact ⟨a,Complex.ext rfl b⟩

/-- The determinant does not change if the Y_j are multiplied by unitary matrices. -/
theorem gram_turn (Y : J → Matrix I J ℂ) {U : Matrix I I ℂ} {V : Matrix J J ℂ} (hU : Uᴴ * U = 1)
    (hV : V * Vᴴ = 1) : (gram fun j => U * Y j * V).det = (gram Y).det := by
  have e : (gram fun j => U * Y j * V) = Vᴴ * gram Y * V := by
    rw [gram,gram,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc _ = Vᴴ * ((Y j)ᴴ * (Uᴴ * U) * Y j) * V := by
          simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]
  rw [e,Matrix.det_mul,Matrix.det_mul,mul_comm (Vᴴ).det,mul_assoc,← Matrix.det_mul,
    mul_eq_one_comm.mp hV,Matrix.det_one,mul_one]

omit [DecidableEq I] in
theorem gram_adjugate (Y : J → Matrix I J ℂ) (r : ℝ) :
    ∑ j, (Y j)ᴴ * (r • (Y j * (gram Y).adjugate)) = (r * (gram Y).det.re) • (1 : Matrix J J ℂ) := by
  simp only [Matrix.mul_smul,← Matrix.mul_assoc]
  rw [← Finset.smul_sum,← Matrix.sum_mul]
  change r • (gram Y * (gram Y).adjugate) = _
  rw [Matrix.mul_adjugate,mul_smul]
  congr 1
  conv_lhs => rw [← (gram_det Y).2]
  ext i j
  simp [Matrix.smul_apply]

end

/-! ## Moved copies of the local fields -/

section
variable [Extra] {G I J : Type} [Group G] [TopologicalSpace G]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {S : Colour G I} {S' : Colour G J}
  {E : Finset Cell} {Y : J → (Cell → G) → Matrix I J ℂ}

/-- The representation (g,h) ↦ S'(g) of G × G. -/
def first (S' : Colour G J) : Colour (G × G) J where
  ρ := S'.ρ.comp (MonoidHom.fst G G)
  cont := S'.cont.comp continuous_fst
  unitary := fun g => S'.unitary g.1

variable (S S') in
/-- The field Y moved n steps along the axis 2, with lines to the sites 0 and e₁. -/
def reach (Y : (Cell → G) → Matrix I J ℂ) (n : ℕ) (x : Cell → G) : Matrix I J ℂ :=
  S.ρ ((x (0,1))⁻¹ * path 2 0 n x) * Y (shift (n • unit 2) x) * S'.ρ (path 2 0 n x)⁻¹

/-- The links of a moved field and of its lines. -/
def span (E : Finset Cell) (n : ℕ) : Finset Cell :=
  insert (0,1) ((Finset.range n).image (fun k => (k • unit 2,(2:Axis))) ∪
    E.image (moved (n • unit 2)))

theorem unit_two (n : ℕ) {a : Axis} (h : a ≠ 2) : (n • unit 2 : Axis → ℤ) a = 0 := by
  simp [unit,h]

theorem Cover.handle [IsTopologicalGroup G] (c : Cover S S' E Y) (j : J) (n : ℕ) :
    Handle S (first S') 0 (span E n) (reach S S' (Y j) n) where
  time := rfl
  side := rfl
  cont := by
    have cs := shift_cont (G := G) (n • unit 2)
    have cp := path_cont (G := G) 2 0 n
    exact ((S.cont.comp ((continuous_apply _).inv.mul cp)).matrix_mul
      ((c.cont j).comp cs)).matrix_mul (S'.cont.comp cp.inv)
  base := fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨rfl,axis10⟩
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      exact ⟨unit_two k axis20.symm,axis20⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_,(c.base i hi).2⟩
    change (i.1 + n • unit 2) 0 = 0
    rw [Pi.add_apply,unit_two n axis20.symm,(c.base i hi).1,add_zero]
  strip := fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨le_rfl,zero_le_one,fun _ => rfl⟩
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      have := unit_two k axis21.symm
      exact ⟨this.ge,this.trans_le zero_le_one,fun _ => this⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have a : (moved (n • unit 2) i).1 1 = i.1 1 := by
      change (i.1 + n • unit 2) 1 = _
      rw [Pi.add_apply,unit_two n axis21.symm,add_zero]
    rw [a]
    exact c.strip i hi
  uses := fun x y k => by
    have a : x (0,1) = y (0,1) := k _ (Finset.mem_insert_self _ _)
    have b : path 2 0 n x = path 2 0 n y := path_local fun l hl => by
      rw [zero_add]
      exact k _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun k => (k • unit 2,(2:Axis))) (Finset.mem_range.mpr hl))))
    have d : Y j (shift (n • unit 2) x) = Y j (shift (n • unit 2) y) := c.uses j _ _ fun e he =>
      k _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))
    rw [reach,reach,a,b,d]
  gauge := fun g x => by
    have o (g : G) : S.ρ g⁻¹ * S.ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have o' (g : G) : S'.ρ g⁻¹ * S'.ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have e1 : (regauge g x (0,1))⁻¹ * path 2 0 n (regauge g x) =
        g (unit 1) * ((x (0,1))⁻¹ * path 2 0 n x) * (g (0 + n • unit 2))⁻¹ := by
      rw [path_regauge,regauge_apply]
      change (g 0 * x (0,1) * (g (0 + unit 1))⁻¹)⁻¹ * _ = _
      rw [zero_add]
      group
    have e2 : (path 2 0 n (regauge g x))⁻¹ =
        g (0 + n • unit 2) * (path 2 0 n x)⁻¹ * (g 0)⁻¹ := by
      rw [path_regauge]
      group
    have m (a b c : G) : S.ρ (a*b*c) = S.ρ a * S.ρ b * S.ρ c := by rw [map_mul,map_mul]
    have m' (a b c : G) : S'.ρ (a*b*c) = S'.ρ a * S'.ρ b * S'.ρ c := by rw [map_mul,map_mul]
    rw [reach,e1,e2,shift_regauge,c.gauge,← S'.unitary,m,m',cancel_middle (o _) (o' _)]
    rfl

/-- The determinant for moved fields. -/
theorem reach_gram (n : ℕ) (x : Cell → G) : (gram fun j => reach S S' (Y j) n x).det =
    (gram fun j => Y j (shift (n • unit 2) x)).det := by
  refine gram_turn _ ?_ ?_
  · rw [← S.unitary,← map_mul,inv_mul_cancel,map_one]
  rw [← S'.unitary,← map_mul,mul_inv_cancel,map_one]

end

section
variable [Extra] {G N I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {S : Colour G I} {S' : Colour G J}
  {E : Finset Cell} {Y : J → (Cell → G) → Matrix I J ℂ}

/-- The constant unit matrix. -/
def whole : C(Cell → G,Frob J) := ContinuousMap.const _ (ofMat 1)

/-- A function of the later slice T+1: the determinant of the local fields divided by M. -/
def trial (c : Cover S S' E Y) (M : ℝ) (T : ℕ) : C(Cell → G,ℝ) :=
  ⟨fun z => (gram fun j => Y j (shift ((T+1) • unit 0) z)).det.re / M,by
    have cs := shift_cont (G := G) ((T+1) • unit 0)
    refine (Complex.continuous_re.comp (Continuous.matrix_det ?_)).div_const M
    exact continuous_finsetSum _ fun j _ =>
      ((c.cont j).comp cs).matrix_conjTranspose.matrix_mul ((c.cont j).comp cs)⟩

/-- **The growth of a determinant times any function of the slices between the rails.** -/
theorem growth_trial [IsProbabilityMeasure P] (c : Cover S S' E Y) (h : Limit R ν β P)
    (hb : 0 < β) (inj : Function.Injective R.ρ) {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean S P r t ≤ Real.exp (-(σ*r*t))) (T : ℕ) (M : ℝ) (n : ℕ)
    {g : C(Cell → G,ℝ)} {F : Finset Cell}
    (hF : ∀ i ∈ F, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1) (ug : Sees F g) :
    Slow (pr P (Frob J)) (WilsonRail.Half (Frob J)) (WilsonRail.trans (rails (first S') 0 T) 1)
      (Real.exp (-(σ*(2*T+1)/2)))
      (lead whole (g * (trial c M T).comp (shiftMap (n • unit 2)))) := by
  classical
  have Fr := h.frame (rails_ahead (G := G) (first S') (d := 0) rfl T)
    (rails_faces (G := G) (first S') (d := 0) rfl T)
  let v : Axis → ℤ := (T+1) • unit 0
  have cs := shift_cont (G := G) v
  let W (j : J) (z : Cell → G) : Matrix I J ℂ := reach S S' (Y j) n (shift v z)
  have cW (j : J) : Continuous (W j) := (c.handle j n).cont.comp cs
  have cB : Continuous fun z => gram fun j => W j z :=
    continuous_finsetSum _ fun j _ => (cW j).matrix_conjTranspose.matrix_mul (cW j)
  let X (j : J) (z : Cell → G) : Matrix I J ℂ :=
    (g z / M) • (W j z * (gram fun j => W j z).adjugate)
  have cX (j : J) : Continuous (X j) :=
    (g.continuous.div_const M).smul ((cW j).matrix_mul cB.matrix_adjugate)
  let ψ (j : J) : C(Cell → G,Frob J) := ⟨fun z => ofMat ((W j z)ᴴ * X j z),
    ofMat_cont.comp ((cW j).matrix_conjTranspose.matrix_mul (cX j))⟩
  let F' := F ∪ (span E n).image (moved v)
  have uW (j : J) : Sees F' (W j) := fun x y k => (c.handle j n).uses _ _ fun e he =>
    k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have uX (j : J) : Sees F' (X j) := fun x y k => by
    have a (j : J) := uW j x y k
    change (g x / M) • (W j x * (gram fun j => W j x).adjugate) =
      (g y / M) • (W j y * (gram fun j => W j y).adjugate)
    simp only [a,ug x y fun e he => k e (Finset.mem_union_left _ he)]
  have e : lead whole (g * (trial c M T).comp (shiftMap (n • unit 2))) = ∑ j, ψ j := by
    ext1 z
    have a := gram_adjugate (fun j => W j z) (g z / M)
    have b : (gram fun j => W j z).det =
        (gram fun j => Y j (shift v (shift (n • unit 2) z))).det := by
      rw [shift_shift,add_comm v,← shift_shift]
      exact reach_gram n (shift v z)
    rw [b] at a
    rw [ContinuousMap.coe_sum,Finset.sum_apply,lead_apply]
    change (g z * ((gram fun j => Y j (shift v (shift (n • unit 2) z))).det.re / M)) • ofMat 1 =
      ∑ j, ofMat ((W j z)ᴴ * X j z)
    rw [← map_sum,a,map_smul]
    congr 1
    ring
  rw [e]
  refine Slow.sum Fr _ fun j _ => (c.handle j n).grow h hb inj s0 loops T (cX j) (F := F')
    (fun i hi => ?_) (uX j) (ψ j) fun z => rfl
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hF i hi
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨a,b⟩ := (c.handle j n).base e he
  have t : (moved v e).1 0 = T+1 := by
    change (e.1 + (T+1) • unit 0) 0 = _
    rw [Pi.add_apply,tick_self,a]
    push_cast
    ring
  exact ⟨b,by omega,t.le⟩

/-- The product of 1 - f over K translates of f. -/
def misses (f : C(Cell → G,ℝ)) (L K : ℕ) : C(Cell → G,ℝ) :=
  ∏ i ∈ Finset.range K, (1 - f.comp (shiftMap ((i*L) • unit 2)))

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem misses_apply (f : C(Cell → G,ℝ)) (L K : ℕ) (z : Cell → G) :
    misses f L K z = ∏ i ∈ Finset.range K, (1 - f (shift ((i*L) • unit 2) z)) :=
  ContinuousMap.prod_apply _ _ _

/-- **The growth of the event that one of K trials succeeds.** -/
theorem growth_trials [IsProbabilityMeasure P] (c : Cover S S' E Y) (h : Limit R ν β P)
    (hb : 0 < β) (inj : Function.Injective R.ρ) {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean S P r t ≤ Real.exp (-(σ*r*t))) (T : ℕ) (M : ℝ) (L K : ℕ) :
    Slow (pr P (Frob J)) (WilsonRail.Half (Frob J)) (WilsonRail.trans (rails (first S') 0 T) 1)
      (Real.exp (-(σ*(2*T+1)/2))) (lead whole (1 - misses (trial c M T) L K)) := by
  classical
  have Fr := h.frame (rails_ahead (G := G) (first S') (d := 0) rfl T)
    (rails_faces (G := G) (first S') (d := 0) rfl T)
  induction K with
  | zero =>
    rw [misses,Finset.prod_range_zero,sub_self,map_zero]
    exact Slow.zero
  | succ K ih =>
    have e : 1 - misses (trial c M T) L (K+1) = (1 - misses (trial c M T) L K) +
        misses (trial c M T) L K * (trial c M T).comp (shiftMap ((K*L) • unit 2)) := by
      rw [misses,Finset.prod_range_succ,← misses]
      ring
    rw [e,map_add]
    refine ih.add Fr (growth_trial c h hb inj s0 loops T M (K*L)
      (F := (Finset.range K).biUnion fun i =>
        (E.image (moved ((T+1) • unit 0))).image (moved ((i*L) • unit 2)))
      (fun i hi => ?_) fun x y k => ?_)
    · obtain ⟨l,_,hi⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨a,b⟩ := c.base e he
      have t : (moved ((l*L) • unit 2) (moved ((T+1) • unit 0) e)).1 0 = T+1 := by
        change (e.1 + (T+1) • unit 0 + (l*L) • unit 2) 0 = _
        rw [Pi.add_apply,Pi.add_apply,tick_self,unit_two _ axis20.symm,a]
        push_cast
        ring
      exact ⟨b,by omega,t.le⟩
    rw [misses_apply,misses_apply]
    refine Finset.prod_congr rfl fun i hi => ?_
    have a (j : J) : Y j (shift ((T+1) • unit 0) (shift ((i*L) • unit 2) x)) =
        Y j (shift ((T+1) • unit 0) (shift ((i*L) • unit 2) y)) := c.uses j _ _ fun e he =>
      k _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he)⟩)
    change 1 - (gram fun j => Y j (shift _ (shift _ x))).det.re / M =
      1 - (gram fun j => Y j (shift _ (shift _ y))).det.re / M
    simp only [a]

omit [Nonempty N] in
variable (S') in
/-- The coefficient of the constant functions is a Wilson loop of S'. -/
theorem whole_mean [Nonempty J] (h : Limit R ν β P) (T n : ℕ) :
    ∫ z, coef whole (rails (first S') 0 T) 1 n z ∂P.map axial =
      Fintype.card J * mean S' P (T+1) (2*n) := by
  have q (z : Cell → G) : coef whole (rails (first S') 0 T) 1 n z =
      Fintype.card J * S'.trace (path 1 ((T+1) • unit 0) (2*n) z * (path 1 0 (2*n) z)⁻¹) := by
    rw [coef,rails_climb,path_twin,path_twin,← rho_inner]
    change ((1 : Matrix J J ℂ)ᴴ * (S'.ρ (path 1 ((T+1) • unit 0) (2*n) z) * 1 *
      (S'.ρ (path 1 0 (2*n) z))ᴴ)).trace.re = ((S'.ρ (path 1 0 (2*n) z))ᴴ *
        S'.ρ (path 1 ((T+1) • unit 0) (2*n) z)).trace.re
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.trace_mul_comm]
  rw [axial_mean (coef_cont _ (rails (first S') 0 T).continuous 1 n),
    ← h.loops_any S' (a := 1) (j := 0) axis10.symm 0 (T+1) (2*n),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have k : S'.trace (loop 1 0 0 (T+1) (2*n) x) = S'.trace (path 1 0 (2*n) (axial x) *
      (path 1 ((T+1) • unit 0) (2*n) (axial x))⁻¹) := by
    rw [← trace_conj S' (line x 0),← loop_regauge]
    change S'.trace (loop 1 0 0 (T+1) (2*n) (axial x)) = _
    rw [loop,path_time,path_time,zero_add,mul_one,inv_one,mul_one]
  rw [q,k,← S'.inverse,mul_inv_rev,inv_inv]

/-- **The loops of S' decay at least like the loops of S.** Here σ is any number such that the loops
of S are bounded by exp(-σ r t). -/
theorem _root_.Theory.WilsonVacuum.Limit.centre_loops [Nonempty J] (h : Limit R ν β P)
    (hb : 0 < β) (inj : Function.Injective R.ρ)
    (same : ∀ z ∈ Subgroup.center G, ∃ c : ℂ, S.ρ z = c • 1 ∧ S'.ρ z = c • 1) {σ : ℝ}
    (s0 : 0 ≤ σ) (loops : ∀ r t : ℕ, mean S P r t ≤ Real.exp (-(σ*r*t))) (T n : ℕ) :
    mean S' P (T+1) (2*n) ≤ Real.exp (-(σ*(2*T+1)*n)) := by
  classical
  have hp := h.prob
  obtain ⟨E,Y,c⟩ := exists_cover ν S S' same
  have a := rails_ahead (G := G) (first S') (d := 0) rfl T
  have f := rails_faces (G := G) (first S') (d := 0) rfl T
  have Fr := h.frame a f
  have card : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have cr := along_cont (G := G) 1
  -- the determinant, scaled to values in [0,1]
  have cD : Continuous fun x : Cell → G => (gram fun j => Y j x).det.re :=
    Complex.continuous_re.comp (Continuous.matrix_det (continuous_finsetSum _ fun j _ =>
      (c.cont j).matrix_conjTranspose.matrix_mul (c.cont j)))
  obtain ⟨M₀,hM₀⟩ := (isCompact_range cD).bddAbove
  let M := max M₀ 1
  have M0 : 0 < M := lt_max_of_lt_right one_pos
  let t := trial c M T
  have t0 (z : Cell → G) : 0 ≤ t z := div_nonneg (gram_det _).1 M0.le
  have t1 (z : Cell → G) : t z ≤ 1 := (div_le_one M0).mpr
    ((hM₀ ⟨shift ((T+1) • unit 0) z,rfl⟩).trans (le_max_left _ _))
  let B := E.image (moved ((T+1) • unit 0))
  have ut : Uses B t := fun x y k => by
    have a (j : J) : Y j (shift ((T+1) • unit 0) x) = Y j (shift ((T+1) • unit 0) y) :=
      c.uses j _ _ fun e he => k _ (Finset.mem_image_of_mem _ he)
    change (gram fun j => Y j (shift _ x)).det.re / M = (gram fun j => Y j (shift _ y)).det.re / M
    simp only [a]
  obtain ⟨x₀,live⟩ := c.live
  have tp : 0 < t (shift (-((T+1) • unit 0)) x₀) := by
    refine div_pos ?_ M0
    have e : shift ((T+1) • unit 0) (shift (-((T+1) • unit 0)) x₀) = x₀ := by
      rw [shift_shift,add_neg_cancel]
      funext i
      simp [shift]
    rw [e]
    refine (gram_det _).1.lt_of_ne' fun z => live ?_
    change (gram fun j => Y j x₀).det = 0
    rw [← (gram_det _).2,z,Complex.ofReal_zero]
  -- disjoint translates
  let L := 2 * B.sup size + 1
  have dis (i j : ℕ) (n : i ≠ j) :
      Disjoint (B.image (moved ((i*L) • unit 2))) (B.image (moved ((j*L) • unit 2))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y,hy,q⟩ := Finset.mem_image.mp h2
    have q2 : (y.1 + (j*L) • unit 2) 2 = (x.1 + (i*L) • unit 2) 2 :=
      congrArg (fun e : Cell => e.1 2) q
    have u (n : ℕ) : (n • unit 2 : Axis → ℤ) 2 = n := by simp [unit]
    rw [Pi.add_apply,Pi.add_apply,u,u] at q2
    have a1 := (coord_le x 2).trans (Finset.le_sup (f := size) hx)
    have a2 := (coord_le y 2).trans (Finset.le_sup (f := size) hy)
    have l0 : (L:ℤ) = 2 * (B.sup size : ℕ) + 1 := by simp only [L]; push_cast; ring
    have d : ((j:ℤ) - i) * L = x.1 2 - y.1 2 := by
      push_cast at q2
      linarith only [q2]
    have d1 : |((j:ℤ) - i) * L| < L := by
      rw [d,l0]
      exact abs_lt.mpr ⟨by omega,by omega⟩
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg L)] at d1
    have d2 : |(j:ℤ) - i| < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) (Int.natCast_nonneg L)
    have d3 := Int.abs_lt_one_iff.mp d2
    omega
  have rare := h.rare (E := B) (fun e he => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact (c.base i hi).2) ut t0 t1 tp (fun i => (i*L) • unit 2) dis
  -- the bound for K trials
  let q : (Cell → G) → ℝ := coef whole (rails (first S') 0 T) 1 n
  have cq : Continuous q := coef_cont _ (rails (first S') 0 T).continuous 1 n
  obtain ⟨Q₀,hQ₀⟩ := (isCompact_range cq.abs).bddAbove
  let Q := max Q₀ 0
  have Q0 : 0 ≤ Q := le_max_right _ _
  have hQ (z : Cell → G) : |q z| ≤ Q := (hQ₀ ⟨z,rfl⟩).trans (le_max_left _ _)
  let γ := Real.exp (-(σ*(2*T+1)/2))
  have key (K : ℕ) : ∫ z, q z ∂P.map axial ≤ γ^(2*n) * Fintype.card J +
      2 * Q * ∫ z, misses t L K z ∂P.map axial := by
    let g : C(Cell → G,ℝ) := 1 - misses t L K
    have cm := (misses t L K).continuous
    have m0 (z : Cell → G) : 0 ≤ misses t L K z := by
      rw [misses_apply]
      exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (t1 _)
    have m1 (z : Cell → G) : misses t L K z ≤ 1 := by
      rw [misses_apply]
      exact Finset.prod_le_one (fun i _ => sub_nonneg.mpr (t1 _)) fun i _ => sub_le_self _ (t0 _)
    have eg (z : Cell → G) : g z = 1 - misses t L K z := rfl
    have half : lead whole g ∈ WilsonRail.Half (Frob J) := by
      refine ⟨(Finset.range K).biUnion fun i => B.image (moved ((i*L) • unit 2)),fun e he => ?_,
        fun x y k => ?_⟩
      · obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
        change 0 ≤ (l.1 + (T+1) • unit 0 + (i*L) • unit 2) 1
        rw [Pi.add_apply,Pi.add_apply,tick_ne _ axis10,unit_two _ axis21.symm]
        have := (c.strip l hl).1
        omega
      have m : misses t L K x = misses t L K y := by
        rw [misses_apply,misses_apply]
        exact Finset.prod_congr rfl fun i hi => congrArg (1 - ·) (ut _ _ fun e he =>
          k _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ he⟩))
      rw [lead_apply,lead_apply,eg,eg,m]
      rfl
    have b := (growth_trials c h hb inj s0 loops T M L K).uniform Fr (I := 0)
      (by rw [pow_zero,Module.End.one_apply]; exact half) n
    rw [Nat.add_zero,pow_zero,Module.End.one_apply,h.pr_lead a f] at b
    have start : pr P (Frob J) (lead whole g) (lead whole g) ≤ Fintype.card J := by
      rw [pr_apply]
      have cl := (lead (whole (G := G) (J := J)) g).continuous
      refine (integral_mono (g := fun _ => (Fintype.card J : ℝ)) (whole_int _
        ((cl.comp cr).inner cl)) (integrable_const _) fun z => ?_).trans_eq (by simp)
      have w : ⟪(ofMat 1 : Frob J),ofMat 1⟫_ℝ = Fintype.card J := by
        rw [inner_mat]
        simp [toMat_ofMat]
      change ⟪g (reflectAlong 1 z) • (ofMat 1 : Frob J),g z • (ofMat 1 : Frob J)⟫_ℝ ≤ _
      rw [real_inner_smul_left,real_inner_smul_right,w,← mul_assoc]
      refine mul_le_of_le_one_left card.le ?_
      rw [eg,eg]
      exact mul_le_one₀ (sub_le_self _ (m0 _)) (sub_nonneg.mpr (m1 _)) (sub_le_self _ (m0 _))
    have b' := b.trans (mul_le_mul_of_nonneg_left start (pow_nonneg (Real.exp_pos _).le _))
    let s : Axis → ℤ := ahead (2*n*1)
    have cs := shift_cont (G := G) s
    have i1 := mean_real (h.axial_mirror (a := 1) axis10) cm
    have i2 := mean_real (h.axial_shift (a := s) (ahead_time _)) cm
    have cg := g.continuous
    have diff : ∫ z, q z ∂P.map axial ≤
        ∫ z, (g (reflectAlong 1 z) * g (shift s z) * q z +
          (Q * misses t L K (reflectAlong 1 z) + Q * misses t L K (shift s z))) ∂P.map axial := by
      refine integral_mono (whole_int _ cq) (whole_int _ (by fun_prop)) fun z => ?_
      dsimp only
      rw [eg,eg]
      have u0 := m0 (reflectAlong 1 z)
      have v0 := m0 (shift s z)
      have u1 := m1 (reflectAlong 1 z)
      generalize misses t L K (reflectAlong 1 z) = u at u0 u1
      generalize misses t L K (shift s z) = v at v0
      have w0 : 0 ≤ u + v - u*v := by nlinarith only [u0,v0,u1]
      have w1 : (u + v - u*v) * q z ≤ (u + v - u*v) * Q :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hQ z)) w0
      have w2 : 0 ≤ u*v*Q := mul_nonneg (mul_nonneg u0 v0) Q0
      linarith only [w1,w2]
    refine diff.trans ?_
    rw [integral_add (whole_int _ (by fun_prop)) (whole_int _ (by fun_prop)),
      integral_add (whole_int _ (by fun_prop)) (whole_int _ (by fun_prop)),integral_const_mul,
      integral_const_mul,i1,i2]
    have b'' : ∫ z, g (reflectAlong 1 z) * g (shift s z) * q z ∂P.map axial ≤
      γ^(2*n) * Fintype.card J := b'
    linarith only [b'']
  have lim : Tendsto (fun K : ℕ => γ^(2*n) * Fintype.card J +
      2 * Q * ∫ z, misses t L K z ∂P.map axial) atTop
        (𝓝 (γ^(2*n) * Fintype.card J + 2 * Q * 0)) := by
    simp only [misses_apply]
    exact (rare.const_mul _).const_add _
  have last := ge_of_tendsto' lim key
  change ∫ z, coef whole (rails (first S') 0 T) 1 n z ∂P.map axial ≤ _ at last
  rw [whole_mean S' h T n,mul_zero,add_zero,mul_comm] at last
  refine (le_of_mul_le_mul_right last card).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end

end
end Theory.WilsonScreening
