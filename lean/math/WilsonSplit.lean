import math.WilsonCentreTension
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Function

/-!
# Strings can split: the string tension is subadditive

Let P be a limit of the Wilson theories on cubic periodic lattices of even side in d ≥ 3 dimensions
(`Limit`), with a compact gauge group G, a faithful unitary representation in the action and any
β > 0. Let S and S' be unitary representations of G. If P clusters in the mean along one axis
(`Clusters`), then σ(S ⊗ S') ≤ σ(S) + σ(S') for the string tensions (`Limit.split_tension`).

Proof. Take a loop of S and a parallel loop of S' at the distance n. The two pairs of parallel sides
are two rails of the representation (g,h) ↦ S(g) ⊗ S'(h) of G × G. A line of S' from the site n to
the site 0 is a handle (`tie`) which joins the charges of S and S' to one charge of S ⊗ S'. It is
unitary. So by `Handle.grow` the constant function grows at most like exp(-σ(T+1/2)n), where
σ = σ(S ⊗ S'). This bounds the mean of the product of the two loops by exp(-σ(2T+1)n), for every
distance (`Limit.pair_loops`). Since P clusters, the average over the distance is the product of
the mean loops (`Limit.split_loops`).

`Clusters` holds if the translation along that axis is ergodic (`clusters_ergodic`), and it holds
for d = 4 and β ≤ 1/1152 (`Limit.clusters_strong`). It is a hypothesis because a limit can be a
mixture of phases. It is not proved here for all β.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling
open Theory.WilsonRail hiding Half
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Kronecker
noncomputable section

/-! ## Products of representations -/

section
variable {G I J : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- The representation (g,h) ↦ S(g) ⊗ S'(h) of G × G. -/
def duo (S : Colour G I) (S' : Colour G J) : Colour (G × G) (I × J) where
  ρ :=
    { toFun := fun g => S.ρ g.1 ⊗ₖ S'.ρ g.2
      map_one' := by
        rw [Prod.fst_one,Prod.snd_one,map_one,map_one]
        exact Matrix.one_kronecker_one
      map_mul' := fun g h => by
        rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul]
        exact Matrix.mul_kronecker_mul _ _ _ _ }
  cont := continuous_matrix fun i j =>
    ((S.cont.comp continuous_fst).matrix_elem i.1 j.1).mul
      ((S'.cont.comp continuous_snd).matrix_elem i.2 j.2)
  unitary := fun g => by
    change S.ρ g.1⁻¹ ⊗ₖ S'.ρ g.2⁻¹ = (S.ρ g.1 ⊗ₖ S'.ρ g.2)ᴴ
    rw [S.unitary,S'.unitary,Matrix.conjTranspose_kronecker]

/-- The tensor product S ⊗ S'. -/
def tensor (S : Colour G I) (S' : Colour G J) : Colour G (I × J) where
  ρ := (duo S S').ρ.comp ((MonoidHom.id G).prod (MonoidHom.id G))
  cont := (duo S S').cont.comp (continuous_id.prodMk continuous_id)
  unitary := fun g => (duo S S').unitary (g,g)

theorem tensor_scalar {S : Colour G I} {S' : Colour G J} {g : G} {a b : ℂ} (h : S.ρ g = a • 1)
    (h' : S'.ρ g = b • 1) : (tensor S S').ρ g = (a*b) • 1 := by
  change S.ρ g ⊗ₖ S'.ρ g = _
  rw [h,h',Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul]

/-- The character. -/
def char (S : Colour G I) (g : G) : ℂ := (S.ρ g).trace

theorem char_cont (S : Colour G I) : Continuous (char S) := S.cont.matrix_trace

theorem char_mul (S : Colour G I) (g h : G) : char S (g*h) = char S (h*g) := by
  rw [char,char,map_mul,map_mul,Matrix.trace_mul_comm]

theorem char_conj (S : Colour G I) (g h : G) : char S (g*h*g⁻¹) = char S h := by
  rw [char_mul,← mul_assoc,inv_mul_cancel,one_mul]

theorem char_inv (S : Colour G I) (g : G) : char S g⁻¹ = star (char S g) := by
  rw [char,S.unitary,Matrix.trace_conjTranspose,char]

theorem char_duo (S : Colour G I) (S' : Colour G J) (g : G × G) :
    char (duo S S') g = char S g.1 * char S' g.2 := Matrix.trace_kronecker _ _

theorem char_re [Nonempty I] (S : Colour G I) (g : G) :
    (char S g).re = Fintype.card I * S.trace g := by
  have c : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Colour.trace,mul_div_cancel₀ _ c]
  rfl

end

/-! ## The handle -/

section
variable [Extra] {G I J : Type} [Group G] [TopologicalSpace G]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A line of S' along the axis 2 from the site n to the site 0, and one link of S ⊗ S'. -/
def tie (S : Colour G I) (S' : Colour G J) (n : ℕ) (x : Cell → G) : Matrix (I × J) (I × J) ℂ :=
  (duo S S').ρ ((x (0,1))⁻¹,(x (0,1))⁻¹ * path 2 0 n x)

/-- The links of the handle. -/
def knot (n : ℕ) : Finset Cell := insert (0,1) ((Finset.range n).image fun k => (k • unit 2,2))

theorem tie_handle [IsTopologicalGroup G] (S : Colour G I) (S' : Colour G J) (n : ℕ) :
    Handle (tensor S S') (duo S S') (n • unit 2) (knot n) (tie S S' n) where
  time := unit_two n axis20.symm
  side := unit_two n axis21.symm
  cont := (duo S S').cont.comp ((continuous_apply _).inv.prodMk
    ((continuous_apply _).inv.mul (path_cont _ _ _)))
  base := fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨rfl,axis10⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨unit_two k axis20.symm,axis20⟩
  strip := fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨le_rfl,zero_le_one,fun _ => rfl⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    have := unit_two k axis21.symm
    exact ⟨this.ge,this.trans_le zero_le_one,fun _ => this⟩
  uses := fun x y k => by
    have a : x (0,1) = y (0,1) := k _ (Finset.mem_insert_self _ _)
    have b : path 2 0 n x = path 2 0 n y := path_local fun l hl => by
      rw [zero_add]
      exact k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
        (fun k => (k • unit 2,(2:Axis))) (Finset.mem_range.mpr hl)))
    rw [tie,tie,a,b]
  gauge := fun g x => by
    have e : ((regauge g x (0,1))⁻¹,(regauge g x (0,1))⁻¹ * path 2 0 n (regauge g x)) =
        (g (unit 1),g (unit 1)) * ((x (0,1))⁻¹,(x (0,1))⁻¹ * path 2 0 n x) *
          (g 0,g (n • unit 2))⁻¹ := by
      rw [path_regauge,regauge_apply]
      refine Prod.ext ?_ ?_
      · change (g 0 * x (0,1) * (g (0 + unit 1))⁻¹)⁻¹ = g (unit 1) * (x (0,1))⁻¹ * (g 0)⁻¹
        rw [zero_add]
        group
      change (g 0 * x (0,1) * (g (0 + unit 1))⁻¹)⁻¹ * (g 0 * path 2 0 n x *
        (g (0 + n • unit 2))⁻¹) = g (unit 1) * ((x (0,1))⁻¹ * path 2 0 n x) * (g (n • unit 2))⁻¹
      rw [zero_add,zero_add]
      group
    rw [tie,e,map_mul,map_mul]
    rfl

theorem tie_unit (S : Colour G I) (S' : Colour G J) (n : ℕ) (x : Cell → G) :
    (tie S S' n x)ᴴ * tie S S' n x = 1 := by
  rw [tie,← (duo S S').unitary,← map_mul,inv_mul_cancel,map_one]

end

/-! ## Reflections of loops -/

section
variable [Extra] {G I : Type} [Group G]

theorem path_head (a : Axis) (v : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path a v (n+1) x = x (v,a) * path a (v + unit a) n x := by
  rw [add_comm,path_add,path_one,one_smul]

theorem turned_step (v : Axis → ℤ) : turned (v + unit 1) + unit 1 = turned v := by
  funext b
  by_cases k : b = 1
  · subst k; simp [turned,unit]
  simp [turned,unit,k]

/-- A line along the axis 1 is reversed by the reflection of this axis. -/
theorem path_mirror (v : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path 1 v n (reflectAlong 1 x) = (path 1 (turned (v + n • unit 1)) n x)⁻¹ := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    have s : facing (v + n • unit 1,1) = (turned (v + (n+1) • unit 1),1) := by
      refine Prod.ext ?_ rfl
      rw [facing_site,if_pos rfl,succ_nsmul,add_assoc]
    rw [path,ih,mirror_apply,if_pos rfl,s,path_head,mul_inv_rev,succ_nsmul,← add_assoc,
      turned_step]

/-- The reflection of a loop is a loop with the opposite orientation. -/
theorem loop_mirror (r T : ℕ) (x : Cell → G) : ∃ p : G, loop 0 1 0 r T (reflectAlong 1 x) =
    p⁻¹ * (loop 0 1 0 r T (shift (turned (r • unit 1)) x))⁻¹ * p := by
  obtain ⟨y,hy⟩ : ∃ y : Axis → ℤ, y = turned (r • unit 1) := ⟨_,rfl⟩
  have a : turned (T • unit 0 + r • unit 1) = y + T • unit 0 := by
    funext b
    by_cases k : b = 1
    · subst k; simp [hy,turned,unit]
    simp [hy,turned,unit,k,add_comm]
  have b : y + r • unit 1 = 0 := by
    funext b
    by_cases k : b = 1
    · subst k; simp [hy,turned,unit]
    simp [hy,turned,unit,k]
  refine ⟨path 1 y r x,?_⟩
  rw [← hy,loop_shift,loop,loop]
  simp only [path_mirror,path_mirrored,zero_add]
  rw [a,b,turned_side rfl,← hy]
  group

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype I] [DecidableEq I]
  {N : Type} [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The mean of the imaginary part of a loop is zero. -/
theorem _root_.Theory.WilsonVacuum.Limit.loops_real (h : Limit R ν β P) (S : Colour G I)
    (r T : ℕ) : ∫ x, (char S (loop 0 1 0 r T x)).im ∂P = 0 := by
  have c : Continuous fun x : Cell → G => (char S (loop 0 1 0 r T x)).im :=
    Complex.continuous_im.comp ((char_cont S).comp (loop_cont _ _ _ _ _))
  have a := mean_real (h.along_law 1) c
  have b := mean_real (h.translate (turned (r • unit 1))) c
  have e (x : Cell → G) : (char S (loop 0 1 0 r T (reflectAlong 1 x))).im =
      -(char S (loop 0 1 0 r T (shift (turned (r • unit 1)) x))).im := by
    obtain ⟨p,hp⟩ := loop_mirror r T x
    have k := char_conj S p⁻¹ (loop 0 1 0 r T (shift (turned (r • unit 1)) x))⁻¹
    rw [inv_inv] at k
    rw [hp,k,char_inv]
    rfl
  simp only [e] at a
  rw [integral_neg,b] at a
  linarith only [a]

end

/-! ## Pairs of parallel loops -/

section
variable [Extra] {G N I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {S : Colour G I}

/-- If a handle is unitary, then the constant function has the growth of the handles. -/
theorem Handle.flat {Q : Colour (G × G) J} {d : Axis → ℤ} {E : Finset Cell}
    {W : (Cell → G) → Matrix I J ℂ} (w : Handle S Q d E W) (one : ∀ x, (W x)ᴴ * W x = 1)
    (h : Limit R ν β P) (hb : 0 < β) (inj : Function.Injective R.ρ) {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean S P r t ≤ Real.exp (-(σ*r*t))) (T n : ℕ) :
    ∫ z, coef whole (rails Q d T) 1 n z ∂P.map axial ≤
      Fintype.card J * Real.exp (-(σ*(2*T+1)*n)) := by
  classical
  have hp := h.prob
  have a := rails_ahead (G := G) Q w.side T
  have f := rails_faces (G := G) Q w.side T
  have Fr := h.frame a f
  have cr := along_cont (G := G) 1
  let v : Axis → ℤ := (T+1) • unit 0
  let u : C(Cell → G,Frob J) := lead whole 1
  have eu (z : Cell → G) : u z = ofMat 1 := one_smul ℝ _
  have g := w.grow h hb inj s0 loops T (X := fun z => W (shift v z))
    (w.cont.comp (shift_cont v)) (F := E.image (moved v)) (fun i hi => by
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨a,b⟩ := w.base e he
      have t : (moved v e).1 0 = T+1 := by
        change (e.1 + (T+1) • unit 0) 0 = _
        rw [Pi.add_apply,tick_self,a]
        push_cast
        ring
      exact ⟨b,by omega,t.le⟩)
    (fun x y k => w.uses _ _ fun e he => k _ (Finset.mem_image_of_mem _ he)) u
    fun z => by rw [eu,one]
  have half : u ∈ WilsonRail.Half (Frob J) :=
    ⟨∅,fun e he => absurd he (Finset.notMem_empty e),fun x y _ => (eu x).trans (eu y).symm⟩
  have b := g.uniform Fr (I := 0) (by rw [pow_zero,Module.End.one_apply]; exact half) n
  rw [Nat.add_zero,pow_zero,Module.End.one_apply,h.pr_lead a f] at b
  have start : pr P (Frob J) u u ≤ Fintype.card J := by
    rw [pr_apply]
    refine (integral_mono (g := fun _ => (Fintype.card J : ℝ)) (whole_int _
      ((u.continuous.comp cr).inner u.continuous)) (integrable_const _) fun z => ?_).trans_eq
        (by simp)
    change ⟪u (reflectAlong 1 z),u z⟫_ℝ ≤ _
    rw [eu,eu,inner_mat]
    simp [toMat_ofMat]
  have b' := b.trans (mul_le_mul_of_nonneg_left start (pow_nonneg (Real.exp_pos _).le _))
  have e : Real.exp (-(σ*(2*T+1)/2))^(2*n) = Real.exp (-(σ*(2*T+1)*n)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e] at b'
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans_le
    (b'.trans_eq (mul_comm _ _))
  change _ = 1 * 1 * _
  rw [one_mul,one_mul]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty I] in
/-- In the axial gauge a loop is a pair of lines. -/
theorem loop_axial (S : Colour G I) (r T : ℕ) (d : Axis → ℤ) (x : Cell → G) :
    char S (path 1 (T • unit 0 + d) r (axial x) * (path 1 (0 + d) r (axial x))⁻¹) =
      char S (loop 0 1 0 r T (shift d x)) := by
  rw [loop_shift,← char_conj S (line x (0+d)) (loop 0 1 (0+d) r T x),← loop_regauge]
  change _ = char S (loop 0 1 (0+d) r T (axial x))
  rw [loop,path_time,path_time,one_mul,inv_one,mul_one,zero_add,add_comm d]

variable {S' : Colour G J}

/-- **Two parallel loops of S and S' are bounded by the loops of S ⊗ S'**, at every distance. -/
theorem _root_.Theory.WilsonVacuum.Limit.pair_loops [Nonempty J] (h : Limit R ν β P)
    (hb : 0 < β) (inj : Function.Injective R.ρ) {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean (tensor S S') P r t ≤ Real.exp (-(σ*r*t))) (T n m : ℕ) :
    ∫ x, (char S (loop 0 1 0 (2*n) (T+1) x) *
      char S' (loop 0 1 0 (2*n) (T+1) (shift (m • unit 2) x))).re ∂P ≤
        Fintype.card (I × J) * Real.exp (-(σ*(2*T+1)*n)) := by
  have b := (tie_handle S S' m).flat (tie_unit S S' m) h hb inj s0 loops T n
  rw [axial_mean (coef_cont _ (rails _ _ T).continuous 1 n)] at b
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans_le b
  have q (z : Cell → G) : coef whole (rails (duo S S') (m • unit 2) T) 1 n z =
      (char (duo S S') (path 1 ((T+1) • unit 0) (2*n) (twin (m • unit 2) z) *
        (path 1 0 (2*n) (twin (m • unit 2) z))⁻¹)).re := by
    rw [coef,rails_climb,char,map_mul,(duo S S').unitary]
    change ((1 : Matrix (I × J) (I × J) ℂ)ᴴ * ((duo S S').ρ _ * 1 * ((duo S S').ρ _)ᴴ)).trace.re = _
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have l0 := loop_axial S (2*n) (T+1) 0 x
  have z0 : shift 0 x = x := by
    funext e
    simp [shift]
  rw [add_zero,add_zero,z0] at l0
  rw [q,char_duo,path_twin,path_twin,← l0,← loop_axial S' (2*n) (T+1) (m • unit 2) x]
  rfl

end

/-! ## Clustering in the mean -/

section
variable [Extra] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The correlation of two local functions, averaged over the distance along the axis 2, tends to
the product of their means. -/
def Clusters (P : Measure (Cell → G)) : Prop := ∀ (s t : Finset Cell) (f g : C(Cell → G,ℝ)),
  Uses s f → Uses t g → Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ m ∈ Finset.range n,
    ∫ x, f x * g (shift (m • unit 2) x) ∂P) atTop (𝓝 ((∫ x, f x ∂P) * ∫ x, g x ∂P))

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- **If the translation along the axis 2 is ergodic, then P clusters in the mean.** -/
theorem clusters_ergodic {P : Measure (Cell → G)} [IsProbabilityMeasure P]
    (e : Ergodic (shift (G := G) (unit 2)) P) : Clusters P := by
  intro s t f g _ _
  have mp := e.toMeasurePreserving
  have mem (f : C(Cell → G,ℝ)) : MemLp f 2 P := by
    obtain ⟨C,hC⟩ := (isCompact_range f.continuous.norm).bddAbove
    exact MemLp.of_bound f.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x => hC ⟨x,rfl⟩)
  let U : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (Lp.compMeasurePreservingₗᵢ ℝ (shift (unit 2)) mp).toContinuousLinearMap
  have lim := U.tendsto_birkhoffAverage_orthogonalProjection
    (LinearIsometry.norm_toContinuousLinearMap_le _) (mem g).toLp
  obtain ⟨p,fixed,lim⟩ : ∃ p : Lp ℝ 2 P, U p = p ∧
      Tendsto (birkhoffAverage ℝ U _root_.id · (mem g).toLp) atTop (𝓝 p) := by
    let q := (U.eqLocus (1 : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P)).orthogonalProjectionOnto (mem g).toLp
    exact ⟨q.1,q.2,lim⟩
  -- the powers of the translation
  have steps (m : ℕ) : U^[m] (mem g).toLp =ᵐ[P] fun x => g (shift (m • unit 2) x) := by
    induction m with
    | zero =>
      refine (mem g).coeFn_toLp.trans (Eventually.of_forall fun x => congrArg g ?_)
      funext i
      simp [shift]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine (Lp.coeFn_compMeasurePreserving _ mp).trans ?_
      refine (mp.quasiMeasurePreserving.ae_eq_comp ih).trans
        (Eventually.of_forall fun x => congrArg g ?_)
      rw [shift_shift,succ_nsmul]
  have pair (f : C(Cell → G,ℝ)) (m : ℕ) : ⟪(mem f).toLp,U^[m] (mem g).toLp⟫_ℝ =
      ∫ x, f x * g (shift (m • unit 2) x) ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(mem f).coeFn_toLp,steps m] with x h1 h2
    rw [h1,h2]
    exact mul_comm _ _
  have weak (f : C(Cell → G,ℝ)) : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ m ∈ Finset.range n,
      ∫ x, f x * g (shift (m • unit 2) x) ∂P) atTop (𝓝 ⟪(mem f).toLp,p⟫_ℝ) := by
    refine (Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (mem f).toLp)) lim).congr
      fun n => ?_
    simp only [birkhoffAverage,birkhoffSum,inner_smul_right,inner_sum,_root_.id,pair]
  -- the limit is constant
  obtain ⟨c,hc⟩ := e.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable p)
    ((Lp.coeFn_compMeasurePreserving p mp).symm.trans (by
      change (U p : (Cell → G) → ℝ) =ᵐ[P] p
      rw [fixed]))
  have value (f : C(Cell → G,ℝ)) : ⟪(mem f).toLp,p⟫_ℝ = (∫ x, f x ∂P) * c := by
    rw [L2.inner_def,← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [(mem f).coeFn_toLp,hc] with x h1 h2
    rw [h1,h2]
    exact mul_comm _ _
  have mean : c = ∫ x, g x ∂P := by
    have a := weak 1
    rw [value] at a
    simp only [ContinuousMap.one_apply,one_mul,integral_const,smul_eq_mul,mul_one,
      probReal_univ] at a
    refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have i (m : ℕ) : ∫ x, g (shift (m • unit 2) x) ∂P = ∫ x, g x ∂P := by
      have k : MeasurePreserving (shift (G := G) (m • unit 2)) P P := by
        have l := mp.iterate m
        have q : (shift (G := G) (unit 2))^[m] = shift (m • unit 2) := by
          clear * -
          induction m with
          | zero => funext x i; simp [shift]
          | succ m ih =>
            funext x
            rw [Function.iterate_succ_apply,ih,shift_shift,succ_nsmul]
        rwa [q] at l
      exact mean_real k g.continuous
    have n0 : (n:ℝ) ≠ 0 := by positivity
    rw [Finset.sum_congr rfl fun m _ => i m,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      inv_mul_cancel_left₀ n0]
  have last := weak f
  rwa [value,mean] at last

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **At strong coupling the state clusters.** This is for d = 4. -/
theorem _root_.Theory.WilsonVacuum.Limit.clusters_strong (h : Limit R ν β P) (hb : 0 ≤ β)
    (hs : β ≤ 1/1152) : Clusters P := by
  classical
  intro s t f g uf ug
  have cT := turn_cont (A := ℤ) (G := G) (swap 2)
  have m := h.turn (swap 2)
  let τ : C(Cell → G,Cell → G) := ⟨turn (swap 2),cT⟩
  have u (s : Finset Cell) (f : C(Cell → G,ℝ)) (uf : Uses s f) :
      Uses (s.image (relabel (swap 2))) (f.comp τ) := fun x y k => uf _ _ fun e he =>
    k _ (Finset.mem_image_of_mem _ he)
  obtain ⟨C,_,hC⟩ := cluster R ν hb hs (F := f.comp τ) (f := g.comp τ) (u s f uf) (u t g ug)
  rw [← h.unique hb hs] at hC
  have e1 (f : C(Cell → G,ℝ)) : ∫ x, f (turn (swap 2) x) ∂P = ∫ x, f x ∂P :=
    mean_real m f.continuous
  have e2 (n : ℕ) : ∫ x, f (turn (swap 2) x) * g (turn (swap 2)
      (shift (Pi.single 0 (n:ℤ)) x)) ∂P = ∫ x, f x * g (shift (n • unit 2) x) ∂P := by
    rw [← mean_real m (f := fun x => f x * g (shift (n • unit 2) x))
      (f.continuous.mul (g.continuous.comp (shift_cont _)))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have a := shift_turn 2 n (turn (swap 2) x)
    rw [turn_turn] at a
    have b : (Pi.single 2 (n:ℤ) : Axis → ℤ) = n • unit 2 := by
      funext i
      by_cases k : i = 2
      · subst k; simp [unit]
      simp [unit,k]
    rw [b] at a
    exact congrArg (f (turn (swap 2) x) * g ·) a
  refine Tendsto.cesaro (u := fun n : ℕ => ∫ x, f x * g (shift (n • unit 2) x) ∂P) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have z : Tendsto (fun n : ℕ => C * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul C
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) z
  have a := hC n
  simp only [ContinuousMap.comp_apply,τ,ContinuousMap.coe_mk,e1,e2] at a
  exact a

end

section
variable [Extra] {G N I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The links of a loop. -/
def hoop (r T : ℕ) : Finset Cell :=
  ((Finset.range T).image fun k => (0 + k • unit 0,(0:Axis))) ∪
    ((Finset.range r).image fun k => (0 + T • unit 0 + k • unit 1,(1:Axis))) ∪
    (((Finset.range T).image fun k => (0 + r • unit 1 + k • unit 0,(0:Axis))) ∪
      ((Finset.range r).image fun k => (0 + k • unit 1,(1:Axis))))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem loop_uses {r T : ℕ} {x y : Cell → G} (k : ∀ e ∈ hoop r T, x e = y e) :
    loop 0 1 0 r T x = loop 0 1 0 r T y := by
  have a : path 0 0 T x = path 0 0 T y := path_local fun l hl => k _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
      (fun k => (0 + k • unit 0,(0:Axis))) (Finset.mem_range.mpr hl))))
  have b : path 1 (0 + T • unit 0) r x = path 1 (0 + T • unit 0) r y := path_local fun l hl => k _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun k => (0 + T • unit 0 + k • unit 1,(1:Axis))) (Finset.mem_range.mpr hl))))
  have c : path 0 (0 + r • unit 1) T x = path 0 (0 + r • unit 1) T y := path_local fun l hl => k _
    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
      (fun k => (0 + r • unit 1 + k • unit 0,(0:Axis))) (Finset.mem_range.mpr hl))))
  have d : path 1 0 r x = path 1 0 r y := path_local fun l hl => k _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun k => (0 + k • unit 1,(1:Axis))) (Finset.mem_range.mpr hl))))
  rw [loop,loop,a,b,c,d]

variable (h : Limit R ν β P) (hb : 0 < β) (inj : Function.Injective R.ρ) (cl : Clusters P)
  {S : Colour G I} {S' : Colour G J}
include h hb inj cl

/-- **The product of the mean loops of S and S' is bounded by the string tension of S ⊗ S'.** -/
theorem _root_.Theory.WilsonVacuum.Limit.split_loops {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean (tensor S S') P r t ≤ Real.exp (-(σ*r*t))) (T n : ℕ) :
    mean S P (T+1) (2*n) * mean S' P (T+1) (2*n) ≤ Real.exp (-(σ*(2*T+1)*n)) := by
  let l : (Cell → G) → G := loop 0 1 0 (2*n) (T+1)
  have cl0 : Continuous l := loop_cont _ _ _ _ _
  let a (I : Type) [Fintype I] [DecidableEq I] (S : Colour G I) : C(Cell → G,ℝ) :=
    ⟨fun x => (char S (l x)).re,Complex.continuous_re.comp ((char_cont S).comp cl0)⟩
  let b (I : Type) [Fintype I] [DecidableEq I] (S : Colour G I) : C(Cell → G,ℝ) :=
    ⟨fun x => (char S (l x)).im,Complex.continuous_im.comp ((char_cont S).comp cl0)⟩
  have ua (I : Type) [Fintype I] [DecidableEq I] (S : Colour G I) :
      Uses (hoop (2*n) (T+1)) (a I S) := fun x y k =>
    congrArg (fun g => (char S g).re) (loop_uses k)
  have ub (I : Type) [Fintype I] [DecidableEq I] (S : Colour G I) :
      Uses (hoop (2*n) (T+1)) (b I S) := fun x y k =>
    congrArg (fun g => (char S g).im) (loop_uses k)
  have ma (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour G I) :
      ∫ x, a I S x ∂P = Fintype.card I * mean S P (T+1) (2*n) := by
    rw [h.loops_symm S,mean,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => char_re S _)
  have mb (I : Type) [Fintype I] [DecidableEq I] (S : Colour G I) : ∫ x, b I S x ∂P = 0 :=
    h.loops_real S _ _
  have hp := h.prob
  have t := (cl _ _ _ _ (ua I S) (ua J S')).sub (cl _ _ _ _ (ub I S) (ub J S'))
  rw [ma,ma,mb,mb,mul_zero,sub_zero] at t
  have c0 : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have c1 : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have key := le_of_tendsto' t (b := Fintype.card (I × J) * Real.exp (-(σ*(2*T+1)*n)))
    fun k => by
    rw [← mul_sub,← Finset.sum_sub_distrib]
    have e : ∑ m ∈ Finset.range k, ((∫ x, a I S x * a J S' (shift (m • unit 2) x) ∂P) -
        ∫ x, b I S x * b J S' (shift (m • unit 2) x) ∂P) ≤
          ∑ m ∈ Finset.range k, (Fintype.card (I × J) * Real.exp (-(σ*(2*T+1)*n)) : ℝ) := by
      refine Finset.sum_le_sum fun m _ => ?_
      exact (integral_sub
        (cont_int ((a I S).continuous.mul ((a J S').continuous.comp (shift_cont _))))
        (cont_int ((b I S).continuous.mul ((b J S').continuous.comp (shift_cont _))))).symm.trans_le
          (h.pair_loops hb inj s0 loops T n m)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
    have p : (0:ℝ) ≤ Fintype.card (I × J) * Real.exp (-(σ*(2*T+1)*n)) := by positivity
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using p
    have k0 : (0:ℝ) < k := by exact_mod_cast hk
    rw [inv_mul_le_iff₀ k0]
    exact e
  rw [Fintype.card_prod,Nat.cast_mul] at key
  refine le_of_mul_le_mul_left ?_ (mul_pos c0 c1)
  linarith only [key]

/-- **Strings can split.** If P clusters in the mean, then the string tension of S ⊗ S' is at most
the sum of the string tensions of S and S'. -/
theorem _root_.Theory.WilsonVacuum.Limit.split_tension :
    tension (tensor S S') P ≤ tension S P + tension S' P := by
  set σ := tension (tensor S S') P with hσ
  have s0 : 0 ≤ σ := h.colour_nonneg hb inj (tensor S S')
  have key (k : ℕ) : σ * (1 - 1/(k+1 : ℕ) * (1/2)) ≤
      rate S P (k+1) (2*(k+1)) + rate S' P (k+1) (2*(k+1)) := by
    have a := h.split_loops hb inj cl s0 (h.colour_area hb inj (tensor S S')) k (k+1)
    have p := h.colour_pos hb inj S (k+1) (2*(k+1))
    have p' := h.colour_pos hb inj S' (k+1) (2*(k+1))
    have g := (Real.log_le_iff_le_exp (mul_pos p p')).mpr a
    rw [Real.log_mul p.ne' p'.ne'] at g
    have k0 : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    rw [rate,rate,← add_div,le_div_iff₀ (by positivity)]
    have e : σ * (1 - 1/((k+1 : ℕ) : ℝ) * (1/2)) * (((k+1 : ℕ) : ℝ) * ((2*(k+1) : ℕ) : ℝ)) =
        σ * (2*k+1) * ((k+1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [e]
    linarith only [g]
  have big : Tendsto (fun k : ℕ => (k+1,2*(k+1))) atTop (atTop ×ˢ atTop) :=
    (tendsto_add_atTop_nat 1).prodMk (tendsto_atTop_mono (fun k => by change k ≤ _; omega)
      tendsto_id)
  have right := ((h.colour_tendsto hb inj S).comp big).add ((h.colour_tendsto hb inj S').comp big)
  have left : Tendsto (fun k : ℕ => σ * (1 - 1/((k+1 : ℕ) : ℝ) * (1/2))) atTop (𝓝 σ) := by
    have a := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    have b := ((a.mul_const (1/2 : ℝ)).const_sub 1).const_mul σ
    rw [zero_mul,sub_zero,mul_one] at b
    exact b
  exact le_of_tendsto_of_tendsto' left right key

end

end
end Theory.WilsonScreening
