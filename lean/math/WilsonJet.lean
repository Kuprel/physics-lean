import math.WilsonForms

/-!
# Directional derivatives of a positive translated kernel

Take both differences at the same step size. Two applications of the
mean value theorem control the mixed quotient as that step tends to zero.
-/

set_option autoImplicit false

namespace Theory.WilsonJet
noncomputable section
open Filter Topology Set WilsonForms WilsonForms.Combo
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : V → ℝ} {x : V}

def dir (v : V) (F : V → ℝ) (x : V) := fderiv ℝ F x v

theorem smooth (v : V) (h : ContDiffAt ℝ ∞ F x) :
    ContDiffAt ℝ ∞ (dir v F) x :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem diff (h : ContDiffAt ℝ ∞ F x) : DifferentiableAt ℝ F x :=
  h.differentiableAt (by simp)

theorem commute (v w : V) (h : ContDiffAt ℝ ∞ F x) :
    dir v (dir w F) x = dir w (dir v F) x := by
  have a (u : V) : fderiv ℝ (dir u F) x = (fderiv ℝ (fderiv ℝ F) x).flip u := by
    have k := ((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const u x (𝕜:=ℝ))
    unfold dir
    simpa using k.fderiv
  change fderiv ℝ (dir w F) x v = fderiv ℝ (dir v F) x w
  rw [a,a]
  exact h.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) v w

theorem line (v : V) (x : V) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

theorem restrict (h : ContDiffAt ℝ ∞ F x) (v : V) :
    HasDerivAt (fun r : ℝ => F (x + r • v)) (dir v F x) 0 := by
  have a : HasDerivAt (fun r : ℝ => x + r • v) v 0 := line v x 0
  have b : DifferentiableAt ℝ F (x + (0:ℝ) • v) := by simpa using diff h
  simpa [Function.comp_def,dir] using b.hasFDerivAt.comp_hasDerivAt 0 a

theorem small_square {P : V → Prop} (h : ∀ᶠ y in 𝓝 x, P y) (u v : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, P (x + a • u + b • v) := by
  let A (z : ℝ × ℝ) := x + z.1 • u + z.2 • v
  have c : Continuous A := by unfold A; fun_prop
  have r := (c.tendsto (0,0))
  rw [show A (0,0) = x by simp [A]] at r
  obtain ⟨δ,p,d⟩ := Metric.eventually_nhds_iff.mp (r.eventually h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with t q
  intro a ha b hb
  apply d (y:=(a,b))
  rw [Prod.dist_eq]
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  exact max_lt (ha.2.trans_lt q) (hb.2.trans_lt q)

theorem mvt {f g : ℝ → ℝ} {t : ℝ} (p : 0 < t)
    (h : ∀ a ∈ Icc 0 t, HasDerivAt f (g a) a) :
    ∃ a ∈ Icc 0 t, t * g a = f t - f 0 := by
  obtain ⟨a,b,e⟩ := exists_hasDerivAt_eq_slope f g p
    (fun a q => (h a q).continuousAt.continuousWithinAt)
    (fun a q => h a (Ioo_subset_Icc_self q))
  rw [sub_zero,eq_div_iff p.ne',mul_comm] at e
  exact ⟨a,Ioo_subset_Icc_self b,e⟩

def second (F : V → ℝ) (x u v : V) (t : ℝ) :=
  ((F (x + t • u + t • v) - F (x + t • u)) - (F (x + t • v) - F x)) / t^2

theorem second_limit (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y) (u v : V) :
    Tendsto (second F x u v) (𝓝[>] 0) (𝓝 (dir u (dir v F) x)) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  have a := (smooth u (smooth v h.self_of_nhds)).continuousAt.eventually
    (eventually_mem_set.mpr hU)
  filter_upwards [self_mem_nhdsWithin,small_square (h.and a) u v] with t p r
  change 0 < t at p
  have l : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,p.le⟩
  have k : t ∈ Icc 0 t := ⟨p.le,le_rfl⟩
  let f (s b : ℝ) := F (x + s • u + b • v)
  let g (s b : ℝ) := dir v F (x + s • u + b • v)
  have j (s : ℝ) (hs : s ∈ Icc 0 t) (b : ℝ) (hb : b ∈ Icc 0 t) :
      HasDerivAt (f s) (g s b) b :=
    (diff (r s hs b hb).1).hasFDerivAt.comp_hasDerivAt b (line v (x+s • u) b)
  obtain ⟨b,hb,e⟩ := mvt (f:=fun b => f t b - f 0 b) (g:=fun b => g t b - g 0 b) p
    (fun b hb => (j t k b hb).sub (j 0 l b hb))
  have z (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun y => g y b) (dir u (dir v F) (x+s • u+b • v)) s :=
    (diff (smooth v (r s hs b hb).1)).hasFDerivAt.comp_hasDerivAt (l:=dir v F) s
      ((line u x s).add_const (b • v))
  obtain ⟨s,hs,e'⟩ := mvt p z
  have w : second F x u v t = dir u (dir v F) (x+s • u+b • v) := by
    rw [second,div_eq_iff (by positivity : t^2 ≠ 0)]
    simp only [f,zero_smul,add_zero] at e
    linarith only [e,congrArg (fun y => t*y) e']
  rw [w]
  exact (r s hs b hb).2



section Positive
variable {X Y : Type*}

def Positive (K : X → X → ℝ) := ∀ v, 0 ≤ pair K v v

def flatten (f : Y → Combo X) : Combo Y → Combo X
  | atom y => f y
  | sub a b c => sub (flatten f a) b (flatten f c)

theorem Positive.pull {K : X → X → ℝ} (p : Positive K) (f : Y → Combo X) :
    Positive (fun x y => pair K (f x) (f y)) := by
  intro v
  suffices ∀ u w : Combo Y, pair (fun x y => pair K (f x) (f y)) u w =
      pair K (flatten f u) (flatten f w) from by
    rw [this]; exact p _
  intro u w
  induction u with
  | sub a b c ih jh => rw [left,flatten,left,ih,jh]
  | atom x =>
    induction w with
    | atom y => rfl
    | sub a b c ih jh => rw [right,ih,jh,flatten,flatten,right]

theorem Positive.limit {ι : Type*} {l : Filter ι} [l.NeBot] {K : X → X → ℝ}
    {B : ι → X → X → ℝ} (p : ∀ i, Positive (B i))
    (a : ∀ x y, Tendsto (fun i => B i x y) l (𝓝 (K x y))) : Positive K :=
  fun v => ge_of_tendsto (pair_tendsto _ a v v) (Eventually.of_forall fun i => p i v)

def times (r : ℝ) (x : Combo X) := sub x (1-r) x

theorem times_left (K : X → X → ℝ) (u v : Combo X) (r : ℝ) :
    pair K (times r u) v = r * pair K u v := by rw [times,left]; ring

theorem times_right (K : X → X → ℝ) (u v : Combo X) (r : ℝ) :
    pair K u (times r v) = r * pair K u v := by rw [times,right]; ring

theorem finite {ι : Type*} (s : Finset ι) (f : ι → Combo X) (initial : Combo X) :
    ∃ y : Combo X, ∀ (K : X → X → ℝ) (x : Combo X),
      pair K y x = ∑ i ∈ s, pair K (f i) x ∧ pair K x y = ∑ i ∈ s, pair K x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨times 0 initial,fun K x => by simp [times_left,times_right]⟩
  | @insert i s hi ih =>
    obtain ⟨y,h⟩ := ih
    refine ⟨sub (f i) (-1) y,fun K x => ?_⟩
    simp [left,right,(h K x).1,(h K x).2,Finset.sum_insert hi]



end Positive



section Translate
open scoped Classical
variable {I : Type*} {U : Set V} {A : V →ₗ[ℝ] V} {B : I → I → V → ℝ}

def kernel (U : Set V) (A : V →ₗ[ℝ] V) (B : I → I → V → ℝ)
    (x y : I × U) := B x.1 y.1 (A x.2.val + y.2.val)

def step (x : U) (v : V) (t : ℝ) : U :=
  if h : x.val + t • v ∈ U then ⟨_,h⟩ else x

theorem step_eq (o : IsOpen U) (x : U) (v : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (step x v t).val = x.val + t • v := by
  have h := (line v x.val 0).continuousAt
  have u := h.eventually (o.eventually_mem (by simp))
  filter_upwards [u.filter_mono nhdsWithin_le_nhds] with t b
  rw [step,dif_pos b]

def approx (t : ℝ) (x : (I × Option V) × U) : Combo (I × U) :=
  match x.1.2 with
  | none => atom (x.1.1,x.2)
  | some v => times t⁻¹ (sub (atom (x.1.1,step x.2 v t)) 1 (atom (x.1.1,x.2)))

def op (v : Option V) (f : V → ℝ) : V → ℝ :=
  match v with
  | none => f
  | some w => dir w f

def lifted (A : V →ₗ[ℝ] V) (B : I → I → V → ℝ) (i j : I × Option V) :=
  op (i.2.map A) (op j.2 (B i.1 j.1))

theorem op_smooth (v : Option V) (h : ContDiffAt ℝ ∞ F x) :
    ContDiffAt ℝ ∞ (op v F) x := by
  cases v with
  | none => exact h
  | some v => exact smooth _ h

theorem limit_step (h : ContDiffAt ℝ ∞ F x) (v : V) :
    Tendsto (fun t : ℝ => t⁻¹ * (F (x + t • v) - F x)) (𝓝[>] 0) (𝓝 (dir v F x)) := by
  simpa only [zero_add,zero_smul,add_zero,smul_eq_mul] using (restrict h v).tendsto_slope_zero_right

theorem limit_pair (o : IsOpen U) (k : ∀ x y : U, A x.val + y.val ∈ U)
    (s : ∀ i j, ∀ x ∈ U, ContDiffAt ℝ ∞ (B i j) x) (x y : (I × Option V) × U) :
    Tendsto (fun t => pair (kernel U A B) (approx t x) (approx t y)) (𝓝[>] 0)
      (𝓝 (kernel U A (lifted A B) x y)) := by
  obtain ⟨⟨i,u⟩,x⟩ := x
  obtain ⟨⟨j,v⟩,y⟩ := y
  have h := s i j _ (k x y)
  cases u <;> cases v
  · exact tendsto_const_nhds
  · rename_i v
    refine (limit_step h v).congr' ?_
    filter_upwards [step_eq o y v] with t a
    simp only [approx,times_right,right,atom_pair,kernel,a,one_mul,add_assoc]
  · rename_i u
    refine (limit_step h (A u)).congr' ?_
    filter_upwards [step_eq o x u] with t a
    simp only [approx,times_left,left,atom_pair,kernel,a,map_add,map_smul,one_mul,
      add_right_comm _ y.val]
  rename_i u v
  have b := (o.eventually_mem (k x y)).mono fun z hz => s i j z hz
  refine (second_limit b (A u) v).congr' ?_
  filter_upwards [step_eq o x u,step_eq o y v] with t a e
  simp only [approx,times_left,times_right,left,right,atom_pair,kernel,a,e,map_add,map_smul,
    one_mul,second]
  simp only [← add_assoc,add_right_comm (A x.val) y.val,div_eq_mul_inv]
  ring

theorem lift_positive (o : IsOpen U) (k : ∀ x y : U, A x.val + y.val ∈ U)
    (s : ∀ i j, ∀ x ∈ U, ContDiffAt ℝ ∞ (B i j) x) (p : Positive (kernel U A B)) :
    Positive (kernel U A (lifted A B)) :=
  Positive.limit (fun t => p.pull (approx t)) (limit_pair o k s)


end Translate


end
end Theory.WilsonJet
