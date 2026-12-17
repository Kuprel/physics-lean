import FromAxioms.KruskalMetric

/-!
# Scalar test functions on the extended Schwarzschild geometry

The two null coordinates cover UV < 1, including the two exteriors and
both horizons. The angular variable is a unit vector in three dimensions.
We use ambient compact smooth extensions. Tests that agree on the sphere
will have identical Weyl operators. The angular derivatives below use
rotations tangent to that sphere.

The radial part is in divergence form for
ds² = −F dU dV + r² dΩ². It has volume factor F r² / 2 and both inverse
off-diagonal entries are −2 / F. No division by a horizon coordinate
is needed.
-/
namespace FromAxioms.SchwarzschildPackets
noncomputable section
open Set Filter Topology KruskalRadius KruskalMetric
open scoped ContDiff Real

abbrev Direction := Fin 3 → ℝ
abbrev Event := Plane × Direction

def domain : TopologicalSpace.Opens Event :=
  ⟨{p | p.1.1 * p.1.2 < 1},isOpen_lt (by fun_prop) continuous_const⟩

abbrev Test := TestFunction domain ℝ ⊤

def sphere (n : Direction) : Prop := ∑ i, n i ^ 2 = 1

def site (f : Test) := {p : Plane | ∃ n, sphere n ∧ (p,n) ∈ tsupport f}

theorem inside (f : Test) : site f ⊆ region := by
  rintro p ⟨n,_,hn⟩
  exact f.tsupport_subset hn

def right : Set Plane := {p | p.1 < 0 ∧ 0 < p.2}
def left : Set Plane := {p | 0 < p.1 ∧ p.2 < 0}

def exterior : AddSubgroup Test where
  carrier := {f | site f ⊆ right}
  zero_mem' := by
    rintro p ⟨n,_,hn⟩
    simp at hn
  add_mem' := by
    intro f g hf hg
    rintro p ⟨n,s,h⟩
    rcases tsupport_add f g h with x|x
    · exact hf ⟨n,s,x⟩
    · exact hg ⟨n,s,x⟩
  neg_mem' := by
    intro f hf
    rintro p ⟨n,s,h⟩
    exact hf ⟨n,s,by simpa using h⟩

/-- Every physical event, including points of both horizons, admits
a probe with arbitrarily small radial support and nonzero value there. -/
theorem local_source {p : Plane} (hp : p ∈ region) {n : Direction} (hn : sphere n)
    {U : Set Plane} (hu : U ∈ 𝓝 p) : ∃ f : Test, f (p,n) = 1 ∧ p ∈ site f ∧ site f ⊆ U := by
  have h : (domain : Set Event) ∩ Prod.fst ⁻¹' U ∈ 𝓝 (p,n) :=
    inter_mem (domain.isOpen.mem_nhds hp) (continuousAt_fst.preimage_mem_nhds hu)
  obtain ⟨f,s,k,d,_,e⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  let g : Test := ⟨f,d,k,s.trans inter_subset_left⟩
  refine ⟨g,e,⟨n,hn,subset_closure ?_⟩,?_⟩
  · change f (p,n) ≠ 0
    rw [e]
    exact one_ne_zero
  rintro q ⟨a,_,ha⟩
  exact (s ha).2

def axis : Direction := ![1,0,0]
theorem unit_axis : sphere axis := by simp [axis,sphere,Fin.sum_univ_succ]

theorem both_exteriors : (∃ f ∈ exterior, ∃ p ∈ site f, p ∈ right) ∧
    (∃ f, ∃ p ∈ site f, p ∈ left) := by
  have op : IsOpen right :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd)
  have pr : ((-1,1) : Plane) ∈ right := ⟨by norm_num,by norm_num⟩
  obtain ⟨f,_,p,sub⟩ := local_source (p := (-1,1)) (by norm_num [region]) unit_axis
    (op.mem_nhds pr)
  obtain ⟨g,_,q,_⟩ := local_source (p := (1,-1)) (by norm_num [region]) unit_axis
    (univ_mem : (Set.univ : Set Plane) ∈ 𝓝 (1,-1))
  exact ⟨⟨f,sub,_,p,pr⟩,g,_,q,by norm_num [left]⟩

def boost (x : ℝ) (p : Plane) : Plane := (Real.exp (-x)*p.1,Real.exp x*p.2)

theorem compose (x y : ℝ) (p : Plane) :
    boost x (boost y p) = boost (x+y) p := by
  simp only [boost,neg_add,Real.exp_add,mul_assoc]

theorem identity (p : Plane) : boost 0 p = p := by simp [boost]

theorem product (x : ℝ) (p : Plane) : (boost x p).1 * (boost x p).2 = p.1*p.2 := by
  simp only [boost,mul_mul_mul_comm (Real.exp (-x)) p.1,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul]

theorem line_invariant (R x : ℝ) (p v : Plane) (w : ℝ) :
    line R (boost x p) (boost x v) w = line R p v w := by
  simp only [line,factor,radius,scale,argument,product,mul_assoc]

def move (x : ℝ) : Event ≃ₜ Event where
  toFun p := (boost x p.1,p.2)
  invFun p := (boost (-x) p.1,p.2)
  left_inv := by intro p; simp [compose,identity]
  right_inv := by intro p; simp [compose,identity]
  continuous_toFun := by unfold boost; fun_prop
  continuous_invFun := by unfold boost; fun_prop

theorem support_pre (x : ℝ) (f : Test) :
    tsupport (f ∘ move x) = move x ⁻¹' tsupport f :=
  ((move x).isOpenMap.preimage_closure_eq_closure_preimage (move x).continuous
    (Function.support f)).symm

def pull (x : ℝ) (f : Test) : Test where
  toFun := f ∘ move x
  contDiff' := f.contDiff.comp (by
    change ContDiff ℝ _ (fun p : Event => (boost x p.1,p.2))
    unfold boost
    fun_prop)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (move x)
  tsupport_subset' := by
    rw [support_pre]
    intro p hp
    have h : (boost x p.1).1 * (boost x p.1).2 < 1 := f.tsupport_subset hp
    rw [product] at h
    exact h

/-- The modular flow acts by pullback. The center of a pulse moves
with the opposite rapidity. -/
def shift (t : ℝ) : Test →+ Test where
  toFun := pull (2*π*t)
  map_zero' := TestFunction.ext fun _ => rfl
  map_add' _ _ := TestFunction.ext fun _ => rfl

theorem origin (f : Test) : shift 0 f = f := by
  apply TestFunction.ext
  intro p
  change f (boost (2*π*0) p.1,p.2) = f p
  rw [mul_zero,identity]

theorem successive (s t : ℝ) (f : Test) : shift (s+t) f = shift s (shift t f) := by
  apply TestFunction.ext
  intro p
  change f (boost (2*π*(s+t)) p.1,p.2) = f (boost (2*π*t) (boost (2*π*s) p.1),p.2)
  rw [compose,mul_add,add_comm (2*π*s)]

theorem translate (t : ℝ) (f : Test) :
    site (shift t f) = boost (-2*π*t) '' site f := by
  have e : -2*π*t = -(2*π*t) := by ring
  rw [e]
  ext p
  change (∃ n, sphere n ∧ (p,n) ∈ tsupport (f ∘ move (2*π*t))) ↔ _
  rw [support_pre]
  constructor
  · rintro ⟨n,h,k⟩
    exact ⟨boost (2*π*t) p,⟨n,h,k⟩,by rw [compose,neg_add_cancel,identity]⟩
  rintro ⟨q,⟨n,h,k⟩,rfl⟩
  refine ⟨n,h,?_⟩
  change (boost (2*π*t) (boost (-(2*π*t)) q),n) ∈ tsupport f
  rwa [compose,add_neg_cancel,identity]

theorem preserves (t : ℝ) (f : Test) (hf : f ∈ exterior) : shift t f ∈ exterior := by
  change site (shift t f) ⊆ right
  rw [translate]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨a,b⟩ := (show site f ⊆ right from hf) hp
  exact ⟨mul_neg_of_pos_of_neg (Real.exp_pos _) a,mul_pos (Real.exp_pos _) b⟩

/-- Multipliers may be singular at the excluded curvature singularity.
They are only evaluated on compactly supported tests inside the domain. -/
def times (a : Event → ℝ) (ha : ∀ x ∈ domain, ContDiffAt ℝ ∞ a x) (f : Test) : Test where
  toFun := a * ⇑f
  contDiff' := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ domain
    · exact (ha x hx).mul (f.contDiff.contDiffAt)
    have out : x ∉ tsupport f := fun h => hx (f.tsupport_subset h)
    have h := notMem_tsupport_iff_eventuallyEq.mp out
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h] with y hy
    simp only [Pi.mul_apply,hy,Pi.zero_apply,mul_zero]
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans f.tsupport_subset

def diff (v : Event) : Test →L[ℝ] Test := TestFunction.lineDerivCLM ℝ v

theorem derivative (v : Event) (f : Test) (x : Event) :
    diff v f x = fderiv ℝ f x v := by
  rw [diff,TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le
    (𝕜 := ℝ) f (k := ⊤) (by simp)]

def du := diff ((1,0),0)
def dv := diff ((0,1),0)
def dn (i : Fin 3) := diff (0,Pi.single i 1)

def angle (i j : Fin 3) (f : Test) :=
  times (fun p => p.2 i) (by intros; fun_prop) (dn j f) -
  times (fun p => p.2 j) (by intros; fun_prop) (dn i f)

def angular (f : Test) :=
  angle 0 1 (angle 0 1 f) + angle 0 2 (angle 0 2 f) + angle 1 2 (angle 1 2 f)

variable {R : ℝ} (hR : 0 < R)

def area (hR : 0 < R) := times (fun p => (radius R p.1)^2) (by
  intro p hp
  exact (coefficients hR (z := p.1) hp).2.1.comp p contDiffAt_fst)

def inverseArea (hR : 0 < R) := times (fun p => 1 / (radius R p.1)^2) (by
  intro p hp
  obtain ⟨_,d,_,r⟩ := coefficients hR (z := p.1) hp
  exact contDiffAt_const.div (d.comp p contDiffAt_fst) (pow_ne_zero _ r.ne'))

def radial (hR : 0 < R) := times (fun p => -2 / (factor R p.1 * (radius R p.1)^2)) (by
  intro p hp
  obtain ⟨d,e,r,s⟩ := coefficients hR (z := p.1) hp
  exact contDiffAt_const.div ((d.comp p contDiffAt_fst).mul (e.comp p contDiffAt_fst))
    (mul_ne_zero r.ne' (pow_ne_zero _ s.ne')))

/-- The minimally coupled Klein–Gordon operator, in inverse-length mass units. -/
def kg (hR : 0 < R) (m : ℝ) (f : Test) : Test :=
  radial hR (du (area hR (dv f)) + dv (area hR (du f))) +
    inverseArea hR (angular f) - (m^2) • f

def vanishes (f : Test) : Prop := ∀ p ∈ region, ∀ n, sphere n → f (p,n) = 0

abbrev NullTest := {f : Test // vanishes f}

def equation (hR : 0 < R) (m : ℝ) : Test ⊕ NullTest → Test
  | .inl f => kg hR m f
  | .inr f => f

end
end FromAxioms.SchwarzschildPackets
