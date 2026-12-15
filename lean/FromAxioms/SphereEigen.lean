import FromAxioms.SphereCartan

/-!
# Joint eigenspaces, the fixed pole and the tangent representation
-/

namespace FromAxioms.SphereCartan.Torus
open Matrix Set ThreeDimensions Turns SphereLie
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
variable {n r : ℕ} {G : Set (Matrix (Coord n) (Coord n) ℝ)} {h : TransitiveRotations G}
local notation "M" => Matrix (Coord n) (Coord n) ℝ
local notation "C" => Matrix (Coord n) (Coord n) ℂ
local notation "V" => Coord n → ℂ
local notation "E" => EuclideanSpace ℝ (Fin r)
variable {T : Torus h r} {a b : EuclideanSpace ℝ (Fin r)}
  {v w : Coord n → ℂ} {X Y : Matrix (Coord n) (Coord n) ℂ}

/-- Additive induction over simultaneous eigenvectors of commuting Hermitian
operators. We use it both on vectors and on the complexified algebra. -/
theorem joint {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (A : Fin r → Module.End ℂ F)
    (hs : ∀ i, (A i).IsSymmetric) (hc : ∀ i j, Commute (A i) (A j))
    (P : F → Prop) (hz : P 0) (hp : ∀ x y, P x → P y → P (x+y))
    (he : ∀ a : E, ∀ x, (∀ i, A i x = (a i : ℂ) • x) → P x) (x : F) : P x := by
  have ht := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs (fun i j _ => hc i j)
  refine Submodule.iSup_induction _ (motive := P) (ht.symm ▸ Submodule.mem_top) ?_ hz hp
  intro f y hy
  by_cases h0 : y = 0
  · rwa [h0]
  apply he (WithLp.toLp 2 fun i => (f i).re)
  intro i
  have hi := (Submodule.mem_iInf _).mp hy i
  have hr := (hs i).conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨hi,h0⟩)
  change A i y = ((f i).re : ℂ) • y
  rw [Complex.conj_eq_iff_re.mp hr]
  exact Module.End.mem_eigenspace_iff.mp hi

theorem vec_ind (T : Torus h r) (P : (V) → Prop) (hz : P 0)
    (hp : ∀ x y, P x → P y → P (x+y)) (he : ∀ a x, T.Vec a x → P x) (x : V) : P x := by
  apply joint (fun i => (T.H i).toEuclideanLin)
    (fun i => Matrix.isSymmetric_toEuclideanLin_iff.mpr (T.H_adj i)) ?_
    (fun v => P v.ofLp) hz (fun x y => hp _ _) ?_ (WithLp.toLp 2 x)
  · intro i j
    apply LinearMap.ext
    intro z
    apply WithLp.ofLp_injective 2
    simp only [Module.End.mul_apply,Matrix.toEuclideanLin,Matrix.toLpLin_apply,WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec,T.H_mul i j]
  · intro a v hv
    exact he a v.ofLp fun i => congrArg WithLp.ofLp (hv i)

def ad (T : Torus h r) (i : Fin r) :
    Module.End ℂ ((space h).map flat.toLinearMap) :=
  let F := flat.submoduleMap (space h)
  let D : Module.End ℂ (space h) :=
    { toFun := fun z => ⟨T.H i * z.val - z.val * T.H i,closed_comm h (T.H_mem i) z.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul]
        abel
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp [smul_sub] }
  F.conj D

theorem ad_apply (T : Torus h r) (i) (x : space h) :
    T.ad i ((flat.submoduleMap (space h)) x) =
      (flat.submoduleMap (space h)) ⟨_,closed_comm h (T.H_mem i) x.property⟩ := by
  simp [ad]

theorem ad_symm (T : Torus h r) (i) :
    LinearMap.IsSymmetric (𝕜 := ℂ) («E» := ↥((space h).map flat.toLinearMap)) (T.ad i) := by
  intro x y
  obtain ⟨x,rfl⟩ := (flat.submoduleMap (space h)).surjective x
  obtain ⟨y,rfl⟩ := (flat.submoduleMap (space h)).surjective y
  rw [ad_apply,ad_apply]
  change inner ℂ (flat (T.H i * x.val - x.val * T.H i)) (flat y.val) =
    inner ℂ (flat x.val) (flat (T.H i * y.val - y.val * T.H i))
  rw [flat_inner,flat_inner,adtrace,H_adj]

theorem ad_comm (T : Torus h r) (i j) : Commute (T.ad i) (T.ad j) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (flat.submoduleMap (space h)).surjective x
  simp only [Module.End.mul_apply,ad_apply]
  congr 1
  apply Subtype.ext
  change T.H i * (T.H j * x.val - x.val * T.H j) -
    (T.H j * x.val - x.val * T.H j) * T.H i =
    T.H j * (T.H i * x.val - x.val * T.H i) - (T.H i * x.val - x.val * T.H i) * T.H j
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc, T.H_mul i j]
  rw [← Matrix.mul_assoc (T.H i) (T.H j),T.H_mul i j,Matrix.mul_assoc]
  abel

theorem root_ind (T : Torus h r) (P : C → Prop) (hz : P 0)
    (hp : ∀ x y, P x → P y → P (x+y)) (he : ∀ a x, T.Root a x → P x)
    (x : C) (hx : x ∈ space h) : P x := by
  let F := flat.submoduleMap (space h)
  suffices ∀ z, P (F.symm z).val by simpa using this (F ⟨x,hx⟩)
  apply joint T.ad T.ad_symm T.ad_comm
  · simpa
  · intro x y hx hy
    rw [map_add]
    exact hp _ _ hx hy
  intro a z hz
  obtain ⟨x,rfl⟩ := F.surjective z
  rw [LinearEquiv.symm_apply_apply]
  refine he a _ ⟨x.property,fun i => ?_⟩
  have hh := hz i
  rw [ad_apply,← map_smul] at hh
  exact congrArg Subtype.val (F.injective hh)

open scoped ComplexOrder

theorem W_finite (T : Torus h r) : T.W.Finite := by
  refine Set.Finite.of_injOn (f := fun a : E => fun i => (a i : ℂ)) ?_ ?_
    (Set.Finite.pi' fun i => Module.End.finite_hasEigenvalue (T.H i).toLin')
  · rintro a ⟨_,v,hv,hV⟩ i
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hV i),hv⟩
  · intro a _ b _ he
    ext i
    exact Complex.ofReal_injective (congrFun he i)

theorem dual (X : C) (v w : V) :
    star (X *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ Xᴴ *ᵥ w := by
  rw [star_mulVec,dotProduct_mulVec]

theorem Vec.orthog (hv : T.Vec a v) (hw : T.Vec b w) (hne : a ≠ b) :
    star v ⬝ᵥ w = 0 := by
  by_contra hn
  apply hne
  ext i
  have he := dual (T.H i) v w
  rw [hv i,H_adj,hw i,star_smul,smul_dotProduct,dotProduct_smul] at he
  simp only [Complex.star_def,Complex.conj_ofReal,smul_eq_mul] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ hn he)

theorem Vec.conjugate (hv : T.Vec a v) : T.Vec (-a) (star v) := by
  intro i
  have he := congrArg star (hv i)
  rw [star_mulVec,H_adj, ← Matrix.mulVec_transpose, cskew h (T.H_mem i),
    Matrix.neg_mulVec,star_smul] at he
  simpa using congrArg Neg.neg he

theorem negative (ha : a ∈ T.W) : -a ∈ T.W := by
  obtain ⟨ha,v,hv,hV⟩ := ha
  exact ⟨neg_ne_zero.mpr ha,star v,by simpa using hv,hV.conjugate⟩

theorem Vec.smul (hv : T.Vec a v) (c : ℂ) : T.Vec a (c • v) := by
  intro i
  rw [Matrix.mulVec_smul,hv i,smul_comm]

theorem Vec.sub (hv : T.Vec a v) (hw : T.Vec a w) : T.Vec a (v-w) := by
  intro i
  rw [Matrix.mulVec_sub,hv i,hw i,smul_sub]

theorem Root.add (hx : T.Root a X) (hy : T.Root a Y) : T.Root a (X+Y) := by
  refine ⟨(space h).add_mem hx.1 hy.1, fun i => ?_⟩
  rw [Matrix.mul_add,Matrix.add_mul,smul_add,← hx.2,← hy.2]
  abel

theorem Root.smul (hx : T.Root a X) (c : ℂ) : T.Root a (c • X) := by
  refine ⟨(space h).smul_mem c hx.1,fun i => ?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,hx.2,smul_comm]

theorem generic (T : Torus h r) : ∃ t : E, ∀ a ∈ T.W, ⟪t,a⟫ ≠ 0 := by
  suffices ∀ S : Set E, S.Finite → S ⊆ T.W → ∃ t : E, ∀ a ∈ S, ⟪t,a⟫ ≠ 0 from
    this _ T.W_finite Subset.rfl
  intro S hs
  induction S,hs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0,by simp⟩
  | @insert a S _ hf ih =>
    intro hS
    obtain ⟨t,ht⟩ := ih ((subset_insert a S).trans hS)
    obtain ⟨c,hc⟩ := ((hf.insert a).image (fun b => -⟪t,b⟫ / ⟪a,b⟫)).exists_notMem
    refine ⟨t + c • a,?_⟩
    intro b hb
    rw [inner_add_left,real_inner_smul_left]
    intro he
    by_cases ho : ⟪a,b⟫ = 0
    · rcases hb with rfl | hb
      · exact (real_inner_self_pos.mpr (hS (mem_insert _ _)).1).ne' ho
      · exact ht _ hb (by rw [ho,mul_zero,add_zero] at he; exact he)
    · exact hc ⟨b,hb,((eq_div_iff ho).mpr (by linarith)).symm⟩

def realSum (T : Torus h r) (t : E) := ∑ i, t i • T.b i

theorem realSum_mem (T : Torus h r) (t : E) : T.realSum t ∈ algebra h :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (T.gen i)

theorem axis_lift (T : Torus h r) (t : E) :
    T.axisSum t = Complex.I • lift (T.realSum t) := by
  ext i j
  simp [axisSum,realSum,H,lift,Matrix.sum_apply,Finset.mul_sum,mul_left_comm]

theorem axis_adj (T : Torus h r) (t : E) : (T.axisSum t)ᴴ = T.axisSum t := by
  simp [axisSum,conjTranspose_sum]

theorem generic_ker {t : E} (ht : ∀ a ∈ T.W, ⟪t,a⟫ ≠ 0) (hz : T.axisSum t *ᵥ v = 0) :
    T.Vec 0 v := by
  intro i
  simp only [PiLp.zero_apply,Complex.ofReal_zero,zero_smul]
  apply dotProduct_star_self_eq_zero.mp
  apply T.vec_ind (fun w => star w ⬝ᵥ T.H i *ᵥ v = 0) (by simp) (by
    intro x y hx hy
    rw [star_add,add_dotProduct,hx,hy,add_zero])
  intro a w hw
  rw [← T.H_adj i,← dual,hw i,star_smul,smul_dotProduct]
  by_cases ha : a = 0
  · simp [ha]
  by_cases he : w = 0
  · simp [he]
  have hh := dual (T.axisSum t) w v
  rw [axis_adj,hz,hw.axis,star_smul,smul_dotProduct,dotProduct_zero] at hh
  rw [(smul_eq_zero.mp hh).resolve_left (by simp [ht a ⟨ha,w,he,hw⟩]),smul_zero]

theorem normalize {x : Coord n → ℝ} (hx : x ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (c • x) ⬝ᵥ (c • x) = 1 := by
  have hp : 0 < x ⬝ᵥ x := by
    have hh := (real_inner_self_pos (x := WithLp.toLp 2 x)).mpr (by simpa using hx)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
    simpa using hh
  refine ⟨(√(x ⬝ᵥ x))⁻¹,by positivity,?_⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

@[simp] theorem cv_zero : cv (0 : Coord n → ℝ) = 0 := by ext; simp [cv]
@[simp] theorem cv_star (x : Coord n → ℝ) : star (cv x) = cv x := by ext; simp [cv]
@[simp] theorem cv_dot (x y : Coord n → ℝ) : cv x ⬝ᵥ cv y = ↑(x ⬝ᵥ y) := by
  simp [cv,dotProduct]
@[simp] theorem cv_smul (c : ℝ) (x : Coord n → ℝ) : cv (c • x) = (c : ℂ) • cv x := by
  ext; simp [cv]

structure Pole (T : Torus h r) where
  u : Coord n → ℝ
  unit : u ⬝ᵥ u = 1
  fixed : T.Vec 0 (cv u)

/-- Choose a generator avoiding all nonzero weight hyperplanes. In odd
dimension its kernel is nontrivial and consists of common fixed vectors. -/
theorem pole (T : Torus h r) (hn : Even n) : Nonempty (Pole T) := by
  obtain ⟨t,ht⟩ := T.generic
  have ho : Odd (Fintype.card (Coord n)) := by
    simp only [Coord,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,add_comm 1]
    exact hn.add_one
  have hd := det_transpose (T.realSum t)
  rw [skew h (T.realSum_mem t),det_neg,ho.neg_one_pow] at hd
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (T.realSum t).det = 0 by linarith)
  obtain ⟨c,_,hc⟩ := normalize hx
  refine ⟨_,hc,generic_ker ht ?_⟩
  rw [axis_lift, Matrix.smul_mulVec,lift_mulVec,Matrix.mulVec_smul,he,smul_zero,
    cv_zero,smul_zero]

theorem eval_complex (h : TransitiveRotations G) {x : Coord n → ℝ}
    (hx : x ≠ 0) (hv : cv x ⬝ᵥ v = 0) : ∃ X ∈ space h, X *ᵥ cv x = v := by
  obtain ⟨c,hc,hu⟩ := normalize hx
  let y := fun i => (v i).re
  let z := fun i => (v i).im
  have hy : (c • x) ⬝ᵥ (c • y) = 0 := by
    have he : x ⬝ᵥ y = 0 := by simpa [cv,dotProduct,y] using congrArg Complex.re hv
    rw [smul_dotProduct,dotProduct_smul,he,smul_zero,smul_zero]
  have hz : (c • x) ⬝ᵥ (c • z) = 0 := by
    have he : x ⬝ᵥ z = 0 := by simpa [cv,dotProduct,z] using congrArg Complex.im hv
    rw [smul_dotProduct,dotProduct_smul,he,smul_zero,smul_zero]
  obtain ⟨A,ha,he⟩ := evaluation h _ _ hu hy
  obtain ⟨B,hb,hf⟩ := evaluation h _ _ hu hz
  rw [Matrix.mulVec_smul] at he hf
  refine ⟨_,⟨A,ha,B,hb,rfl⟩,?_⟩
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,lift_mulVec,lift_mulVec,
    smul_right_injective _ hc he,smul_right_injective _ hc hf]
  funext i
  simp [cv,y,z]
  rw [mul_comm,Complex.re_add_im]

namespace Pole
variable (U : Pole T)

theorem nonzero : U.u ≠ 0 := by
  intro he
  have hu := U.unit
  simp [he] at hu

@[simp] theorem length : star (cv U.u) ⬝ᵥ cv U.u = 1 := by simp [U.unit]

/-- Keep the component of the generator in the required root space.
Orthogonality shows that its value at the pole is still the prescribed vector. -/
theorem image (hv : T.Vec a v) (hp : cv U.u ⬝ᵥ v = 0) :
    ∃ X, T.Root a X ∧ X *ᵥ cv U.u = v := by
  obtain ⟨A,ha,he⟩ := eval_complex h U.nonzero hp
  let P (B : C) := ∃ X, T.Root a X ∧ ∀ w, T.Vec a w →
    star w ⬝ᵥ X *ᵥ cv U.u = star w ⬝ᵥ B *ᵥ cv U.u
  have hz : T.Root a 0 := ⟨(space h).zero_mem,by simp⟩
  have hh : P A := by
    refine T.root_ind P ⟨_,hz,fun _ _ => rfl⟩ ?_ ?_ A ha
    · rintro B D ⟨X,hx,hex⟩ ⟨Y,hy,hey⟩
      refine ⟨_,hx.add hy,fun w hw => ?_⟩
      rw [Matrix.add_mulVec,Matrix.add_mulVec,dotProduct_add,dotProduct_add,hex _ hw,hey _ hw]
    · intro b B hb
      by_cases hba : a = b
      · subst b; exact ⟨_,hb,fun _ _ => rfl⟩
      refine ⟨_,hz,fun w hw => ?_⟩
      rw [Matrix.zero_mulVec,dotProduct_zero,
        hw.orthog (hb.move U.fixed) (by rwa [add_zero])]
  obtain ⟨X,hx,hex⟩ := hh
  refine ⟨X,hx,sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp ?_)⟩
  have hw := hx.move U.fixed
  rw [add_zero] at hw
  rw [dotProduct_sub,hex _ (hw.sub hv),he,sub_self]

theorem line_zero (hv : T.Vec 0 v) : v = (cv U.u ⬝ᵥ v) • cv U.u := by
  obtain ⟨X,hx,he⟩ := U.image (hv.sub (U.fixed.smul (cv U.u ⬝ᵥ v))) (by
    rw [dotProduct_sub,dotProduct_smul,cv_dot,U.unit]; simp)
  have hc (i) : T.H i * X = X * T.H i := sub_eq_zero.mp (by simpa using hx.2 i)
  apply sub_eq_zero.mp
  rw [← he, ← T.expansion hx.1 hc, Matrix.sum_mulVec]
  simp [Matrix.smul_mulVec,U.fixed _]

theorem perpendicular (ha : a ≠ 0) (hv : T.Vec a v) : cv U.u ⬝ᵥ v = 0 := by
  simpa using U.fixed.orthog hv ha.symm

include U in
theorem roots : T.W ⊆ T.R := by
  rintro a ⟨ha,v,hv,hV⟩
  obtain ⟨X,hx,he⟩ := U.image hV (U.perpendicular ha hV)
  exact ⟨ha,X,fun hz => hv (by rw [← he,hz,Matrix.zero_mulVec]),hx⟩

include U in
theorem line (ha : a ≠ 0) (hv : T.Vec a v) (hn : v ≠ 0) (hw : T.Vec a w) :
    ∃ c : ℂ, w = c • v := by
  obtain ⟨X,hx,he⟩ := U.image hv (U.perpendicular ha hv)
  obtain ⟨Y,hy,hf⟩ := U.image hw (U.perpendicular ha hw)
  obtain ⟨c,hc⟩ := hx.line hy ha (fun hz => hn (by rw [← he,hz,Matrix.zero_mulVec]))
  exact ⟨c,by rw [← hf,hc,Matrix.smul_mulVec,he]⟩

end Pole

theorem across (ha : a ∈ T.W) (hb : b ∈ T.W) (ho : ⟪a,b⟫ = 0) (U : Pole T) :
    a + b ∈ T.R := by
  have hr := U.roots ha
  have hs := U.roots hb
  have hn : a ≠ b := by
    rintro rfl
    exact (real_inner_self_pos.mpr ha.1).ne' ho
  have hm : -a ≠ b := by
    rintro rfl
    rw [inner_neg_right] at ho
    exact (real_inner_self_pos.mpr ha.1).ne' (neg_eq_zero.mp ho)
  have hna : a ≠ -a := by
    intro he
    have h0 := real_inner_self_pos.mpr ha.1
    have h1 := congrArg (fun v => ⟪a,v⟫) he
    rw [inner_neg_right] at h1
    linarith
  obtain ⟨_,v,hv,hV⟩ := ha
  obtain ⟨_,w,hw,hW⟩ := hb
  let x := fun i => 2 * (v i).re
  have he : cv x = v + star v := by
    funext i
    simp [x,cv,Complex.add_conj]
  have hx : x ≠ 0 := by
    intro h0
    have hz := congrArg (fun z => star v ⬝ᵥ z) he
    rw [h0,cv_zero,dotProduct_zero,dotProduct_add,hV.orthog hV.conjugate hna,add_zero] at hz
    exact hv (dotProduct_star_self_eq_zero.mp hz.symm)
  have hp : cv x ⬝ᵥ w = 0 := by
    rw [← cv_star x,he,star_add,add_dotProduct,hV.orthog hW hn,
      hV.conjugate.orthog hW hm,add_zero]
  obtain ⟨A,hA,hw'⟩ := eval_complex h hx hp
  by_contra hnr
  apply hw
  apply dotProduct_star_self_eq_zero.mp

  nth_rw 2 [← hw']
  apply T.root_ind (fun X => star w ⬝ᵥ X *ᵥ cv x = 0) (by simp) (by
    intro X Y hX hY
    rw [Matrix.add_mulVec,dotProduct_add,hX,hY,zero_add]) _ _ hA
  intro c X hX
  by_cases hz : X = 0
  · simp [hz]
  rw [he,Matrix.mulVec_add,dotProduct_add,hW.orthog (hX.move hV),
    hW.orthog (hX.move hV.conjugate),add_zero]
  · intro h'
    have hc : a + b = c := by rw [h']; abel
    exact hnr ⟨fun hx => hm (neg_eq_iff_add_eq_zero.mpr hx),X,hz,hc.symm ▸ hX⟩
  · intro h'
    have hc : b-a = c := by rw [h']; abel
    exact hnr (orthogonal_sum hr hs ho ⟨sub_ne_zero.mpr hn.symm,X,hz,hc.symm ▸ hX⟩)

end
end FromAxioms.SphereCartan.Torus
