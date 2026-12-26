import math.SphereStrings

/-!
# Rotations on real weight planes and Lie generation by the weight operators
-/

namespace Theory.SphereCartan.Torus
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

open scoped ComplexOrder

open NormedSpace SphereWeights
open Complex (I)
open scoped Matrix.Norms.Operator

theorem lift_exp (A : M) : lift (exp A) = exp (lift A) := by
  have hc : Continuous (Complex.ofRealHom.mapMatrix (m := Coord n)) := by
    change Continuous fun B : M => lift B
    apply continuous_matrix
    intro i j
    simp only [lift,Matrix.map_apply]
    fun_prop
  exact map_exp _ hc A

theorem turn {a t : E} (hv : T.Vec a v)
    (he : ⟪a,t⟫ = 1 ∨ ⟪a,t⟫ = -1) :
    lift (exp (Real.pi • T.realSum t)) *ᵥ v = -v := by
  have hh := hv.axis t
  rw [axis_lift,Matrix.smul_mulVec,real_inner_comm] at hh
  have hx : lift (Real.pi • T.realSum t) *ᵥ v =
      (-((Real.pi : ℂ) * I) * ↑⟪a,t⟫) • v := by
    rw [lift_smul, Matrix.smul_mulVec,← smul_smul,← hh,smul_smul,
      neg_mul, mul_assoc,Complex.I_mul_I, mul_neg_one,neg_neg]
  rw [lift_exp,exp_vector hx,← Complex.exp_eq_exp_ℂ]
  rcases he with he | he
  · rw [he,Complex.ofReal_one,mul_one,Complex.exp_neg_pi_mul_I,neg_one_smul]
  · rw [he,Complex.ofReal_neg,Complex.ofReal_one,neg_mul_neg,mul_one,Complex.exp_pi_mul_I,
      neg_one_smul]

theorem turn_zero (U : Pole T) (t : E) : exp (Real.pi • T.realSum t) *ᵥ U.u = U.u := by
  apply SphereLie.fixed
  rw [Matrix.smul_mulVec]
  have he := U.fixed.axis t
  rw [axis_lift,Matrix.smul_mulVec,lift_mulVec,inner_zero_right,Complex.ofReal_zero,
    zero_smul] at he
  have hz := (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  have hx : T.realSum t *ᵥ U.u = 0 := by
    funext i
    exact Complex.ofReal_injective (congrFun hz i)
  rw [hx,smul_zero]

def re (v : V) : Coord n → ℝ := fun i => (v i).re
def im (v : V) : Coord n → ℝ := fun i => (v i).im

theorem real_action (A : M) (hv : lift A *ᵥ v = -v) :
    A *ᵥ re v = -re v ∧ A *ᵥ im v = -im v := by
  constructor
  · funext i
    simpa [lift,re,mulVec,dotProduct] using congrArg Complex.re (congrFun hv i)
  · funext i
    simpa [lift,im,mulVec,dotProduct] using congrArg Complex.im (congrFun hv i)

namespace Frame
variable (F : Frame T)

theorem directions (t : E) (ht : ∀ a ∈ T.W, ⟪t,a⟫ ≠ 0) :
    ∃ d : E → Coord n → ℝ, (∀ a ∈ T.W, d a = re (F.f a) ∨ d a = im (F.f a)) ∧
      Submodule.span ℝ (insert F.u (d '' T.W)) = ⊤ := by
  let d := fun a => if 0 < ⟪t,a⟫ then re (F.f a) else im (F.f a)
  refine ⟨d,fun a _ => by unfold d; split <;> simp,?_⟩
  let S := Submodule.span ℝ (insert F.u (d '' T.W))
  have hu : F.u ∈ S := Submodule.subset_span (mem_insert _ _)
  have hd (a) (ha : a ∈ T.W) : d a ∈ S :=
    Submodule.subset_span (Or.inr ⟨_,ha,rfl⟩)
  have hh (a) (ha : a ∈ T.W) : re (F.f a) ∈ S ∧ im (F.f a) ∈ S := by
    have h1 := hd a ha
    have h2 := hd _ (negative ha)
    have hr : re (star (F.f a)) = re (F.f a) := by ext; simp [re]
    have hi : im (star (F.f a)) = -im (F.f a) := by ext; simp [im]
    simp only [d,inner_neg_right,F.dual a ha,hr,hi] at h1 h2
    rcases lt_or_gt_of_ne (ht a ha) with he | he
    · rw [ite_eq_right he.not_gt] at h1
      rw [ite_eq_left (by linarith)] at h2
      exact ⟨h2,h1⟩
    · rw [ite_eq_left he] at h1
      rw [ite_eq_right (by linarith)] at h2
      exact ⟨h1, S.neg_mem_iff.mp h2⟩
  apply top_unique
  intro x _
  have hr : x = re (cv x) := by ext; simp [re,cv]
  rw [hr]
  apply T.vec_ind (fun v => re v ∈ S)
    (by rw [show re (0 : V) = 0 by ext; simp [re]]; exact S.zero_mem) (by
    intro x y hx hy
    rw [show re (x+y) = re x + re y by ext; simp [re]]
    exact S.add_mem hx hy)
  intro a v hv
  by_cases h0 : a = 0
  · subst a
    rw [F.toPole.line_zero hv]
    convert S.smul_mem (cv F.u ⬝ᵥ v).re hu using 1
    ext; simp [re,cv]
  by_cases hz : v = 0
  · rw [hz]; rw [show re (0 : V) = 0 by ext; simp [re]]; exact S.zero_mem
  obtain ⟨hr,hi⟩ := hh a ⟨h0,_,hz,hv⟩
  obtain ⟨c,rfl⟩ := F.span_vec hv
  convert S.sub_mem (S.smul_mem c.re hr) (S.smul_mem c.im hi) using 1
  ext; simp [re,im]

include F in
theorem planes : Nonempty (Planes G T.W) := by
  obtain ⟨t,ht⟩ := T.generic
  obtain ⟨d,hd,hs⟩ := F.directions t ht
  refine ⟨F.u,F.unit,d,?_,hs,?_⟩
  · intro a ha
    have h0 := F.toPole.perpendicular ha.1 (F.eigen a ha)
    rcases hd a ha with he | he
    · rw [he]
      simpa [cv,re,dotProduct] using congrArg Complex.re h0
    · rw [he]
      simpa [cv,im,dotProduct] using congrArg Complex.im h0
  · intro s
    refine ⟨_,T.realSum_mem s Real.pi,turn_zero F.toPole s,?_⟩
    intro a ha he
    have hh := real_action _ (turn (F.eigen a ha) he)
    rcases hd a ha with hx | hx
    · rw [hx]; exact hh.1
    · rw [hx]; exact hh.2

include F in
theorem spectrum : Nonempty (Spectrum G T.W T.R) := by
  obtain ⟨P⟩ := F.planes
  exact ⟨basic F.toPole,F.size,T.W_finite,P,F.raising⟩

end Frame

theorem Root.orthog (hx : T.Root a X) (hy : T.Root b Y) (hn : a ≠ b) :
    (X*Yᴴ).trace = 0 := by
  by_contra hz
  apply hn
  ext i
  have he := adtrace (T.H i) X Y
  rw [H_adj,hx.2,hy.2,conjTranspose_smul,Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at he
  simp only [Complex.star_def, Complex.conj_ofReal] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ hz he)

namespace Frame
variable (F : Frame T)

theorem adj (ha : a ∈ T.W) : (F.raise a)ᴴ = -F.raise (-a) := by
  have hn := negative ha
  obtain ⟨c,he⟩ := (F.root _ hn).line (F.root _ ha).adj hn.1 (F.nonzero hn)
  have hv := congrArg star (F.send _ ha)
  rw [star_mulVec,cv_star,← Matrix.mulVec_transpose,
    cskew h (adj_mem h (F.root _ ha).1),Matrix.neg_mulVec,he,Matrix.smul_mulVec,F.send _ hn,
    ← F.dual _ ha,← neg_smul] at hv
  have hc : -c = 1 := smul_left_injective ℂ (F.ne hn) (hv.trans (one_smul _ _).symm)
  rw [he,neg_eq_iff_eq_neg.mp hc,neg_one_smul]

/-- Trace against a raising operator reads off one component of the
velocity at the pole. This identifies the orthogonal complement of the stabilizer. -/
theorem pairing (ha : a ∈ T.W) (hx : X ∈ space h) :
    (X * (F.raise a)ᴴ).trace =
      (star (F.f a) ⬝ᵥ X *ᵥ cv F.u) * (F.raise a * (F.raise a)ᴴ).trace := by
  refine T.root_ind (fun X => (X * (F.raise a)ᴴ).trace =
    (star (F.f a) ⬝ᵥ X *ᵥ cv F.u) * (F.raise a * (F.raise a)ᴴ).trace)
    (by simp) ?_ ?_ _ hx
  · intro X Y hX hY
    rw [Matrix.add_mul,Matrix.trace_add,Matrix.add_mulVec,dotProduct_add,add_mul,hX,hY]
  intro b Y hY
  by_cases he : a = b
  · subst b
    obtain ⟨c,rfl⟩ := (F.root a ha).line hY ha.1 (F.nonzero ha)
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_mulVec,F.send _ ha,
      dotProduct_smul,F.norm _ ha,smul_eq_mul,smul_eq_mul,mul_one]
  rw [hY.orthog (F.root _ ha) (Ne.symm he),
    (F.eigen _ ha).orthog (hY.move F.fixed) (by rwa [add_zero]),zero_mul]

theorem kills (hx : X ∈ space h)
    (ho : ∀ a ∈ T.W, (X * (F.raise a)ᴴ).trace = 0) : X *ᵥ cv F.u = 0 := by
  have hz : cv F.u ⬝ᵥ X *ᵥ cv F.u = 0 := by
    have he : cv F.u ⬝ᵥ X *ᵥ cv F.u = -(cv F.u ⬝ᵥ X *ᵥ cv F.u) := by
      conv_lhs =>
        rw [dotProduct_mulVec,← Matrix.mulVec_transpose,cskew h hx,Matrix.neg_mulVec,
          neg_dotProduct,dotProduct_comm]
    exact (self_eq_neg.mp he)
  apply dotProduct_star_self_eq_zero.mp
  apply T.vec_ind (fun v => star v ⬝ᵥ X *ᵥ cv F.u = 0) (by simp) (by
    intro x y hx hy; rw [star_add,add_dotProduct,hx,hy,zero_add])
  intro a v hv
  by_cases hn : v = 0
  · simp [hn]
  obtain ⟨c,hc⟩ := F.span_vec hv
  rw [hc,star_smul,smul_dotProduct]
  by_cases h0 : a = 0
  · rw [h0,F.zero,cv_star,hz,smul_zero]
  have ha : a ∈ T.W := ⟨h0,_,hn,hv⟩
  have he := ho a ha
  rw [F.pairing ha hx] at he
  rw [(mul_eq_zero.mp he).resolve_right (trace_pos (F.nonzero ha)),smul_zero]

/-- Any generator perpendicular to the raising operators kills the pole.
If it is perpendicular to their brackets too, it kills every weight line. -/
theorem generate (L : Submodule ℂ C) (hr : ∀ a ∈ T.W, F.raise a ∈ L)
    (hc : ∀ A ∈ L, ∀ B ∈ L, A*B-B*A ∈ L) : space h ≤ L := by
  let P := space h ⊓ L
  have hp (a) (ha : a ∈ T.W) : F.raise a ∈ P := ⟨(F.root _ ha).1,hr _ ha⟩
  have hz (Z : C) (hZ : Z ∈ space h) (ho : ∀ A ∈ P, (Z*Aᴴ).trace = 0) : Z = 0 := by
    have hu := F.kills hZ (fun a ha => ho _ (hp a ha))
    have hf (a) (ha : a ∈ T.W) : Z *ᵥ F.f a = 0 := by
      have hv := F.kills (closed_comm h (F.root _ ha).1 hZ) (by
        intro b hb
        rw [adtrace]
        apply ho
        have hh : (F.raise a)ᴴ ∈ P := by
          rw [F.adj ha]
          exact P.neg_mem (hp _ (negative ha))
        exact ⟨closed_comm h hh.1 (hp _ hb).1,hc _ hh.2 _ (hr _ hb)⟩)
      rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hu,
        Matrix.mulVec_zero,F.send _ ha,zero_sub,neg_eq_zero] at hv
      exact hv
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.zero_mulVec]
    apply T.vec_ind (fun v => Z *ᵥ v = 0) (Matrix.mulVec_zero _) (by
      intro x y hx hy; rw [Matrix.mulVec_add,hx,hy,add_zero])
    intro a x hx
    by_cases he : x = 0
    · simp [he]
    obtain ⟨c,he'⟩ := F.span_vec hx
    rw [he',Matrix.mulVec_smul]
    by_cases h0 : a = 0
    · rw [h0,F.zero,hu,smul_zero]
    rw [hf a ⟨h0,x,he,hx⟩,smul_zero]
  intro X hx
  let Q := P.map flat.toLinearMap
  have hs : flat X ∈ Q ⊔ Qᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨_,⟨Y,hy,rfl⟩,z,hz',he⟩ := Submodule.mem_sup.mp hs
  have he' : flat (X-Y) = z := by
    rw [map_sub,← he]; exact add_sub_cancel_left _ _
  have hh : X-Y = 0 := by
    apply hz _ ((space h).sub_mem hx hy.1)
    intro A ha
    rw [← flat_inner,he']
    exact hz' _ ⟨A,ha,rfl⟩
  exact (sub_eq_zero.mp hh).symm ▸ hy.2

end Frame

end
end Theory.SphereCartan.Torus
