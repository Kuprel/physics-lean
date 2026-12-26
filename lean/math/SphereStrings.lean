import math.SphereEigen

/-!
# Integral root strings, reflection of weights and normalized raising operators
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

theorem Root.iterate (hx : T.Root a X) (hv : T.Vec b v) (p : ℕ) :
    T.Vec (b + (p : ℝ) • a) (X^p *ᵥ v) := by
  induction p with
  | zero => simpa
  | succ p ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,Nat.cast_succ,add_smul,one_smul,
      ← add_assoc,add_comm _ a]
    exact hx.move ih

theorem highest (hx : T.Root a X) (ha : a ≠ 0) (hv : T.Vec b v) (hn : v ≠ 0) :
    ∃ p : ℕ, X^p *ᵥ v ≠ 0 ∧ X *ᵥ X^p *ᵥ v = 0 := by
  let f : ℕ → E := fun i => b + (i : ℝ) • a
  have hi : Function.Injective f := by
    intro i j he
    exact Nat.cast_injective (R := ℝ) (smul_left_injective ℝ ha (add_left_cancel he))
  let S := {i : ℕ | X^i *ᵥ v ≠ 0}
  have hf : S.Finite := by
    apply ((T.W_finite.insert 0).preimage hi.injOn).subset
    intro i h'
    by_cases hh : f i = 0
    · exact Or.inl hh
    exact Or.inr ⟨hh,_,h',hx.iterate hv i⟩
  obtain ⟨p,hp,hmax⟩ := hf.exists_maximalFor id _ ⟨0,by simpa [S] using hn⟩
  refine ⟨p,hp,?_⟩
  by_contra he
  have ht : p + 1 ∈ S := by
    change X^(p+1) *ᵥ v ≠ 0
    rwa [pow_succ',← Matrix.mulVec_mulVec]
  exact Nat.not_succ_le_self p (hmax ht (Nat.le_succ p))

theorem Root.action (hx : T.Root a X) (hv : T.Vec b v) :
    X *ᵥ Xᴴ *ᵥ v - Xᴴ *ᵥ X *ᵥ v = ((X*Xᴴ).trace * (⟪a,b⟫ : ℂ)) • v := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.sub_mulVec,hx.formula hx,
    Matrix.smul_mulVec,hv.axis,smul_smul]

theorem ladder (hx : T.Root a X) (hv : T.Vec b v) (hz : X *ᵥ v = 0) (j : ℕ) :
    X *ᵥ (Xᴴ)^(j+1) *ᵥ v =
      ((↑j+1 : ℂ) * (X*Xᴴ).trace * (↑⟪a,b⟫ - ↑j/2 * ↑⟪a,a⟫)) • ((Xᴴ)^j *ᵥ v) := by
  induction j with
  | zero =>
    have he := hx.action hv
    simpa [hz] using he
  | succ j ih =>
    have he := hx.action (hx.adj.iterate hv (j+1))
    rw [pow_succ' _ (j+1),← Matrix.mulVec_mulVec,sub_eq_iff_eq_add.mp he,ih,
      Matrix.mulVec_smul,Matrix.mulVec_mulVec,← pow_succ',← add_smul,
      inner_add_right,real_inner_smul_right, inner_neg_right]
    congr 1
    push_cast
    ring

/-- Raise p steps to the top of the string, then lower q steps to the
bottom. The vanishing next step determines the integer q - 2p. -/
theorem string (ha : a ∈ T.R) (hb : b ∈ T.W) :
    ∃ k : ℤ, 2 * ⟪a,b⟫ = k * ⟪a,a⟫ ∧
      (0 ≤ k → b - (k : ℝ) • a ∈ T.W) := by
  obtain ⟨ha,X,hx,hX⟩ := ha
  obtain ⟨hb,v,hv,hV⟩ := hb
  obtain ⟨p,hp,hp'⟩ := highest hX ha hV hv
  have hw := hX.iterate hV p
  obtain ⟨q,hq,hq'⟩ := highest hX.adj (neg_ne_zero.mpr ha) hw hp
  have he := ladder hX hw hp' q
  rw [Matrix.mulVec_mulVec,← pow_succ'] at hq'
  rw [hq',Matrix.mulVec_zero,eq_comm] at he
  have hh := (smul_eq_zero.mp he).resolve_right hq
  have hd := (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero q) (trace_pos hx))
  let k : ℤ := q - 2 * (p : ℤ)
  have hf : 2 * ⟪a,b⟫ = k * ⟪a,a⟫ := by
    have ht : ⟪a,b + (p : ℝ) • a⟫ - (q : ℝ) / 2 * ⟪a,a⟫ = 0 := by
      apply Complex.ofReal_injective
      push_cast
      exact hd
    rw [inner_add_right,real_inner_smul_right] at ht
    dsimp [k]
    push_cast
    linarith
  refine ⟨k,hf,fun hk => ?_⟩
  have hpq : p ≤ q := by unfold k at hk; omega
  have hn : (Xᴴ)^(q-p) *ᵥ X^p *ᵥ v ≠ 0 := by
    intro hz
    apply hq
    rw [← Nat.add_sub_of_le hpq, pow_add,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  have hne : b - (k : ℝ) • a ≠ 0 := by
    intro hz
    have h1 : ⟪a,b - (k : ℝ) • a⟫ = 0 := by rw [hz,inner_zero_right]
    rw [inner_sub_right,real_inner_smul_right] at h1
    have h2 : (k : ℝ) = 0 := (mul_eq_zero.mp (show (k : ℝ) * ⟪a,a⟫ = 0 by
      linarith)).resolve_right (real_inner_self_pos.mpr ha).ne'
    simp [h2,hb] at hz
  refine ⟨hne,_,hn,?_⟩
  have heq : b - (k : ℝ) • a = b + (p : ℝ) • a + ((q-p : ℕ) : ℝ) • -a := by
    unfold k
    rw [Nat.cast_sub hpq]
    push_cast
    module
  rw [heq]
  exact hX.adj.iterate hw (q-p)

theorem reflect (ha : a ∈ T.R) (hb : b ∈ T.W) {k : ℝ}
    (he : 2 * ⟪a,b⟫ = k * ⟪a,a⟫) : b - k • a ∈ T.W := by
  wlog hk : 0 ≤ k generalizing b k
  · have hh := negative (this (negative hb) (k := -k)
      (by rw [inner_neg_right]; linarith) (by linarith))
    simpa [neg_smul, sub_eq_add_neg,add_comm] using hh
  obtain ⟨j,hj,h⟩ := string ha hb
  have hh : k = (j : ℝ) := mul_right_cancel₀
    (real_inner_self_pos.mpr ha.1).ne' (he.symm.trans hj)
  rw [hh] at hk ⊢
  exact h (by exact_mod_cast hk)

open SphereWeights

theorem basic (U : Pole T) : Basic T.W T.R where
  root := U.roots
  nz := fun ha => ha.1
  neg := negative
  reduced := fun ha => no_double (U.roots ha)
  integral := fun ha hb => (string ha hb).imp fun _ hk => hk.1
  reflect := fun ha hb he => reflect (U.roots ha) hb he
  across := fun ha hb ho => across ha hb ho U

theorem unit_vec (ha : a ∈ T.W) :
    ∃ v : V, T.Vec a v ∧ star v ⬝ᵥ v = 1 := by
  obtain ⟨_,v,hv,hV⟩ := ha
  let x := WithLp.toLp 2 v
  have hh : x ≠ 0 := by simpa [x] using hv
  let c := (↑‖x‖ : ℂ)⁻¹
  refine ⟨_,hV.smul c,?_⟩
  rw [dotProduct_comm]
  change inner ℂ (c • x) (c • x) = 1
  rw [inner_self_eq_norm_sq_to_K,show ‖c • x‖ = 1 from norm_smul_inv_norm hh]
  simp

/-- Choose one unit vector per weight, respecting conjugation, and
normalize the corresponding root operator by its action on the pole. -/
structure Frame (T : Torus h r) extends Pole T where
  f : E → (Coord n → ℂ)
  raise : E → Matrix (Coord n) (Coord n) ℂ
  zero : f 0 = cv u
  norm : ∀ a ∈ T.W, star (f a) ⬝ᵥ f a = 1
  dual : ∀ a ∈ T.W, f (-a) = star (f a)
  eigen : ∀ a ∈ T.W, T.Vec a (f a)
  root : ∀ a ∈ T.W, T.Root a (raise a)
  send : ∀ a ∈ T.W, raise a *ᵥ cv u = f a

theorem frame (U : Pole T) : Nonempty (Frame T) := by
  classical
  obtain ⟨t,ht⟩ := T.generic
  choose! g hg h1 using fun a (ha : a ∈ T.W) => unit_vec ha
  let f := fun a : E => if a = 0 then cv U.u else
    if 0 < ⟪t,a⟫ then g a else star (g (-a))
  have he (a) (ha : a ∈ T.W) : T.Vec a (f a) := by
    simp only [f,ite_eq_right ha.1]
    split
    · exact hg a ha
    · simpa using (hg _ (negative ha)).conjugate
  have hn (a) (ha : a ∈ T.W) : star (f a) ⬝ᵥ f a = 1 := by
    simp only [f,ite_eq_right ha.1]
    split
    · exact h1 a ha
    · rw [star_star,dotProduct_comm,h1 _ (negative ha)]
  have hd (a) (ha : a ∈ T.W) : f (-a) = star (f a) := by
    simp only [f,ite_eq_right ha.1,ite_eq_right (negative ha).1,inner_neg_right,neg_neg]
    rcases lt_or_gt_of_ne (ht a ha) with hh | hh
    · rw [ite_eq_left (by linarith),ite_eq_right (by linarith),star_star]
    · rw [ite_eq_right (by linarith),ite_eq_left hh]
  choose! A hA hB using fun a (ha : a ∈ T.W) =>
    U.image (he a ha) (U.perpendicular ha.1 (he a ha))
  exact ⟨U,f,A,by simp [f],hn,hd,he,hA,hB⟩

namespace Frame
variable (F : Frame T)

theorem ne (ha : a ∈ T.W) : F.f a ≠ 0 := by
  intro hz
  have he := F.norm a ha
  simp [hz] at he

theorem nonzero (ha : a ∈ T.W) : F.raise a ≠ 0 := by
  intro hz
  exact F.ne ha (by rw [← F.send a ha,hz,Matrix.zero_mulVec])

theorem all_vec (ha : a ∈ insert 0 T.W) : T.Vec a (F.f a) := by
  rcases ha with rfl | ha
  · rw [F.zero]; exact F.fixed
  exact F.eigen a ha

theorem all_norm (ha : a ∈ insert 0 T.W) : star (F.f a) ⬝ᵥ F.f a = 1 := by
  rcases ha with rfl | ha
  · rw [F.zero]; exact F.toPole.length
  exact F.norm a ha

theorem span_vec (hv : T.Vec a v) : ∃ c : ℂ, v = c • F.f a := by
  by_cases hz : v = 0
  · exact ⟨0,by rw [hz,zero_smul]⟩
  by_cases h0 : a = 0
  · subst a; rw [F.zero]; exact ⟨_,F.toPole.line_zero hv⟩
  have ha : a ∈ T.W := ⟨h0,_,hz,hv⟩
  exact F.toPole.line h0 (F.eigen a ha) (F.ne ha) hv

include F in
theorem size : T.W.ncard = n := by
  classical
  let S := insert 0 T.W
  let : Fintype S := (T.W_finite.insert 0).fintype
  let g := fun a : S => WithLp.toLp 2 (F.f a.val)
  have hi : Orthonormal ℂ g := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    split
    · subst j; exact F.all_norm i.property
    · rename_i h
      exact (F.all_vec i.property).orthog (F.all_vec j.property) (fun h' => h (Subtype.ext h'))
  have hs : ⊤ ≤ Submodule.span ℂ (range g) := by
    intro x _
    apply T.vec_ind (fun v => WithLp.toLp 2 v ∈ Submodule.span ℂ (range g))
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) _ x.ofLp
    intro a v hv
    by_cases hz : v = 0
    · rw [hz]; exact Submodule.zero_mem _
    have ha : a ∈ S := by
      by_cases h0 : a = 0
      · exact Or.inl h0
      exact Or.inr ⟨h0,_,hz,hv⟩
    obtain ⟨c,rfl⟩ := F.span_vec hv
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩)
  have ht := Module.finrank_eq_card_basis (Module.Basis.mk hi.linearIndependent hs)
  rw [finrank_euclideanSpace,Set.fintypeCard_eq_ncard, Set.ncard_insert_of_notMem
    (show 0 ∉ T.W from fun h => h.1 rfl) T.W_finite] at ht
  simp [Coord] at ht
  omega

theorem adjoint (ha : a ∈ T.W) : (F.raise a)ᴴ *ᵥ F.f a = cv F.u := by
  have hz := (F.root _ ha).adj.move (F.eigen _ ha)
  rw [neg_add_cancel] at hz
  rw [F.toPole.line_zero hz]
  have he := Torus.dual (F.raise a) (cv F.u) (F.f a)
  rw [F.send a ha,F.norm a ha,cv_star] at he
  rw [← he,one_smul]

theorem opposite (ha : a ∈ T.W) : F.raise a *ᵥ F.f (-a) = -cv F.u := by
  have he := congrArg star (F.adjoint ha)
  rw [star_mulVec,conjTranspose_conjTranspose,← Matrix.mulVec_transpose,
    cskew h (F.root a ha).1,Matrix.neg_mulVec,cv_star] at he
  rw [F.dual a ha,← he,neg_neg]

theorem vanish (hx : T.Root a X) (hv : T.Vec b v) (hne : a + b ≠ 0)
    (hn : a + b ∉ T.W) : X *ᵥ v = 0 :=
  by_contra fun h' => hn ⟨hne,_,h',hx.move hv⟩

theorem trace_raise (ha : a ∈ T.W) :
    (F.raise a * (F.raise a)ᴴ).trace * (⟪a,a⟫ : ℂ) = 1 := by
  have he := (F.root a ha).action (F.eigen a ha)
  have hz : a+a ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) ha.1
  have hn := vanish (F.root a ha) (F.eigen a ha) hz
    (fun hh => no_double (F.toPole.roots ha) (F.toPole.roots hh))
  rw [F.adjoint ha,F.send a ha,hn,Matrix.mulVec_zero,sub_zero] at he
  exact smul_left_injective ℂ (F.ne ha) (he.symm.trans (one_smul _ _).symm)

theorem action (ha : a ∈ T.W) (hv : T.Vec b v) :
    F.raise a *ᵥ (F.raise a)ᴴ *ᵥ v - (F.raise a)ᴴ *ᵥ F.raise a *ᵥ v =
    ((⟪a,b⟫ / ⟪a,a⟫ : ℝ) : ℂ) • v := by
  rw [(F.root a ha).action hv,Complex.ofReal_div]
  congr 1
  rw [eq_div_iff (by exact_mod_cast (real_inner_self_pos.mpr ha.1).ne'),mul_right_comm,
    F.trace_raise ha,one_mul]

def raising : Raising n T.W T.R where
  X a := (F.raise a).toEuclideanLin
  adj a := (F.raise a)ᴴ.toEuclideanLin
  unit a := WithLp.toLp 2 (F.f a)
  norm := by
    intro a ha
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (F.f a))
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,F.norm a ha] at h1
    have he : (1 : ℝ) = ‖WithLp.toLp 2 (F.f a)‖^2 := by
      apply Complex.ofReal_injective; push_cast; exact h1
    nlinarith [norm_nonneg (WithLp.toLp 2 (F.f a))]
  dual := by
    intro a _ x y
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  pole := by
    intro a ha b hb
    apply WithLp.ofLp_injective 2
    change F.raise a *ᵥ F.raise b *ᵥ F.f (-b) = -F.f a
    rw [F.opposite hb,Matrix.mulVec_neg,F.send a ha]
  shift := by
    intro a ha b hb hn hh
    have hc : F.raise a * F.raise b - F.raise b * F.raise a = 0 :=
      by_contra fun he => hh ⟨hn,_,he,(F.root _ ha).comm (F.root _ hb)⟩
    apply LinearMap.ext
    intro v
    apply WithLp.ofLp_injective 2
    change F.raise a *ᵥ F.raise b *ᵥ v.ofLp = F.raise b *ᵥ F.raise a *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,sub_eq_zero.mp hc]
  absent := by
    intro a ha b hb hn hh
    constructor
    · exact WithLp.ofLp_injective 2 (vanish (F.root _ ha) (F.eigen _ hb) hn hh)
    · apply WithLp.ofLp_injective 2
      exact vanish (F.root _ ha).adj (F.eigen _ (negative hb))
        (by rwa [← neg_add,neg_ne_zero])
        (fun ht => hh (by rw [← neg_add] at ht; simpa using negative ht))
  diagonal := by
    intro a ha b hb
    exact WithLp.ofLp_injective 2 (F.action ha (F.eigen b hb))

include F in
theorem data : Data T.W T.R := dataOfRaising (basic F.toPole) F.raising

end Frame

end
end Theory.SphereCartan.Torus
