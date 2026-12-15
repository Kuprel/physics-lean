import FromAxioms.G2Form
import FromAxioms.TwoQubitGroup
import FromAxioms.Universal

/-!
# The exceptional action on the six-sphere

An orthogonal map fixing the pole and preserving the three-form preserves
the complex inner product on the equator. The real part of the complex
volume then fixes its determinant. This identifies the entire pole group.
A signed permutation and special unitary motions give transitivity.
-/

namespace FromAxioms.Exceptional
open Matrix ThreeDimensions Turns Set G2Form
noncomputable section
local notation "V" => Coord 6 → ℝ
local notation "M" => Matrix (Coord 6) (Coord 6) ℝ
local notation "Z" => Fin 3 → ℂ
local notation "U₃" => Matrix (Fin 3) (Fin 3) ℂ

def e (j : Fin 3) : V :=
  Sum.elim (fun _ => 0) fun i => if idx i = (0, j) then 1 else 0

@[simp] theorem ze (i) : z (e i) = Pi.single i 1 := by
  funext j
  simp [z, pack, part, e, Pi.single_apply]
  split <;> rfl

@[simp] theorem te (i) : t (e i) = 0 := rfl

@[simp] theorem zp : z (pole 6) = 0 := by
  funext i; simp [z, pack, part, pole]; rfl

theorem pole_phi (x y : V) : phi (pole 6) x y = (star (z x) ⬝ᵥ z y).im := by
  rw [phi, zp, show t (pole 6) = 1 from rfl]
  simp [volume, Matrix.det_fin_three]

theorem coord_ext {x y : V} (ht : t x = t y) (hz : z x = z y) : x = y := by
  funext i
  rcases i with ⟨⟩ | i
  · exact ht
  obtain ⟨⟨k,j⟩,rfl⟩ := idx.symm.surjective i
  have h := congrFun hz j
  fin_cases k
  · exact congrArg Complex.re h
  · exact neg_injective (congrArg Complex.im h)


variable {A : M}

theorem t_fixed (ha : A ∈ stabilizer) (hp : A *ᵥ pole 6 = pole 6) (x : V) :
    t (A *ᵥ x) = t x := by
  have h := orthogonal_dotProduct ha.1 (pole 6) x
  rw [hp, pole_dotProduct, pole_dotProduct] at h
  exact h

theorem hermitian_fixed (ha : A ∈ stabilizer) (hp : A *ᵥ pole 6 = pole 6) (x y : V) :
    star (z (A *ᵥ x)) ⬝ᵥ z (A *ᵥ y) = star (z x) ⬝ᵥ z y := by
  apply Complex.ext
  · have h := z_inner (A *ᵥ x) (A *ᵥ y)
    rw [t_fixed ha hp, t_fixed ha hp, orthogonal_dotProduct ha.1] at h
    exact add_right_cancel (h.trans (z_inner x y).symm)
  · have h := ha.2 (pole 6) x y
    rwa [hp, pole_phi, pole_phi] at h

def columns (A : M) : U₃ := Matrix.of fun i j => z (A *ᵥ e j) i

theorem columns_unitary (ha : A ∈ stabilizer) (hp : A *ᵥ pole 6 = pole 6) :
    (columns A)ᴴ * columns A = 1 := by
  ext i j
  change star (z (A *ᵥ e i)) ⬝ᵥ z (A *ᵥ e j) = _
  rw [hermitian_fixed ha hp, ze, ze]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

theorem columns_apply (ha : A ∈ stabilizer) (hp : A *ᵥ pole 6 = pole 6) (x : V) :
    z (A *ᵥ x) = columns A *ᵥ z x := by
  have hh : (columns A)ᴴ *ᵥ z (A *ᵥ x) = z x := by
    funext i
    change star (z (A *ᵥ e i)) ⬝ᵥ z (A *ᵥ x) = _
    rw [hermitian_fixed ha hp, ze]
    simp
  conv_rhs => rw [← hh, Matrix.mulVec_mulVec, mul_eq_one_comm.mp (columns_unitary ha hp),
    Matrix.one_mulVec]


theorem columns_special (ha : A ∈ stabilizer) (hp : A *ᵥ pole 6 = pole 6) :
    columns A ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (columns_unitary ha hp), ?_⟩
  have hv : volume (z (e 0)) (z (e 1)) (z (e 2)) = 1 := by
    rw [ze, ze, ze, volume]
    have hi : Matrix.of ![Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1, Pi.single 2 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hi, Matrix.det_one]
  have h := ha.2 (e 0) (e 1) (e 2)
  simp only [phi, t_fixed ha hp, te, zero_mul, zero_add, columns_apply ha hp, volume_mul,
    hv, one_mul, Complex.one_re] at h
  have hd := congrArg Matrix.det (columns_unitary ha hp)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  have he := congrArg Complex.re hd
  simp [h] at he
  exact Complex.ext h (by simpa using he)

/-- Exactly the special unitary group fixes the chosen pole. -/
theorem stabilizer_at_pole :
    {A ∈ stabilizer | A *ᵥ pole 6 = pole 6} =
      extend '' (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set U₃) := by
  ext A
  constructor
  · rintro ⟨ha,hp⟩
    refine ⟨columns A, columns_special ha hp, Matrix.mulVec_injective (funext fun x => ?_)⟩
    exact coord_ext ((t_extend _ _).trans (t_fixed ha hp x).symm)
      ((z_extend _ _).trans (columns_apply ha hp x).symm)
  · rintro ⟨U,hU,rfl⟩
    exact ⟨extend_mem hU, aboutPole_mulVec_pole _⟩


/-- A transitive subgroup preserving the three-form in a chosen frame is
the entire stabilizer if it realizes the special unitary turns in that frame. -/
theorem full_stabilizer {𝒢 : Set M} (h : TransitiveRotations 𝒢)
    {O : M} (ho : Oᵀ * O = 1)
    (hp : ∀ g ∈ 𝒢, Oᵀ * g * O ∈ stabilizer)
    (hu : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, O * extend U * Oᵀ ∈ 𝒢) :
    𝒢 = (fun g => O * g * Oᵀ) '' stabilizer := by
  have oh := mul_eq_one_comm.mp ho
  apply Subset.antisymm
  · intro g hg
    refine ⟨_, hp g hg, ?_⟩
    simp only [← Matrix.mul_assoc, oh, Matrix.one_mul]
    rw [Matrix.mul_assoc, oh, Matrix.mul_one]
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨A,hA,ha⟩ := h.transitive (O *ᵥ pole 6) (O *ᵥ (g *ᵥ pole 6))
    (by rw [orthogonal_dotProduct ho, pole_dotProduct_pole])
    (by rw [orthogonal_dotProduct ho, orthogonal_dotProduct hg.1, pole_dotProduct_pole])
  let B := Oᵀ * A * O
  have hb : B ∈ stabilizer := hp A hA
  have he : B *ᵥ pole 6 = g *ᵥ pole 6 := by
    unfold B
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_mulVec, ho,
      Matrix.one_mulVec]
  have ht : Bᵀ * g ∈ {a ∈ stabilizer | a *ᵥ pole 6 = pole 6} :=
    ⟨mul_mem_stabilizer (transpose_mem_stabilizer hb) hg, by
      rw [← Matrix.mulVec_mulVec, ← he, Matrix.mulVec_mulVec, hb.1, Matrix.one_mulVec]⟩
  rw [stabilizer_at_pole] at ht
  obtain ⟨U,hU,heU⟩ := ht
  have hm := h.mul_mem _ hA _ (hu U hU)
  rw [heU, show A * (O * (Bᵀ * g) * Oᵀ) = O * g * Oᵀ by
    have he' : A * O = O * B := by unfold B; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      oh, Matrix.one_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he', ← Matrix.mul_assoc,
      Matrix.mul_assoc O B, mul_eq_one_comm.mp hb.1, Matrix.mul_one]] at hm
  exact hm


/-- Interchange the pole with one real coordinate. The compensating
quarter turn on two other coordinates keeps the three-form unchanged. -/
def exchange : M := Matrix.of (Sum.elim (fun _ => -Pi.single (Sum.inr 0) 1)
  ![Pi.single (Sum.inl ()) 1, Pi.single (Sum.inr 5) 1, Pi.single (Sum.inr 2) 1,
    Pi.single (Sum.inr 3) 1, Pi.single (Sum.inr 4) 1, -Pi.single (Sum.inr 1) 1])

theorem exchange_apply (x : V) :
    exchange *ᵥ x = Sum.elim (fun _ => -x (Sum.inr 0))
      ![t x, x (Sum.inr 5), x (Sum.inr 2), x (Sum.inr 3), x (Sum.inr 4), -x (Sum.inr 1)] := by
  funext i
  rcases i with ⟨⟩ | i
  · simp [exchange, Matrix.mulVec, dotProduct, Pi.single_apply]
  · fin_cases i <;> simp [exchange, Matrix.mulVec, dotProduct, Pi.single_apply, t]

theorem exchange_pole : exchange *ᵥ pole 6 = e 0 := by
  rw [exchange_apply]
  funext i
  rcases i with ⟨⟩ | i
  · simp [pole,e]
  · fin_cases i <;> norm_num [e,t,pole] <;> decide

theorem real_coords (x : V) :
    z x = ![⟨x (Sum.inr 0), -x (Sum.inr 3)⟩, ⟨x (Sum.inr 1), -x (Sum.inr 4)⟩,
      ⟨x (Sum.inr 2), -x (Sum.inr 5)⟩] := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
theorem exchange_mem : exchange ∈ stabilizer := by
  constructor
  · have hi (x y : V) : (exchange *ᵥ x) ⬝ᵥ (exchange *ᵥ y) = x ⬝ᵥ y := by
      simp [exchange_apply, t, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]
      ring
    ext i j
    have h := hi (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct] at h
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  · intro x y w
    simp [phi, volume, real_coords, exchange_apply, Matrix.det_fin_three,
      dotProduct, Fin.sum_univ_three, t]
    ring


theorem extend_one : extend 1 = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.one_mulVec]
  exact coord_ext (t_extend _ _) (by rw [z_extend, Matrix.one_mulVec])

theorem continuous_extend : Continuous extend := by
  apply continuous_matrix
  rintro (⟨⟩|i) (⟨⟩|j) <;> simp [extend, aboutPole, realify] <;> fun_prop

open scoped Matrix.Norms.L2Operator in
theorem joined_extend {U : U₃} (hu : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    JoinedIn stabilizer 1 (extend U) := by
  obtain ⟨hu,hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hu
  obtain ⟨X,hX,ht,rfl⟩ := TwoQubitGroup.exists_log_of_special_unitary
    (Matrix.mem_unitaryGroup_iff'.mp hu) hd
  let f (r : ℝ) := extend (NormedSpace.exp (r • X))
  have h0 : f 0 = 1 := by simp [f, extend_one]
  have h1 : f 1 = extend (NormedSpace.exp X) := by simp [f]
  rw [← h1]
  apply joinedIn_of_line _ h0
  · intro r
    have h := TwoQubitGroup.exp_special_unitary
      (X := r • X) (by simp [hX]) (by simp [ht])
    exact extend_mem (Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Matrix.mem_unitaryGroup_iff'.mpr h.1, h.2⟩)
  · let : NormedAlgebra ℚ U₃ := NormedAlgebra.restrictScalars ℚ ℂ U₃
    exact continuous_extend.comp (by fun_prop : Continuous fun r : ℝ => NormedSpace.exp (r • X))

theorem move_first (x : Z) (hx : star x ⬝ᵥ x = 1) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, U *ᵥ Pi.single 0 1 = x := by
  have h0 : star (Pi.single (0 : Fin 3) (1 : ℂ)) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  obtain ⟨W, -, -, -, hW, hw⟩ := Universal.continuous_reversible_path _ _ h0 hx
  let B := W 1
  have hb : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.mp (hW 1)
  have hd := congrArg Matrix.det hb
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  let D : U₃ := diagonal ![1,star B.det,1]
  have hd' : Dᴴ * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three]
    exact mul_comm _ _ |>.trans hd
  refine ⟨B * D, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩, ?_⟩
  · change (B * D)ᴴ * (B * D) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hb,
      Matrix.one_mul, hd']
  · rw [Matrix.det_mul, mul_comm]
    simpa [D, Matrix.det_diagonal, Fin.prod_univ_three] using hd
  · rw [← Matrix.mulVec_mulVec, diagonal_mulVec_single]
    simpa [B] using hw


abbrev reached (A : M) := JoinedIn stabilizer 1 A

theorem compose {A B : M} (ha : reached A) (hb : reached B) : reached (A * B) :=
  joinedIn_mul (fun _ h _ k => mul_mem_stabilizer h k) ha hb

theorem reverse {A : M} (ha : reached A) : reached Aᵀ :=
  joinedIn_transpose (fun _ h => transpose_mem_stabilizer h) ha

theorem norm_z (x : V) (hx : x ⬝ᵥ x = 1) (ht : t x = 0) :
    star (z x) ⬝ᵥ z x = 1 := by
  apply Complex.ext
  · simpa [ht, hx] using z_inner x x
  · simp [dotProduct, Complex.im_sum, mul_comm]

theorem equator {x : V} (hx : x ⬝ᵥ x = 1) (ht : t x = 0) :
    ∃ A : M, reached A ∧ A *ᵥ e 0 = x := by
  obtain ⟨U,hU,he⟩ := move_first _ (norm_z x hx ht)
  refine ⟨_, joined_extend hU, coord_ext ?_ ?_⟩
  · rw [t_extend, te, ht]
  · rw [z_extend, ze, he]

theorem perpendicular (x : V) :
    ∃ y : V, y ⬝ᵥ y = 1 ∧ t y = 0 ∧ y ⬝ᵥ x = 0 := by
  let a := x (Sum.inr 0)
  let b := x (Sum.inr 1)
  let r := Real.sqrt (a^2 + b^2)
  have h : r ^ 2 = a^2 + b^2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · have ha : a = 0 := by nlinarith
    refine ⟨Pi.single (Sum.inr 0) 1, by simp, ?_, ?_⟩
    · simp [t]
    · simpa using ha
  let y : V := (b/r) • Pi.single (Sum.inr 0) 1 - (a/r) • Pi.single (Sum.inr 1) 1
  refine ⟨y, ?_, ?_, ?_⟩
  · simp [y]
    field_simp
    nlinarith
  · simp [t,y]
  · simp [y, sub_dotProduct, smul_dotProduct]
    change b / r * a - a / r * b = 0
    ring

theorem reach_pole {x : V} (hx : x ⬝ᵥ x = 1) :
    ∃ A : M, reached A ∧ A *ᵥ pole 6 = x := by
  obtain ⟨y,hy,ht,hp⟩ := perpendicular x
  obtain ⟨B,hB,he⟩ := equator hy ht
  let C := B * exchange
  have hc : C ∈ stabilizer := mul_mem_stabilizer hB.target_mem exchange_mem
  have hC : C *ᵥ pole 6 = y := by rw [show C = _ from rfl, ← Matrix.mulVec_mulVec,
    exchange_pole, he]
  have hq (v : V) (hv : v ⬝ᵥ v = 1) (hw : y ⬝ᵥ v = 0) :
      ∃ A : M, reached A ∧ A *ᵥ e 0 = Cᵀ *ᵥ v := by
    apply equator
    · rw [orthogonal_dotProduct (transpose_mem_stabilizer hc).1, hv]
    · change (Cᵀ *ᵥ v) (Sum.inl ()) = _
      rw [← pole_dotProduct (Cᵀ *ᵥ v), dotProduct_mulVec_swap, Matrix.transpose_transpose, hC,
        dotProduct_comm, hw]
  obtain ⟨D,hD,hd⟩ := hq _ pole_dotProduct_pole (by rw [dotProduct_pole]; exact ht)
  obtain ⟨F,hF,hf⟩ := hq x hx hp
  have hj := (compose hF (reverse hD)).map (f := fun R => C * R * Cᵀ) (by fun_prop)
  rw [Matrix.mul_one, mul_eq_one_comm.mp hc.1] at hj
  refine ⟨C * (F * Dᵀ) * Cᵀ, hj.mono ?_, ?_⟩
  · rintro _ ⟨R,hR,rfl⟩
    exact mul_mem_stabilizer (mul_mem_stabilizer hc hR) (transpose_mem_stabilizer hc)
  · rw [← Matrix.mulVec_mulVec, ← hd, ← Matrix.mulVec_mulVec _ C,
      ← Matrix.mulVec_mulVec _ F, Matrix.mulVec_mulVec _ Dᵀ, hD.target_mem.1,
      Matrix.one_mulVec, hf, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp hc.1, Matrix.one_mulVec]


theorem path_transitive (x y : V) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∃ A ∈ stabilizer, JoinedIn stabilizer 1 A ∧ A *ᵥ x = y := by
  obtain ⟨B,hB,rfl⟩ := reach_pole hx
  obtain ⟨C,hC,hc⟩ := reach_pole hy
  have h := compose hC (reverse hB)
  exact ⟨_, h.target_mem, h, by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Bᵀ, hB.target_mem.1,
      Matrix.one_mulVec, hc]⟩

theorem path_to_every_element (h : A ∈ stabilizer) : reached A := by
  obtain ⟨B, hB, he⟩ := reach_pole (x := A *ᵥ pole 6)
    (by rw [orthogonal_dotProduct h.1, pole_dotProduct_pole])
  have hh : Bᵀ * A ∈ {a ∈ stabilizer | a *ᵥ pole 6 = pole 6} :=
    ⟨mul_mem_stabilizer (transpose_mem_stabilizer hB.target_mem) h, by
      rw [← Matrix.mulVec_mulVec, ← he, Matrix.mulVec_mulVec, hB.target_mem.1,
        Matrix.one_mulVec]⟩
  rw [stabilizer_at_pole] at hh
  obtain ⟨U,hU,hu⟩ := hh
  have hm := compose hB (joined_extend hU)
  rwa [hu, ← Matrix.mul_assoc, mul_eq_one_comm.mp hB.target_mem.1, Matrix.one_mul] at hm

/-- The exceptional group really is a proper closed connected transitive
subgroup of the rotations in seven real dimensions. -/
theorem exceptional_example : TransitiveRotations stabilizer ∧
    stabilizer ≠ (Matrix.specialOrthogonalGroup (Coord 6) ℝ : Set M) := by
  have hb : BitGroup stabilizer :=
    ⟨one_mem_stabilizer, fun _ h _ k => mul_mem_stabilizer h k,
      fun _ h => transpose_mem_stabilizer h, fun _ h => h.1, closed_stabilizer, path_transitive⟩
  have he : closure (pathComponentIn stabilizer 1) = stabilizer :=
    Subset.antisymm hb.core.2 fun _ h => subset_closure (path_to_every_element h)
  exact ⟨he ▸ hb.core.1, stabilizer_ne_rotations⟩

end
end FromAxioms.Exceptional
