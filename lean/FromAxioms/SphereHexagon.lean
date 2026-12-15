import FromAxioms.SphereSpectrum

/-!
# The seven weight lines determine all raising matrices and their brackets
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

open scoped ComplexOrder

open SphereWeights SphereFrame

/-- Three alternating vertices of the hexagon. Indices are taken modulo three. -/
structure Triangle (T : Torus h r) where
  w : Fin 3 → EuclideanSpace ℝ (Fin r)
  mem : ∀ i, w i ∈ T.W
  sum : w 0 + w 1 + w 2 = 0
  cover : ∀ a ∈ T.W, ∃ i, a = w i ∨ a = -w i

theorem triangle (hh : Hexagon T.W) : Nonempty (Triangle T) := by
  obtain ⟨a,ha,b,hb,_,he⟩ := hh
  refine ⟨![a,-b,b-a],?_,by simp; abel,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact negative hb
    · rw [he]; simp
  · intro x hx
    rw [he] at hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,.inl rfl⟩
    · exact ⟨0,.inr rfl⟩
    · exact ⟨1,.inr (neg_neg _).symm⟩
    · exact ⟨1,.inl rfl⟩
    · exact ⟨2,.inr (neg_sub _ _).symm⟩
    · exact ⟨2,.inl rfl⟩

namespace Triangle
variable (D : Triangle T) (F : Frame T)

theorem cyclic (i : Fin 3) : D.w i + D.w (i+1) = -D.w (i+2) := by
  have hh := D.sum
  fin_cases i
  · exact eq_neg_of_add_eq_zero_left hh
  · change D.w 1 + D.w 2 = -D.w 0
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm,← add_assoc,hh]
  · change D.w 2 + D.w 0 = -D.w 1
    apply eq_neg_of_add_eq_zero_left
    rw [add_assoc,add_comm,hh]

theorem cycle (i j : Fin 3) (hn : i ≠ j) : ∃ k, D.w i + D.w j = -D.w k := by
  rcases (show j = i+1 ∨ i = j+1 by revert hn; decide +revert) with he | he
  · exact ⟨_,he.symm ▸ D.cyclic i⟩
  · subst i; rw [add_comm]; exact ⟨_,D.cyclic j⟩

theorem distinct (i j : Fin 3) (hne : i ≠ j) (U : Pole T) : D.w i ≠ D.w j := by
  obtain ⟨k,hk⟩ := D.cycle i j hne
  intro he
  apply no_double (U.roots (D.mem j))
  rw [he] at hk
  rw [hk]
  exact U.roots (negative (D.mem k))

theorem apart (i j : Fin 3) : D.w i ≠ -D.w j := by
  intro he
  have hz : D.w i + D.w j = 0 := by rw [he,neg_add_cancel]
  by_cases hh : i = j
  · subst j
    rw [← two_smul ℝ] at hz
    exact smul_ne_zero (by norm_num) (D.mem i).1 hz
  obtain ⟨k,hk⟩ := D.cycle i j hh
  rw [hk] at hz
  exact (D.mem k).1 (neg_eq_zero.mp hz)

include F in
theorem difference (i j : Fin 3) (hn : i ≠ j) : D.w i - D.w j ∉ T.W := by
  intro hm
  obtain ⟨k,hk⟩ := D.cycle i j hn
  have he := same_length F.data (D.mem i) (D.mem j)
  have hs := same_length F.data (D.mem i) (negative (D.mem k))
  have ht := same_length F.data (D.mem i) hm
  rw [← hk,inner_add_left,inner_add_right,inner_add_right] at hs
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at ht
  linarith [pos F.data (D.mem i)]

def coeff (i : Fin 3) : ℂ :=
  F.f (D.w (i+2)) ⬝ᵥ F.raise (D.w i) *ᵥ F.f (D.w (i+1))

theorem next (i : Fin 3) : F.raise (D.w i) *ᵥ F.f (D.w (i+1)) =
    D.coeff F i • star (F.f (D.w (i+2))) := by
  have hv := (F.root _ (D.mem i)).move (F.eigen _ (D.mem (i+1)))
  rw [D.cyclic] at hv
  obtain ⟨c,hc⟩ := F.span_vec hv
  rw [F.dual _ (D.mem _)] at hc
  rw [coeff,hc,dotProduct_smul,dotProduct_comm,F.norm _ (D.mem _),smul_eq_mul,mul_one]

theorem prev (i : Fin 3) : F.raise (D.w i) *ᵥ F.f (D.w (i+2)) =
    -(D.coeff F i) • star (F.f (D.w (i+1))) := by
  have hv := (F.root _ (D.mem i)).move (F.eigen _ (D.mem (i+2)))
  have he : D.w i + D.w (i+2) = -D.w (i+1) := by
    rw [← neg_eq_iff_eq_neg,neg_add, ← D.cyclic,neg_add_cancel_left]
  rw [he] at hv
  obtain ⟨c,hc⟩ := F.span_vec hv
  rw [F.dual _ (D.mem _)] at hc
  have hh : D.coeff F i = -c := by
    rw [coeff,dotProduct_mulVec,← Matrix.mulVec_transpose,cskew h (F.root _ (D.mem i)).1,
      Matrix.neg_mulVec,hc,neg_dotProduct,smul_dotProduct,F.norm _ (D.mem _),
      smul_eq_mul,mul_one]
  rw [hh,neg_neg,hc]

theorem zero (i : Fin 3) : F.raise (D.w i) *ᵥ F.f (D.w i) = 0 := by
  have ha := D.mem i
  apply Frame.vanish (F.root _ ha) (F.eigen _ ha)
  · rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) ha.1
  exact fun hh => F.data.reduced ha (F.data.root hh)

theorem kill (i j : Fin 3) (hn : i ≠ j) :
    F.raise (D.w i) *ᵥ star (F.f (D.w j)) = 0 := by
  apply Frame.vanish (F.root _ (D.mem i)) (F.eigen _ (D.mem j)).conjugate
  · rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr (D.distinct i j hn F.toPole)
  rw [← sub_eq_add_neg]
  exact D.difference F i j hn

theorem choose_phase (c : ℂ) :
    ∃ z : ℂ, conj z * z = 1 ∧ (z*c).im = 0 ∧ 0 ≤ (z*c).re := by
  by_cases h0 : c = 0
  · exact ⟨1,by simp [h0]⟩
  let z := conj c / ↑‖c‖
  have hc : (↑‖c‖ : ℂ) ≠ 0 := by simp [h0]
  have he : z*c = ↑‖c‖ := by
    unfold z
    rw [div_mul_eq_mul_div,div_eq_iff hc,mul_comm (conj c),
      Complex.mul_conj,Complex.normSq_eq_norm_sq, Complex.ofReal_pow,pow_two]
  refine ⟨z,?_,by rw [he]; simp,by rw [he]; simp⟩
  unfold z
  rw [map_div₀,Complex.conj_ofReal,starRingEnd_self_apply,div_mul_div_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two,
    div_self (mul_ne_zero hc hc)]

include F in
/-- Change the phase of one vector and its conjugate to make the first
coefficient real and nonnegative. -/
theorem phase : ∃ F' : Frame T, (D.coeff F' 0).im = 0 ∧ 0 ≤ (D.coeff F' 0).re := by
  classical
  obtain ⟨z,hz,hp⟩ := choose_phase (D.coeff F 0)
  let d := fun a => if a = D.w 0 then z else if a = -D.w 0 then conj z else 1
  have hd (a) : d (-a) = conj (d a) := by
    by_cases hh : a = D.w 0
    · subst a; simp [d,Ne.symm (D.apart 0 0)]
    by_cases hi : a = -D.w 0
    · subst a; simp [d,hh]
    simp [d,hh,hi,neg_eq_iff_eq_neg]
  have hn (a) : conj (d a) * d a = 1 := by
    unfold d
    split_ifs
    · exact hz
    · rw [starRingEnd_self_apply,mul_comm,hz]
    · simp
  let B : Frame T :=
    { toPole := F.toPole
      f := fun a => d a • F.f a
      raise := fun a => d a • F.raise a
      zero := by simp [d,(D.mem 0).1.symm,(neg_ne_zero.mpr (D.mem 0).1).symm,F.zero]
      norm := by
        intro a ha
        rw [star_smul,smul_dotProduct,dotProduct_smul,F.norm a ha,smul_smul,Complex.star_def,
          hn,one_smul]
      dual := by
        intro a ha
        rw [F.dual a ha,star_smul,hd,Complex.star_def]
      eigen := fun a ha => (F.eigen a ha).smul _
      root := fun a ha => (F.root a ha).smul _
      send := fun a ha => by rw [Matrix.smul_mulVec,F.send _ ha] }
  have h0 : d (D.w 0) = z := by simp [d]
  have h1 : d (D.w 1) = 1 := by simp [d,D.distinct 1 0 (by decide) F.toPole,D.apart]
  have h2 : d (D.w 2) = 1 := by simp [d,D.distinct 2 0 (by decide) F.toPole,D.apart]
  have he : D.coeff B 0 = z * D.coeff F 0 := by
    change d (D.w 2) • F.f (D.w 2) ⬝ᵥ
      (d (D.w 0) • F.raise (D.w 0)) *ᵥ (d (D.w 1) • F.f (D.w 1)) = _
    rw [h0,h1,h2,one_smul,one_smul, Matrix.smul_mulVec,dotProduct_smul]
    rfl
  exact ⟨B,he.symm ▸ hp⟩

def weight : Fin 7 → EuclideanSpace ℝ (Fin r) :=
  ![0,D.w 0,D.w 1,D.w 2,-D.w 0,-D.w 1,-D.w 2]

@[simp] theorem weight_zero : D.weight 0 = 0 := rfl
@[simp] theorem weight_p (i) : D.weight (p i) = D.w i := by fin_cases i <;> rfl
@[simp] theorem weight_q (i) : D.weight (q i) = -D.w i := by fin_cases i <;> rfl

theorem cases7 (i : Fin 7) : i = 0 ∨ (∃ j, i = p j) ∨ (∃ j, i = q j) := by
  fin_cases i
  · exact .inl rfl
  · exact .inr (.inl ⟨0,rfl⟩)
  · exact .inr (.inl ⟨1,rfl⟩)
  · exact .inr (.inl ⟨2,rfl⟩)
  · exact .inr (.inr ⟨0,rfl⟩)
  · exact .inr (.inr ⟨1,rfl⟩)
  · exact .inr (.inr ⟨2,rfl⟩)

theorem weight_mem (i) : D.weight i ∈ insert 0 T.W := by
  rcases cases7 i with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact Or.inl rfl
  · rw [weight_p]; exact Or.inr (D.mem j)
  · rw [weight_q]; exact Or.inr (negative (D.mem j))

theorem inj (U : Pole T) : Function.Injective D.weight := by
  have hh (i j) (he : D.w i = D.w j) : i = j :=
    by_contra fun hn => D.distinct i j hn U he
  intro i j he
  rcases cases7 i with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases cases7 j with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [weight_zero,weight_p,weight_q,neg_inj] at he
  · rfl
  · exact ((D.mem j).1 he.symm).elim
  · exact ((negative (D.mem j)).1 he.symm).elim
  · exact ((D.mem i).1 he).elim
  · rw [hh _ _ he]
  · exact (D.apart _ _ he).elim
  · exact ((negative (D.mem i)).1 he).elim
  · exact (D.apart _ _ he.symm).elim
  · rw [hh _ _ he]

def basis : Matrix (Coord n) (Fin 7) ℂ := Matrix.of fun i j => F.f (D.weight j) i

@[simp] theorem base0 : (D.basis F).col 0 = cv F.u := by
  change F.f (D.weight 0) = _
  rw [weight_zero,F.zero]
@[simp] theorem baseP (i) : (D.basis F).col (p i) = F.f (D.w i) := by
  change F.f (D.weight (p i)) = _
  rw [weight_p]
@[simp] theorem baseQ (i) : (D.basis F).col (q i) = star (F.f (D.w i)) := by
  change F.f (D.weight (q i)) = _
  rw [weight_q,F.dual _ (D.mem i)]

theorem unitary : (D.basis F)ᴴ * D.basis F = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change star (F.f (D.weight i)) ⬝ᵥ F.f (D.weight j) = _
  split
  · subst j; exact F.all_norm (D.weight_mem i)
  · rename_i hn
    exact (F.all_vec (D.weight_mem i)).orthog (F.all_vec (D.weight_mem j))
      ((D.inj F.toPole).ne hn)

theorem col_single (B : Matrix (Coord n) (Fin 7) ℂ) (i j : Fin 7) (c : ℂ) (k : Fin 7) :
    (B * single i j c).col k = if k = j then c • B.col i else 0 := by
  split
  · subst k
    funext x
    simp [Matrix.col,mul_comm]
  · rename_i hn
    funext x
    exact Matrix.mul_single_apply_of_ne c i j x k hn B

theorem col_X (i : Fin 3) (j : Fin 7) :
    (D.basis F * SphereFrame.X (D.coeff F) i).col j =
      (if j = 0 then F.f (D.w i) else 0) +
      (if j = q i then -cv F.u else 0) +
      (if j = p (i+1) then D.coeff F i • star (F.f (D.w (i+2))) else 0) -
      (if j = p (i+2) then D.coeff F i • star (F.f (D.w (i+1))) else 0) := by
  have hadd (A B : Matrix (Coord n) (Fin 7) ℂ) : (A+B).col j = A.col j + B.col j := rfl
  have hsub (A B : Matrix (Coord n) (Fin 7) ℂ) : (A-B).col j = A.col j - B.col j := rfl
  simp only [SphereFrame.X,Matrix.mul_sub,Matrix.mul_add,hsub,hadd,col_single,
    base0,baseP,baseQ,one_smul,neg_one_smul]

/-- In this basis the four possible nonzero columns of each raising
operator agree with the matrices used in the uniqueness calculation. -/
theorem intertwine (i : Fin 3) :
    F.raise (D.w i) * D.basis F = D.basis F * SphereFrame.X (D.coeff F) i := by
  suffices ∀ j, F.raise (D.w i) *ᵥ (D.basis F).col j =
      (D.basis F * SphereFrame.X (D.coeff F) i).col j by
    ext x j; exact congrFun (this j) x
  have hp (j k : Fin 3) : p j = p k ↔ j = k := by decide +revert
  have hq (j k : Fin 3) : q j = q k ↔ j = k := by decide +revert
  have hpq (j k : Fin 3) : p j ≠ q k := by decide +revert
  have hqp (j k : Fin 3) : q j ≠ p k := by decide +revert
  have h0 (j : Fin 3) : p j ≠ 0 := by decide +revert
  have h1 (j : Fin 3) : q j ≠ 0 := by decide +revert
  intro j
  rw [D.col_X]
  rcases cases7 j with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp [F.send _ (D.mem i),Ne.symm (h0 _),Ne.symm (h1 _)]
  · have hi : i ≠ i+1 := by decide +revert
    have hj : i ≠ i+2 := by decide +revert
    have hk : i+1 ≠ i+2 := by decide +revert
    rcases (show j = i ∨ j = i+1 ∨ j = i+2 by decide +revert) with rfl|rfl|rfl
    · simp [D.zero F,h0,hpq,hp,hi,hj]
    · simp [D.next F,h0,hpq,hp,hk]
    · simp [D.prev F,h0,hpq,hp,hk.symm]
  · by_cases he : j = i
    · subst j
      simp [h1,hqp,← F.dual _ (D.mem _),F.opposite (D.mem i)]
    · simp [h1,hqp,hq,he,D.kill F i j (Ne.symm he)]

theorem complete (h6 : n = 6) : D.basis F * (D.basis F)ᴴ = 1 :=
  (mul_eq_one_comm_of_card_eq _ _ _ (by simp [Coord,h6])).mp (D.unitary F)

def encode : (Matrix (Coord n) (Coord n) ℂ) →ₗ[ℂ] Matrix (Fin 7) (Fin 7) ℂ where
  toFun A := (D.basis F)ᴴ * A * D.basis F
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp

theorem encode_X (i : Fin 3) :
    D.encode F (F.raise (D.w i)) = SphereFrame.X (D.coeff F) i := by
  change (D.basis F)ᴴ * F.raise (D.w i) * D.basis F = _
  rw [Matrix.mul_assoc,D.intertwine,← Matrix.mul_assoc,D.unitary,Matrix.one_mul]

theorem encode_Y (i : Fin 3) :
    D.encode F (F.raise (-D.w i)) = SphereFrame.Y (D.coeff F) i := by
  rw [SphereFrame.Y,← D.encode_X,← neg_neg (F.raise (-D.w i)),← F.adj (D.mem i), map_neg]
  change -((D.basis F)ᴴ * (F.raise (D.w i))ᴴ * D.basis F) =
    -((D.basis F)ᴴ * F.raise (D.w i) * D.basis F)ᴴ
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem encode_mul (h6 : n = 6) (A B : C) :
    D.encode F (A * B) = D.encode F A * D.encode F B := by
  change (D.basis F)ᴴ * (A * B) * D.basis F =
    (D.basis F)ᴴ * A * D.basis F * ((D.basis F)ᴴ * B * D.basis F)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D.basis F), D.complete F h6,Matrix.one_mul]

theorem encode_comm (h6 : n = 6) (A B : C) :
    D.encode F (A*B-B*A) = SphereFrame.comm (D.encode F A) (D.encode F B) := by
  rw [map_sub,D.encode_mul F h6,D.encode_mul F h6,SphereFrame.comm]

theorem entry (A : C) (i j : Fin 7) :
    D.encode F A i j = star ((D.basis F).col i) ⬝ᵥ A *ᵥ (D.basis F).col j := by
  change ((D.basis F)ᴴ * A * D.basis F) i j = _
  rw [Matrix.mul_assoc]
  rfl

theorem diagonal (h6 : n = 6) (i : Fin 3) :
    traceThree (SphereFrame.comm (SphereFrame.X (D.coeff F) i)
      (SphereFrame.Y (D.coeff F) i)) = 0 := by
  let A := F.raise (D.w i)
  have he (j : Fin 3) :
      D.encode F (A * Aᴴ - Aᴴ * A) (p j) (p j) =
        (A * Aᴴ).trace * ↑⟪D.w i,D.w j⟫ := by
    rw [D.entry,baseP,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      (F.root _ (D.mem i)).action (F.eigen _ (D.mem j)),dotProduct_smul,F.norm _ (D.mem _),
      smul_eq_mul,mul_one]
  rw [SphereFrame.Y,← D.encode_X]
  have hm : -(D.encode F A)ᴴ = D.encode F (-Aᴴ) := by
    rw [map_neg]
    change -((D.basis F)ᴴ * A * D.basis F)ᴴ = -((D.basis F)ᴴ * Aᴴ * D.basis F)
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hm, ← D.encode_comm F h6, Matrix.mul_neg,Matrix.neg_mul,← neg_sub',map_neg]
  let B := D.encode F (A * Aᴴ - Aᴴ * A)
  change -(B (p 0) (p 0)) + -(B (p 1) (p 1)) + -(B (p 2) (p 2)) = 0
  unfold B
  rw [he,he,he,← neg_add,← neg_add,← mul_add,← mul_add,← Complex.ofReal_add,
    ← Complex.ofReal_add,← inner_add_right,← inner_add_right,D.sum,inner_zero_right]
  simp

theorem cyclic_comm (h6 : n = 6) (i : Fin 3) : ∃ c : ℂ,
    SphereFrame.comm (SphereFrame.X (D.coeff F) i) (SphereFrame.X (D.coeff F) (i+1)) =
      c • SphereFrame.Y (D.coeff F) (i+2) := by
  have hh := (F.root _ (D.mem i)).comm (F.root _ (D.mem (i+1)))
  rw [D.cyclic] at hh
  have hn := negative (D.mem (i+2))
  obtain ⟨c,hc⟩ := (F.root _ hn).line hh hn.1 (F.nonzero hn)
  exact ⟨c,by rw [← D.encode_X,← D.encode_X,← D.encode_Y,← D.encode_comm F h6,hc,map_smul]⟩

theorem injective (h6 : n = 6) : Function.Injective (D.encode F) := by
  have he (A : C) : D.basis F * D.encode F A * (D.basis F)ᴴ = A := by
    change D.basis F * ((D.basis F)ᴴ * A * D.basis F) * (D.basis F)ᴴ = A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.complete F h6, Matrix.one_mul,
      Matrix.mul_assoc,D.complete F h6,Matrix.mul_one]
  exact Function.LeftInverse.injective (g := fun B => D.basis F * B * (D.basis F)ᴴ) he

theorem envelope_eq (h6 : n = 6) :
    envelope (D.coeff F) = D.encode F '' (space h : Set C) := by
  apply Set.Subset.antisymm
  · intro B hB
    apply hB ((space h).map (D.encode F))
    · exact fun i => ⟨_,(F.root _ (D.mem i)).1,D.encode_X F i⟩
    · exact fun i => ⟨_,(F.root _ (negative (D.mem i))).1,D.encode_Y F i⟩
    · rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
      exact ⟨_,closed_comm h hA hB,D.encode_comm F h6 A B⟩
  · rintro _ ⟨A,hA,rfl⟩ L hx hy hc
    change A ∈ L.comap (D.encode F)
    refine F.generate _ ?_ ?_ hA
    · intro a ha
      obtain ⟨i,rfl|rfl⟩ := D.cover a ha
      · rw [Submodule.mem_comap,D.encode_X]; exact hx i
      · rw [Submodule.mem_comap,D.encode_Y]; exact hy i
    · intro A hA B hB
      rw [Submodule.mem_comap,D.encode_comm F h6]
      exact hc _ hA _ hB

end Triangle

end
end FromAxioms.SphereCartan.Torus
