import FromAxioms.SpinLittle

/-!
# All massive spin spaces from symmetric powers

Index the tensor product of n spinors by binary strings. The symmetric
subspace consists of vectors whose coefficients depend only on the
number of ones. Keeping the induced Euclidean norm includes the correct
multiplicities without inserting binomial factors by hand.
-/

namespace FromAxioms.SpinPower
open SpinFrame SpinLittle Matrix
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev Tensor (n : ℕ) := EuclideanSpace ℂ (Bits n)

variable {n : ℕ}

def weight (x : Bits n) : Fin (n+1) :=
  ⟨Fintype.card {i // x i = 1},Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem onto (n : ℕ) : Function.Surjective (@weight n) := by
  intro k
  have h : k.val ≤ (Finset.univ : Finset (Fin n)).card := by simpa using k.isLt
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq h
  refine ⟨fun i => if i ∈ s then 1 else 0, Fin.ext ?_⟩
  simp [weight,Fintype.card_subtype,hs]

theorem perm_weight (x : Bits n) (e : Equiv.Perm (Fin n)) :
    weight (x ∘ e) = weight x := by
  apply Fin.ext
  simp only [weight,Fintype.card_subtype,Finset.card_filter,Function.comp_apply]
  exact Equiv.sum_comp e (fun i => if x i = 1 then 1 else 0)

theorem same_weight {x y : Bits n} (h : weight x = weight y) :
    ∃ e : Equiv.Perm (Fin n), x = y ∘ e := by
  let f : {i // x i = 1} ≃ {i // y i = 1} := Fintype.equivOfCardEq (congrArg Fin.val h)
  refine ⟨f.extendSubtype,funext fun i => ?_⟩
  by_cases hi : x i = 1
  · exact hi.trans (f.extendSubtype_mem i hi).symm
  · have hj : y (f.extendSubtype i) ≠ 1 := f.extendSubtype_not_mem i hi
    simp only [Function.comp_apply]
    omega

def space (n : ℕ) : Submodule ℂ (Tensor n) where
  carrier := {v | ∀ x y, weight x = weight y → v x = v y}
  zero_mem' _ _ _ := rfl
  add_mem' := by
    intro v w hv hw x y h
    exact congrArg₂ (· + ·) (hv x y h) (hw x y h)
  smul_mem' := by
    intro c v hv x y h
    exact congrArg (c * ·) (hv x y h)

def coefficients (n : ℕ) : (Fin (n+1) → ℂ) ≃ₗ[ℂ] space n where
  toFun u := ⟨WithLp.toLp 2 (u ∘ weight),fun _ _ h => congrArg u h⟩
  invFun v k := v.1 ((onto n k).choose)
  left_inv u := funext fun k => congrArg u (onto n k).choose_spec
  right_inv v := Subtype.ext (by
    ext x
    exact v.2 _ x (onto n (weight x)).choose_spec)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem states (n : ℕ) : Module.finrank ℂ (space n) = n+1 := by
  rw [← (coefficients n).finrank_eq,Module.finrank_pi,Fintype.card_fin]

/-- The n-fold tensor action, before restriction to the symmetric subspace. -/
def power (n : ℕ) (A : Mat) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

theorem power_one (n : ℕ) : power n 1 = 1 := by
  ext x y
  simp only [power,Matrix.of_apply,Matrix.one_apply,Fintype.prod_ite_zero,Finset.prod_const_one,
    funext_iff]

theorem power_mul (n : ℕ) (A B : Mat) : power n (A*B) = power n A * power n B := by
  ext x y
  simp only [power,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem power_star (n : ℕ) (A : Mat) : power n Aᴴ = (power n A)ᴴ := by
  ext x y
  simp [power]

theorem unitary (n : ℕ) {A : Mat} (h : A ∈ SU) :
    (power n A)ᴴ * power n A = 1 := by
  have u := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp h).1
  rw [Matrix.star_eq_conjTranspose] at u
  rw [← power_star,← power_mul,u,power_one]

theorem isometry (n : ℕ) {A : Mat} (h : A ∈ SU) (v : Tensor n) :
    ‖Matrix.toLpLin 2 2 (power n A) v‖ = ‖v‖ := by
  have inner_eq : inner ℂ (Matrix.toLpLin 2 2 (power n A) v)
      (Matrix.toLpLin 2 2 (power n A) v) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.star_mulVec,dotProduct_comm,
      ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,unitary n h,one_mulVec,dotProduct_comm]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_eq,← norm_eq_sqrt_re_inner]

theorem symmetric (A : Mat) (v : Tensor n) (hv : v ∈ space n) :
    Matrix.toLpLin 2 2 (power n A) v ∈ space n := by
  intro x y h
  obtain ⟨e,rfl⟩ := same_weight h
  change (∑ z, power n A (y ∘ e) z * v z) = ∑ z, power n A y z * v z
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))) _ _ ?_
  intro z
  change power n A y z * v z = power n A (y ∘ e) (z ∘ e) * v (z ∘ e)
  rw [hv _ _ (perm_weight z e)]
  exact congrArg (· * v z) (Equiv.prod_comp e (fun i => A (y i) (z i))).symm

def act (n : ℕ) (A : Mat) : Module.End ℂ (space n) :=
  (Matrix.toLpLin 2 2 (power n A)).restrict (symmetric A)

theorem act_apply (A : Mat) (v : space n) (x : Bits n) :
    (act n A v).1 x = ∑ y, power n A x y * v.1 y := rfl

theorem act_one (n : ℕ) : act n 1 = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change Matrix.toLpLin 2 2 (power n 1) v.1 = v.1
  rw [Matrix.toLpLin_apply,power_one,one_mulVec,WithLp.toLp_ofLp]

theorem act_mul (n : ℕ) (A B : Mat) : act n (A*B) = act n A * act n B := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change Matrix.toLpLin 2 2 (power n (A*B)) v.1 =
    Matrix.toLpLin 2 2 (power n A) (Matrix.toLpLin 2 2 (power n B) v.1)
  simp only [Matrix.toLpLin_apply,Matrix.mulVec_mulVec,power_mul]

variable {m : ℝ} (hm : 0 < m)

def spin (n : ℕ) : Massive hm →* Module.End ℂ (space n) where
  toFun h := act n (mat h.1)
  map_one' := act_one n
  map_mul' g h := act_mul n (mat g.1) (mat h.1)

theorem norm_spin (n : ℕ) (h : Massive hm) (v : space n) : ‖spin hm n h v‖ = ‖v‖ :=
  isometry n ((mem_massive hm h.1).mp h.2) v.1

end
end FromAxioms.SpinPower
