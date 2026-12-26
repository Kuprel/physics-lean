import math.QuarticLattice

/-!
# Site reflection on the square torus

Reflect the first (Euclidean time) coordinate. For an even number of
time slices both fixed rows lie on lattice sites. No nearest-neighbor
bond joins the two open halves.
-/
namespace Theory.TorusReflection
open QuarticLattice Matrix
noncomputable section

variable {n : ℕ}

def flip (n : ℕ) : Equiv.Perm (Site n) where
  toFun i := (-i.1,i.2)
  invFun i := (-i.1,i.2)
  left_inv i := by simp
  right_inv i := by simp

@[simp] theorem twice (i : Site n) : flip n (flip n i) = i := by simp [flip]

abbrev Half (n : ℕ) := {i : Site n // i.1.val < (-i.1).val}
abbrev Wall (n : ℕ) := {i : Site n // flip n i = i}

def other (i : Half n) := flip n i.val

theorem distinct (i j : Half n) : i.val ≠ other j := by
  intro e
  have p := i.property
  rw [e] at p
  simp [other,flip] at p
  exact (not_lt_of_ge (le_of_lt p)) (show j.val.1 < -j.val.1 from j.property)

theorem apart (i : Half n) (j : Wall n) : i.val ≠ j.val := by
  intro e
  have p := i.property
  rw [e,show -j.val.1 = j.val.1 from congrArg Prod.fst j.property] at p
  exact lt_irrefl _ p

private theorem select (p : Site n → Prop) [DecidablePred p] (f : Site n → ℝ) :
    (∑ i : Subtype p, f i.val) = ∑ i, if p i then f i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem partition (f : Site n → ℝ) :
    (∑ i, f i) = (∑ i : Half n, f i.val) + (∑ i : Half n, f (other i)) +
      ∑ i : Wall n, f i.val := by
  rw [select,show (∑ i : Half n, f (other i)) =
      ∑ i, if (-(i.1 : Axis n)).val < i.1.val then f i else 0 by
        unfold other
        rw [select _ (fun i => f (flip n i)),← Equiv.sum_comp (flip n)
          (fun i => if (-i.1).val < i.1.val then f i else 0)]
        simp [flip],select (fun i => flip n i = i),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : flip n i = i ↔ (-i.1).val = i.1.val :=
    ⟨fun h => congrArg Fin.val (congrArg Prod.fst h),fun h => Prod.ext (Fin.ext h) rfl⟩
  simp only [e]
  split_ifs <;> first | ring1 | omega

def reflectBond (e : Site n × Fin 2) : Site n × Fin 2 :=
  if e.2 = 0 then (flip n (neighbor e.1 e.2),e.2) else (flip n e.1,e.2)

def bonds (n : ℕ) : Equiv.Perm (Site n × Fin 2) :=
  have invol : Function.Involutive (@reflectBond n) := by
    rintro ⟨i,d⟩
    by_cases hd : d = 0
    · simp [reflectBond,hd,neighbor,flip]
    · simp [reflectBond,hd,flip]
  ⟨reflectBond,reflectBond,invol,invol⟩

theorem isometry (m : ℝ) (i j : Site n) :
    precision n m (flip n i) (flip n j) = precision n m i j := by
  have a (e : Site n × Fin 2) (k : Site n) :
      gradient n (bonds n e) (flip n k) =
        if e.2 = 0 then -gradient n e k else gradient n e k := by
    have y : bonds n e = reflectBond e := rfl
    rw [y]
    by_cases he : e.2 = 0
    · have h : neighbor (flip n (neighbor e.1 e.2)) e.2 = flip n e.1 := by
        simp [neighbor,he,flip]
      simp only [QuarticLattice.gradient,Matrix.of_apply,reflectBond,ite_eq_left he,h,Equiv.apply_eq_iff_eq]
      ring
    · have h : neighbor (flip n e.1) e.2 = flip n (neighbor e.1 e.2) := by
        simp [neighbor,he,flip]
      simp only [QuarticLattice.gradient,Matrix.of_apply,reflectBond,ite_eq_right he,h,Equiv.apply_eq_iff_eq]
  simp only [precision,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,
    Matrix.mul_apply,conjTranspose_apply,star_trivial]
  congr 1
  rw [← Equiv.sum_comp (bonds n) (fun e => gradient n e (flip n i) * gradient n e (flip n j))]
  apply Finset.sum_congr rfl
  intro e _
  rw [a,a]
  split <;> ring

private theorem arithmetic {N : ℕ} [NeZero N] (h : Even N) (x y : Fin N)
    (hx : x.val < (-x).val) (hy : y.val < (-y).val) : x+1 ≠ -y := by
  obtain ⟨k,hk⟩ := h
  have a : 0 < N := NeZero.pos _
  have x0 : x ≠ 0 := by intro e; simp [e] at hx
  have y0 : y ≠ 0 := by intro e; simp [e] at hy
  rw [Fin.val_neg,ite_eq_right x0] at hx
  rw [Fin.val_neg,ite_eq_right y0] at hy
  intro e
  have p := congrArg Fin.val e
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < N by omega),
    Nat.mod_eq_of_lt (show x.val + 1 < N by omega),Fin.val_neg,ite_eq_right y0] at p
  omega

theorem no_bond (h : Even ((n+1)*(n+1))) (i j : Half n) (d : Fin 2) :
    neighbor i.val d ≠ other j ∧ neighbor (other j) d ≠ i.val := by
  have y : i.val.1 ≠ -j.val.1 := by
    intro eq
    have p := i.property
    rw [eq,neg_neg] at p
    exact (not_lt_of_ge p.le) j.property
  have a := arithmetic h i.val.1 j.val.1 i.property j.property
  constructor
  · intro he
    have p := congrArg Prod.fst he
    by_cases hd : d = 0
    · exact a (by simpa [neighbor,other,flip,hd] using p)
    · exact y (by simpa [neighbor,other,flip,hd] using p)
  · intro he
    have p := congrArg Prod.fst he.symm
    by_cases hd : d = 0
    · have v : i.val.1 = -j.val.1 + 1 := by simpa [neighbor,other,flip,hd] using p
      have u := congrArg Fin.val v
      have x0 : i.val.1 ≠ 0 := by
        intro e
        have h' := i.property
        simp [e] at h'
      have hi := i.property
      have hj := j.property
      have y0 : j.val.1 ≠ 0 := by intro e; simp [e] at hj
      rw [Fin.val_neg,ite_eq_right x0] at hi
      rw [Fin.val_neg,ite_eq_right y0] at hj
      rw [Fin.val_add,Fin.val_neg,ite_eq_right y0,Fin.val_one'] at u
      let N := (n+1)*(n+1)
      have hx : i.val.1.val ≠ 0 := fun e => x0 (Fin.ext e)
      have hy : j.val.1.val ≠ 0 := fun e => y0 (Fin.ext e)
      rw [Nat.mod_eq_of_lt (show 1 < N by unfold N; omega)] at u
      rcases (show j.val.1.val = 1 ∨ 1 < j.val.1.val by omega) with e | e
      · rw [e,Nat.sub_add_cancel (by omega),Nat.mod_self] at u
        contradiction
      · rw [Nat.mod_eq_of_lt (by omega)] at u
        omega
    · exact y (by simpa [neighbor,other,flip,hd] using p)

theorem separated (m : ℝ) (h : Even ((n+1)*(n+1))) (i j : Half n) :
    precision n m i.val (other j) = 0 := by
  simp only [precision,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_right (distinct i j),
    smul_zero,zero_add,Matrix.mul_apply,conjTranspose_apply,star_trivial]
  apply Finset.sum_eq_zero
  rintro ⟨v,d⟩ _
  have a := no_bond h i j d
  simp only [QuarticLattice.gradient,Matrix.of_apply]
  have q := distinct i j
  split_ifs <;> norm_num <;> grind

theorem mirror {m : ℝ} (hm : 0 < m) (i j : Site n) :
    (precision n m)⁻¹ (flip n i) (flip n j) = (precision n m)⁻¹ i j := by
  let A := precision n m
  have e : A.submatrix (flip n) (flip n) = A := by ext; exact isometry _ _ _
  have a : A⁻¹ = A⁻¹.submatrix (flip n) (flip n) := by
    apply Matrix.inv_eq_right_inv
    conv_lhs => lhs; rw [← e]
    rw [submatrix_mul_equiv,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (positive n hm).det_pos.ne'),submatrix_one_equiv]
  exact congrArg (fun M : Matrix (Site n) (Site n) ℝ => M i j) a.symm

end
end Theory.TorusReflection
