import FromAxioms.SpinPower

/-!
# Spin projections and irreducibility for the massive little group

Rotations about z distinguish all n+1 weights. An invariant subspace
therefore contains the individual weight components of each of its
vectors. One other rotation connects each weight to the highest weight
and conversely. This proves irreducibility inside the finite spin space.
-/

namespace FromAxioms.SpinWeights
open SpinPower SpinFrame SpinLittle Matrix
open Complex (I)
noncomputable section

variable {m : ℝ} (hm : 0 < m) {n : ℕ}

def turn (t : ℝ) : Massive hm :=
  ⟨SpinLift.rot t, (mem_massive hm _).mpr <| Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (Qubit.U_unitary t),det_mat _⟩⟩

def phase (k : Fin (n+1)) (t : ℝ) : ℂ :=
  Complex.exp (((k.val:ℂ) - n/2)*t*I)

theorem separates {k l : Fin (n+1)} (h : k ≠ l) : ∃ t, phase k t ≠ phase l t := by
  let t := Real.pi / ((k.val : ℝ) - l.val)
  have ne : (k.val:ℂ) - l.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne h)
  have e : phase k t = -phase l t := by
    rw [phase,phase,← neg_one_mul,← Complex.exp_pi_mul_I,← Complex.exp_add]
    congr 1
    unfold t
    push_cast
    field_simp
    ring
  exact ⟨t,by rw [e]; exact neg_ne_self.mpr (Complex.exp_ne_zero _)⟩

theorem diagonal (t : ℝ) (x : Bits n) :
    power n (Qubit.U t) x x = phase (weight x) t := by
  have entry (i : Fin n) : Qubit.U t (x i) (x i) =
      if x i = 1 then Complex.exp ((t/2:ℂ)*I) else Complex.exp (-(t/2:ℂ)*I) := by
    generalize x i = a
    fin_cases a <;> simp [Qubit.U]
  have sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = 1)
  rw [Finset.card_univ,Fintype.card_fin] at sum
  have count := congrArg (fun a : ℕ => (a:ℂ)) sum
  rw [Nat.cast_add] at count
  simp only [power,Matrix.of_apply,entry,Finset.prod_ite,Finset.prod_const,← Complex.exp_nat_mul,
    ← Complex.exp_add,phase,weight,Fintype.card_subtype]
  congr 1
  linear_combination -((t:ℂ)*I/2) * count

theorem off_diagonal (t : ℝ) (x y : Bits n) (h : y ≠ x) :
    power n (Qubit.U t) x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  generalize x i = a at hi ⊢
  generalize y i = b at hi ⊢
  fin_cases a <;> fin_cases b <;> simp_all [Qubit.U]

theorem rotate (t : ℝ) (v : space n) (x : Bits n) :
    (spin hm n (turn hm t) v).1 x = phase (weight x) t * v.1 x := by
  change (act n (Qubit.U t) v).1 x = _
  rw [act_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
    (fun y _ h => by rw [off_diagonal t x y h,zero_mul]),diagonal]

theorem sign (v : space n) :
    spin hm n (turn hm (2 * Real.pi)) v = ((-1:ℂ)^n) • v := by
  apply Subtype.ext
  ext x
  rw [rotate,← diagonal,Qubit.U_two_pi]
  change power n (-1) x x * v.1 x = (-1:ℂ)^n * v.1 x
  simp [power]

def r : ℂ := ↑(Real.sqrt (1/2))

theorem r_sq : r * r = 1/2 := by
  rw [r,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem r_ne : r ≠ 0 := by
  intro h
  have e := r_sq
  rw [h,zero_mul] at e
  norm_num at e

/-- A quarter turn with a constant first row and nonzero first column. -/
def mix : Mat := !![r,r;-r,r]

theorem mix_unitary : mix ∈ SU := by
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose]
  have c : (starRingEnd ℂ) r = r := by simp [r]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mix,Matrix.mul_apply,Fin.sum_univ_two,c,r_sq] <;> ring
  · simp [mix,det_fin_two,r_sq]
    ring

def tilt : Massive hm := (restEquiv hm).symm ⟨mix,mix_unitary⟩

theorem tilt_apply (v : space n) (x : Bits n) :
    (spin hm n (tilt hm) v).1 x = ∑ y, power n mix x y * v.1 y := rfl

def basis (k : Fin (n+1)) : space n :=
  coefficients n (fun j => if j = k then 1 else 0)

theorem basis_apply (k : Fin (n+1)) (x : Bits n) :
    (basis k).1 x = if weight x = k then 1 else 0 := rfl

theorem weight_zero (x : Bits n) : weight x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    simp [weight,Fintype.card_subtype] at e
    funext i
    have hi : x i ≠ 1 := fun a => e a
    change x i = 0
    omega
  · rintro rfl
    apply Fin.ext
    simp [weight]

/-- The first row of the tilt adds equal contributions on one weight. -/
theorem to_top (k : Fin (n+1)) : (spin hm n (tilt hm) (basis k)).1 0 ≠ 0 := by
  have row (y : Bits n) : power n mix 0 y = r^n := by
    have e (i : Fin n) : mix 0 (y i) = r := by
      generalize y i = a
      fin_cases a <;> rfl
    simp [power,e]
  have pos : 0 < (Finset.univ.filter (fun y : Bits n => weight y = k)).card := by
    obtain ⟨y,e⟩ := SpinPower.onto n k
    exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  simp only [tilt_apply,basis_apply,row,← Finset.mul_sum,Finset.sum_boole]
  exact mul_ne_zero (pow_ne_zero _ r_ne) (by exact_mod_cast pos.ne')

/-- The first column has no zero entries. -/
theorem from_top (x : Bits n) : (spin hm n (tilt hm) (basis 0)).1 x ≠ 0 := by
  simp only [tilt_apply,basis_apply,weight_zero,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change (∏ i, mix (x i) 0) ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change mix (x i) 0 ≠ 0
  generalize x i = a
  fin_cases a <;> simp [mix,r_ne]

section Invariant
variable (S : Submodule ℂ (space n))
variable (stable : ∀ h, ∀ v ∈ S, spin hm n h v ∈ S)
include stable

/-- Cancel the selected unwanted weights, retaining a nonzero coefficient at x. -/
theorem isolate (v : space n) (hv : v ∈ S) (x : Bits n) (hx : v.1 x ≠ 0)
    (s : Finset (Fin (n+1))) (hs : weight x ∉ s) :
    ∃ w ∈ S, w.1 x ≠ 0 ∧ ∀ y, weight y ∈ s → w.1 y = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,hx,by simp⟩
  | @insert l s _ ih =>
    rw [Finset.mem_insert,not_or] at hs
    obtain ⟨w,hw,nz,zeros⟩ := ih hs.2
    obtain ⟨t,diff⟩ := separates hs.1
    let u := spin hm n (turn hm t) w - phase l t • w
    have val (y : Bits n) : u.1 y = (phase (weight y) t - phase l t) * w.1 y := by
      change (spin hm n (turn hm t) w).1 y - phase l t * w.1 y = _
      rw [rotate,sub_mul]
    refine ⟨u,S.sub_mem (stable _ w hw) (S.smul_mem _ hw),?_,?_⟩
    · rw [val]
      exact mul_ne_zero (sub_ne_zero.mpr diff) nz
    · intro y hy
      rw [val]
      rcases Finset.mem_insert.mp hy with e|e
      · rw [e,sub_self,zero_mul]
      · rw [zeros y e,mul_zero]

theorem basis_mem (v : space n) (hv : v ∈ S) (x : Bits n) (hx : v.1 x ≠ 0) :
    basis (weight x) ∈ S := by
  obtain ⟨w,hw,nz,zeros⟩ := isolate hm S stable v hv x hx
    (Finset.univ.erase (weight x)) (Finset.notMem_erase _ _)
  have e : basis (weight x) = (w.1 x)⁻¹ • w := by
    apply Subtype.ext
    ext y
    change (basis (weight x)).1 y = (w.1 x)⁻¹ * w.1 y
    rw [basis_apply]
    split_ifs with h
    · rw [w.2 _ _ h, inv_mul_cancel₀ nz]
    · rw [zeros _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩),mul_zero]
  rw [e]
  exact S.smul_mem _ hw

theorem irreducible : S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  obtain ⟨v,hv,nz⟩ := S.ne_bot_iff.mp h
  have coord : ∃ x, v.1 x ≠ 0 := by
    by_contra! all
    exact nz (Subtype.ext (by ext x; exact all x))
  obtain ⟨x,hx⟩ := coord
  have b := basis_mem hm S stable v hv x hx
  have top := basis_mem hm S stable _ (stable (tilt hm) _ b) 0 (to_top hm (weight x))
  rw [(weight_zero _).mpr rfl] at top
  have all (k : Fin (n+1)) : basis k ∈ S := by
    obtain ⟨y,rfl⟩ := SpinPower.onto n k
    exact basis_mem hm S stable _ (stable (tilt hm) _ top) y (from_top hm y)
  right
  apply Submodule.eq_top_iff'.mpr
  intro u
  obtain ⟨z,rfl⟩ := (coefficients n).surjective u
  have decomp : z = ∑ k, z k • (fun j => if j = k then (1:ℂ) else 0) := by
    ext i
    simp [Finset.sum_apply]
  rw [decomp,map_sum]
  apply S.sum_mem
  intro i _
  rw [map_smul]
  exact S.smul_mem _ (all i)

end Invariant
end
end FromAxioms.SpinWeights
