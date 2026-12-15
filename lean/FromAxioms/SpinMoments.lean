import FromAxioms.CompactMoments
import FromAxioms.LittleCyclic

/-!
# The first nonzero tensor moment at rest

Products of matrix entries detect every nonzero continuous function of
a spin rotation. At the first degree with a nonvanishing moment, exchanging
two row indices leaves the moment unchanged. Indeed the difference
contains a two-by-two determinant, which is one and lowers the degree.
-/

namespace FromAxioms.SpinMoments
open MeasureTheory SpinFrame SpinLittle SpinPower Matrix CompactMoments
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {m : ℝ} (hm : 0 < m)

scoped instance compact : CompactSpace ↥(Massive hm) := by
  have hc : IsCompact (unitary Mat : Set Mat) := by
    apply (isCompact_closedBall (0 : Mat) 1).of_isClosed_subset isClosed_unitary
    intro A h
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary h]
  apply isCompact_iff_compactSpace.mp
  have e : (Massive hm : Set Spinor) = mat ⁻¹' (unitary Mat : Set Mat) := by
    ext A
    rw [SetLike.mem_coe,mem_massive,Matrix.mem_specialUnitaryGroup_iff,det_mat,eq_self,and_true]
    rfl
  rw [e]
  exact SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hc

abbrev rot (A : Massive hm) := mat A.1

def letter (i j : Fin 2) : C(↥(Massive hm),ℂ) :=
  ⟨fun A => rot hm A i j, by unfold rot mat; fun_prop⟩

theorem adj (A : Massive hm) : star (rot hm A) = (rot hm A).adjugate := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp ((mem_massive hm A.1).mp A.2)).1
  have e := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp h)
  rw [← e,Matrix.inv_def,det_mat,Ring.inverse_one,one_smul]

theorem conjugate (i j : Fin 2) :
    ∃ a b c, star (letter hm i j) = (c:ℂ) • letter hm a b := by
  have u (A : Massive hm) :
      star (rot hm A i j) = !![rot hm A 1 1,-rot hm A 0 1;-rot hm A 1 0,rot hm A 0 0] j i := by
    rw [← adjugate_fin_two,← adj]
    rfl
  refine ⟨1-i,1-j,if i = j then 1 else -1,?_⟩
  ext1 A
  change star (rot hm A i j) = _ * rot hm A (1-i) (1-j)
  rw [u]
  fin_cases i <;> fin_cases j <;> norm_num

abbrev Index := Σ n : ℕ, Bits n × Bits n

def monomial (t : Index) : C(↥(Massive hm),ℂ) :=
  ⟨fun A => power t.1 (rot hm A) t.2.1 t.2.2, by
    simp only [power,Matrix.of_apply]
    exact continuous_finsetProd _ fun i _ => (letter hm _ _).continuous⟩

theorem step (i j : Fin 2) (c : ℂ) : raises (monomial hm) (c • letter hm i j) := by
  rintro ⟨n,x,y⟩
  refine ⟨⟨n+1,Fin.cons i x,Fin.cons j y⟩,c,?_⟩
  ext1 A
  change (c * rot hm A i j) * power n (rot hm A) x y =
    c * power (n+1) (rot hm A) (Fin.cons i x) (Fin.cons j y)
  simp [power,Fin.prod_univ_succ,mul_assoc]

abbrev μ := (Measure.haar : Measure ↥(Massive hm))

theorem detect (v : C(↥(Massive hm),ℂ)) (ne : v 1 ≠ 0) :
    ∃ (n : ℕ) (x y : Bits n), (∫ A, power n (rot hm A) x y * v A ∂μ hm) ≠ 0 := by
  obtain ⟨⟨n,x,y⟩,a⟩ := CompactMoments.detect (μ hm) (monomial hm)
    ⟨⟨0,0,0⟩,by ext1 A; simp [monomial,power]⟩ (by
      intro A B h
      have d : ∃ i j, rot hm A i j ≠ rot hm B i j := by
        by_contra! e
        exact h (Subtype.ext (Subtype.ext (Matrix.ext e)))
      obtain ⟨i,j,a⟩ := d
      obtain ⟨k,l,c,e⟩ := conjugate hm i j
      refine ⟨letter hm i j,a,?_,?_⟩
      · simpa using step hm i j 1
      · rw [e]; exact step hm k l c) v 1 ne
  exact ⟨n,x,y,a⟩

theorem minor (a b c d : Fin 2) :
    ∃ z : ℂ, ∀ A : Massive hm,
      rot hm A a c * rot hm A b d - rot hm A b c * rot hm A a d = z := by
  refine ⟨if a = b ∨ c = d then 0 else if a = c then 1 else -1,fun A => ?_⟩
  have h : (rot hm A).det = 1 := det_mat _
  rw [det_fin_two] at h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num <;> first | ring1 | linear_combination h | linear_combination -h

variable {n : ℕ}

theorem reduce (x y : Bits n) {i j : Fin n} (ne : i ≠ j) :
    ∃ (r : ℕ) (_ : r < n) (a b : Bits r) (z : ℂ), ∀ A : Massive hm,
      power n (rot hm A) x y - power n (rot hm A) (x ∘ Equiv.swap i j) y =
        z * power r (rot hm A) a b := by
  let s := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [ne.symm]
  have lt : Fintype.card ↥s < n := by
    rw [Fintype.card_coe]
    exact (Finset.card_erase_lt_of_mem hj).trans_le
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
  let e := (Fintype.equivFin ↥s).symm
  obtain ⟨z,hz⟩ := minor hm (x i) (x j) (y i) (y j)
  refine ⟨_,lt,fun a => x (e a),fun a => y (e a),z,fun A => ?_⟩
  let B := rot hm A
  have split (f : Fin n → ℂ) :
      ∏ k, f k = (∏ k ∈ s, f k) * f j * f i := by
    rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i),← Finset.prod_erase_mul _ f hj]
  have p : ∏ k ∈ s, B ((x ∘ Equiv.swap i j) k) (y k) = ∏ k ∈ s, B (x k) (y k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨u,v⟩ := Finset.mem_erase.mp hk
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp v).1 u]
  have t : ∏ k, B (x (e k)) (y (e k)) = ∏ k ∈ s, B (x k) (y k) := by
    rw [Equiv.prod_comp e (fun k => B (x k) (y k))]
    exact Finset.prod_attach s (fun k => B (x k) (y k))
  simp only [power,Matrix.of_apply]
  rw [split,split (fun k => B ((x ∘ Equiv.swap i j) k) (y k)),p,t,← hz A,
    Function.comp_apply,Equiv.swap_apply_right,Function.comp_apply,Equiv.swap_apply_left]
  unfold B
  ring

def moment (x y : Bits n) (f : C(↥(Massive hm),ℂ)) :=
  ∫ A, power n (rot hm A) x y * f A ∂μ hm

theorem integrable (x y : Bits n) (f : C(↥(Massive hm),ℂ)) :
    Integrable (fun A => power n (rot hm A) x y * f A) (μ hm) :=
  ((monomial hm ⟨n,x,y⟩).continuous.mul f.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem symmetric_moment (f : C(↥(Massive hm),ℂ))
    (low : ∀ r < n, ∀ a b : Bits r, moment hm a b f = 0)
    (x u y : Bits n) (h : weight x = weight u) : moment hm x y f = moment hm u y f := by
  have swap (v : Bits n) (i j : Fin n) (ne : i ≠ j) :
      moment hm (v ∘ Equiv.swap i j) y f = moment hm v y f := by
    obtain ⟨r,lt,a,b,z,e⟩ := reduce hm v y ne
    symm
    rw [← sub_eq_zero,moment,moment,← integral_sub (integrable hm v y f) (integrable hm _ y f)]
    simp_rw [← sub_mul,e,mul_assoc z]
    rw [integral_const_mul,show (∫ A, power r (rot hm A) a b * f A ∂μ hm) = 0 from low _ lt _ _,
      mul_zero]
  obtain ⟨σ,rfl⟩ := same_weight h
  clear h
  induction σ using Equiv.Perm.swap_induction_on generalizing u with
  | one => rfl
  | swap_mul σ i j ne ih => exact (ih (u ∘ Equiv.swap i j)).trans (swap u i j ne)
end
end FromAxioms.SpinMoments
