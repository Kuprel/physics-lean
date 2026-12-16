import FromAxioms.SpinTwoSpectrum

/-!
# The scalar curvature channel away from the light cone

Conservation leaves two coefficients a,c. For c ≠ a there is a
polynomial polarization at every four-momentum. Its scalar curvature
is 3(a−c)(k²)². This constructs genuine packets of observable curvature
in open momentum regions, even if individual plane waves have zero
spectral weight. The identically zero response also has this channel.
-/

namespace FromAxioms.CurvatureBranch
noncomputable section
open Forces Reciprocity SpinTwoSpectrum VariationalResponse

def profile (k : Vec) (x y : ℝ) : Field :=
  fun i j => x * eta i j + y * k i * k j

theorem symmetric (k : Vec) (x y : ℝ) : Sym (profile k x y) := by
  intro i j
  rw [profile,profile,eta_symm]
  ring

theorem first (k : Vec) (x y : ℝ) (j : Fin 4) :
    contract k (profile k x y) j = (x + y * ksq k) * k j := by
  rw [contract]
  simp only [profile,mul_add,Finset.sum_add_distrib]
  have h : ∑ i, sgn i * k i * (x * eta i j) = x * k j := by
    rw [Finset.sum_eq_single j]
    · have s : sgn j * sgn j = 1 := by fin_cases j <;> simp [sgn]
      rw [eta,if_pos rfl]
      linear_combination x * k j * s
    · intro i _ hi
      simp [eta_of_ne hi]
    · simp
  rw [h,add_mul]
  congr 1
  simp only [ksq,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem second (k : Vec) (x y : ℝ) :
    contract2 k (profile k x y) = (x + y * ksq k) * ksq k := by
  have e : contract2 k (profile k x y) =
      ∑ j, sgn j * k j * contract k (profile k x y) j := by
    rw [contract2,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [contract,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  simp_rw [first]
  conv_rhs => rhs; unfold ksq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem trace (k : Vec) (x y : ℝ) :
    tr (profile k x y) = 4*x + y * ksq k := by
  simp [profile,tr,eta,sgn,ksq,Fin.sum_univ_four]
  ring

theorem symbol (a c : ℝ) (k : Vec) (x y : ℝ) (i j : Fin 4) :
    candidate a (-a) c (-c) a k (profile k x y) i j =
      ((2*a - 4*c)*x + (a-c)*y*ksq k) * (ksq k*eta i j - k i*k j) := by
  rw [candidate,second,trace,first,first,profile]
  ring

theorem contraction (k : Vec) (h : Field) :
    scalar k h = ksq k * tr h - contract2 k h := by
  simp only [scalar,ricci,riemann,ksq,tr,contract2,Fin.sum_univ_four]
  ring

theorem curvature (k : Vec) (x y : ℝ) :
    scalar k (profile k x y) = 3*x*ksq k := by
  rw [contraction,trace,second]
  ring

def Active (a c : ℝ) : Prop := a = 0 ∨ c ≠ a

variable {a b c d e : ℝ}

theorem scalar_mode (hc : Conserves a b c d e) (h : Active a c) :
    ∃ H : Vec → Field, Continuous H ∧ (∀ k, Sym (H k)) ∧
      (∀ k, candidate a b c d e k (H k) = 0) ∧
      (∀ k, ksq k ≠ 0 → scalar k (H k) ≠ 0) := by
  obtain ⟨hb,h₁,h₂⟩ := (conserved_iff a b c d e).mp hc
  subst b d e
  by_cases he : c = a
  · have hz := h.resolve_right (not_not.mpr he)
    subst c a
    refine ⟨fun k => profile k 1 0,by unfold profile; fun_prop,
      fun k => symmetric _ _ _,fun k => ?_,fun k hk => ?_⟩
    · funext i j
      simp [candidate]
    rw [curvature]
    exact mul_ne_zero (by norm_num) hk
  refine ⟨fun k => profile k ((a-c)*ksq k) (4*c-2*a),by unfold profile ksq; fun_prop,
    fun k => symmetric _ _ _,fun k => ?_,fun k hk => ?_⟩
  · funext i j
    rw [symbol]
    change _ = (0 : ℝ)
    ring
  rw [curvature]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (sub_ne_zero.mpr (Ne.symm he)) hk)) hk

theorem active_of_nonnull (hc : Conserves a b c d e) {k : Vec} {h : Field}
    (hm : Mode a b c d e k h) (hk : ksq k ≠ 0) : Active a c := by
  by_contra hn
  have ha : a ≠ 0 := fun e => hn (.inl e)
  have he : c = a := by_contra fun e => hn (.inr e)
  apply hk
  apply SpinTwoSpectrum.null hc ha _ hm
  obtain ⟨hb,h₁,h₂⟩ := (conserved_iff a b c d e).mp hc
  subst b d e
  exact (reciprocal_iff _ _ _ _ _).mpr he

end
end FromAxioms.CurvatureBranch
