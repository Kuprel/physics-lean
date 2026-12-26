import math.D3Detector

/-!
# The level selected by a finite-height transition

A single column of charge k occupies every level from 0 to N
except N-k. A fall of q levels can only come from N-k+q.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock Husimi
open scoped InnerProductSpace ComplexConjugate
variable {N k q r : ℕ} {y : ℝ}

theorem occupied (h : k ≤ N) (m : ℕ) (hm : m ≤ N) (ne : m ≠ N-k) :
    ∃ j, levels (singleColumn N k h) j = m := by
  rcases lt_or_gt_of_ne ne with a|a
  · refine ⟨⟨m,by omega⟩,?_⟩
    rw [column_levels,ite_eq_right (not_le.mpr a)]
  refine ⟨⟨m-1,by omega⟩,?_⟩
  rw [column_levels]
  dsimp only
  split <;> omega

theorem single_origin (h : k ≤ N) (u : 0 < q) (i : Fin N) :
    let s := levels (singleColumn N k h)
    s i ≠ N-k+q → ((s i).descFactorial q:ℂ) • det (Slater.lower s i q) = 0 := by
  intro s ne
  rcases lt_or_ge (s i) q with a|a
  · rw [Nat.descFactorial_of_lt a,Nat.cast_zero,zero_smul]
  have b : s i ≤ N := by unfold s; rw [column_levels]; split <;> omega
  obtain ⟨j,e⟩ := occupied h (s i-q) (by omega) (by omega)
  change s j = s i-q at e
  have d : j ≠ i := by rintro rfl; omega
  refine smul_eq_zero_of_right _ (collision d ?_)
  rw [Slater.lower,Function.update_of_ne d,Function.update_self,e]

theorem raw_sensor (h : k ≤ N) (u : 0 < q) (v : q ≤ r) (hy : 0 < y) (w : Table N) :
    sensor (filterMode q r y) (columnTable N k h) w =
      Husimi.average (N-k+q) r y *
        ⟪signal N w,signal N (fall N q (columnTable N k h))⟫_ℂ := by
  rw [sensor,← plane_gram,← inner_conj_symm]
  simp only [liftPlane,LinearMap.smul_apply,fall_formula,columnTable,expand_ket,state,form_scalar,
    filter_single v hy _ _ _ (single_origin h u),map_mul,Complex.conj_ofReal,inner_conj_symm,
    starRingEnd_self_apply]
  simp only [map_smul,inner_smul_right]
  ring

theorem overlap_physical [NeZero N] (h : k ≤ N) :
    ⟪signal N (physical N k h).val,signal N (columnTable N k h)⟫_ℂ =
      (retained N k:ℂ) * N.descFactorial k := by
  rw [← inner_conj_symm]
  change conj ⟪_,signal N (eliminate N k (columnTable N k h))⟫_ℂ = _
  rw [total_overlap,map_mul,Complex.conj_ofReal,map_natCast]

def rawAmplitude (N k q : ℕ) :=
  -(-1:ℂ)^q * (retained N (k-q):ℂ) * N.descFactorial k

variable [NeZero N]

theorem fall_physical (h : k ≤ N) (d : q ≤ k) (j : ℕ) (b : j ≤ q) (u : 0 < j) :
    ⟪signal N (physical N (k-q) (by omega)).val,
      signal N (fall N j ((fall N 1 ^ (q-j)) (columnTable N k h)))⟫_ℂ =
      -(-1:ℂ)^j * (retained N (k-q):ℂ) * N.descFactorial k := by
  rw [← mul_apply_eq_comp,mixed_fall h d b,map_smul,inner_smul_right,overlap_physical,
    jumpSign,ite_eq_right u.ne',← split_weight h d,Nat.cast_mul]
  ring

theorem initial_sensor (h : k ≤ N) (d : q ≤ k) (u : 0 < q) (v : q ≤ r) (hy : 0 < y) :
    sensor (filterMode q r y) (columnTable N k h) (physical N (k-q) (by omega)).val =
      (Husimi.average (N-k+q) r y:ℂ) * rawAmplitude N k q := by
  rw [raw_sensor h u v hy,rawAmplitude]
  simpa only [Nat.sub_self,pow_zero,one_apply_eq_self] using
    congrArg (fun z => (Husimi.average (N-k+q) r y:ℂ) * z) (fall_physical h d q le_rfl u)

theorem next_sensor (h : k ≤ N) (d : q+1 ≤ k) (u : 0 < q) (v : q ≤ r) (hy : 0 < y) :
    sensor (filterMode q r y) (fall N 1 (columnTable N k h))
      (physical N (k-(q+1)) (by omega)).val =
      -(Husimi.average (N-k+(q+1)) r y:ℂ) * rawAmplitude N k (q+1) := by
  have e := fall_physical h d q (by omega) u
  rw [Nat.add_sub_cancel_left,pow_one] at e
  have t : fall N 1 (columnTable N k h) =
      ((N-k+1:ℕ):ℂ) • columnTable N (k-1) (by omega) := by
    simpa only [pow_one,Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one] using iterated_fall h (by omega : 1 ≤ k)
  rw [t,map_smul,map_smul,inner_smul_right] at e
  rw [t,sensor_scale,raw_sensor _ u v hy,show N-(k-1)+q = N-k+(q+1) by omega,
    mul_left_comm, e,rawAmplitude,pow_succ]
  ring

end
end Theory.Giant.Sea
