import math.QuadraticFourPulse
import math.QuadraticAcceleration

/-!
# Two elementary rotations determine the full kernel

First variations of two rotations determine all one-pair overlaps.
The norm of the second-order estimate for a doubled leg needs only
overlaps between the vacuum, its first variation and its rotated value.
All three are available from the same two-rotation data.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicDictionary Filter Topology
open scoped InnerProductSpace

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  {m : Model t x f} {n : Model u x' g} (a : Compares 2 m n vac vac)

include a in
theorem Compares.product (i j : I) :
    ⟪x i,x i⟫_ℂ * ⟪x i,x j⟫_ℂ = ⟪x' i,x' i⟫_ℂ * ⟪x' i,x' j⟫_ℂ := by
  let z : Fin 2 → I := ![i,j]
  exact (first_pair m.realizes i z).symm.trans
    ((a.low ⟨1,prepend (twice i) vac.2⟩ ⟨1,prepend z vac.2⟩
      (by change 1+1 ≤ 2; decide)).trans (first_pair n.realizes i z))

include a in
theorem Compares.diagonal (i : I) :
    ⟪x i,x i⟫_ℂ = ⟪x' i,x' i⟫_ℂ := by
  have e := a.product i i
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,← sq,← sq,← pow_mul,← pow_mul] at e
  have b : ‖x i‖^(2*2) = ‖x' i‖^(2*2) := by exact_mod_cast e
  have u := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2*2 ≠ 0)).mp b
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,u]

include a in
theorem Compares.kernel (i j : I) : ⟪x i,x j⟫_ℂ = ⟪x' i,x' j⟫_ℂ := by
  by_cases e : x i = 0
  · have w : x' i = 0 := inner_self_eq_zero.mp (by rw [← a.diagonal,e,inner_zero_left])
    rw [e,w,inner_zero_left,inner_zero_left]
  apply mul_left_cancel₀ (show ⟪x i,x i⟫_ℂ ≠ 0 from mt inner_self_eq_zero.mp e)
  rw [a.product,a.diagonal]

include a in
theorem Compares.test (i : I) (r : ℕ) (p : Prep I) (b : p.1 ≤ 1) :
    ⟪f p,(m.rotation (doubled i)).U (angle r) (f vac)⟫_ℂ =
      ⟪g p,(n.rotation (doubled i)).U (angle r) (g vac)⟫_ℂ := by
  refine (a.all_left p) [(doubled i,angle r)] ?_ ?_
  · intro j h
    rw [List.mem_singleton] at h
    subst j
    exact basic_sample (twice i) (Or.inl rfl) r
  simp only [vac,List.length_cons,List.length_nil]
  omega

omit [CompleteSpace K] [CompleteSpace E] in
theorem transpose_inner {x y : K} {z w : E} (h : ⟪x,y⟫_ℂ = ⟪z,w⟫_ℂ) :
    ⟪y,x⟫_ℂ = ⟪w,z⟫_ℂ := by rw [← inner_conj_symm,h,inner_conj_symm]

include a in
theorem Compares.curvature (i : I) (r : ℕ) :
    ⟪m.estimate i (angle r),m.estimate i (angle r)⟫_ℂ =
      ⟪n.estimate i (angle r),n.estimate i (angle r)⟫_ℂ := by
  have d := a.low vac vac (by change 0+0 ≤ 2; decide)
  have p := a.low (tower i 1) vac (by change 1+0 ≤ 2; decide)
  have q := a.low (tower i 1) (tower i 1) (by change 1+1 ≤ 2; decide)
  have b := a.test i r vac (by change 0 ≤ 1; decide)
  have c := a.test i r (tower i 1) (by change 1 ≤ 1; decide)
  simp only [Model.estimate,difference,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    inner_sub_left,inner_sub_right,LinearIsometryEquiv.inner_map_map,d,p,q,b,c,
    transpose_inner p,transpose_inner b,transpose_inner c,a.diagonal]

include a in
theorem Compares.two_pairs (i : I) :
    ⟪f (tower i 2),f (tower i 2)⟫_ℂ = ⟪g (tower i 2),g (tower i 2)⟫_ℂ :=
  tendsto_nhds_unique ((m.recover_two i).inner (𝕜 := ℂ) (m.recover_two i))
    (((n.recover_two i).inner (𝕜 := ℂ) (n.recover_two i)).congr'
      (Eventually.of_forall fun r => (a.curvature i r).symm))

include a in
theorem Compares.colour {i : I} (v : x i ≠ 0) : t = u := by
  have b := a.two_pairs i
  rw [tower_inner m.realizes,tower_inner n.realizes,← a.diagonal] at b
  have w : ⟪x i,x i⟫_ℂ ≠ 0 := mt inner_self_eq_zero.mp v
  have q := mul_right_cancel₀ (pow_ne_zero _ w) b
  norm_num [pairFactor,Finset.prod_range_succ,Nat.factorial] at q
  exact q

end
end Theory.QuadraticWords
