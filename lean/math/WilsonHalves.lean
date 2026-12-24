import math.WilsonField
import math.WilsonSize

/-!
# The difference of a function and its mirror image

Let F be a matrix function of the links on one side of a plane of sites. By reflection positivity
the norm of F - θF in L^2 is at most √2 times the norm of F, instead of the trivial factor 2. In
L^(2r) the factor is 2 - 1/(2r) (`Limit.fold_sub`). For the proof apply the bound for r = 1 to the
function ‖F‖^(r-1) F.
-/

set_option autoImplicit false

namespace Theory.WilsonHalves
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonSize Theory.WilsonField
open Theory.WilsonFrobenius
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section

theorem scalar_sub {U V : ℝ} (U0 : 0 ≤ U) (V0 : 0 ≤ V) (n : ℕ) : |U-V|^(n+1) ≤ |U^(n+1) - V^(n+1)| := by
  have key {a b : ℝ} (b0 : 0 ≤ b) (h : b ≤ a) : |a-b|^(n+1) ≤ |a^(n+1) - b^(n+1)| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ b0 h _))]
    have c := pow_add_pow_le (sub_nonneg.mpr h) b0 (Nat.succ_ne_zero n)
    rw [sub_add_cancel] at c
    exact le_sub_iff_add_le.mpr c
  rcases le_total V U with h | h
  · exact key V0 h
  · rw [abs_sub_comm U V,abs_sub_comm (U^(n+1))]
    exact key U0 h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Powers of vectors: ‖u - v‖^(r+1) ≤ 2^r ‖‖u‖^r u - ‖v‖^r v‖. -/
theorem power_sub (u v : E) (r : ℕ) :
    (‖u - v‖^2)^(r+1) ≤ 4^r * ‖‖u‖^r • u - ‖v‖^r • v‖^2 := by
  have e1 := norm_sub_sq_real u v
  have e2 := norm_sub_sq_real (‖u‖^r • u) (‖v‖^r • v)
  rw [norm_smul,norm_smul,inner_smul_left,inner_smul_right] at e2
  simp only [norm_pow,norm_norm,conj_trivial] at e2
  rw [e1,e2]
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_real_inner_le_norm u v)
  have U0 : 0 ≤ ‖u‖ := norm_nonneg u
  have V0 : 0 ≤ ‖v‖ := norm_nonneg v
  generalize ‖u‖ = U at *
  generalize ‖v‖ = V at *
  generalize ⟪u,v⟫_ℝ = I at *
  have plus : (U^2 + 2*(U*V) + V^2)^(r+1) ≤
      4^r * ((U^r*U)^2 + 2*(U^r*(V^r*(U*V))) + (V^r*V)^2) := by
    have a := add_pow_le U0 V0 (r+1)
    have b := pow_le_pow_left₀ (by positivity) a 2
    calc (U^2 + 2*(U*V) + V^2)^(r+1) = ((U+V)^(r+1))^2 := by
          rw [← pow_mul,mul_comm (r+1),pow_mul]
          ring
      _ ≤ (2^(r+1-1) * (U^(r+1) + V^(r+1)))^2 := b
      _ = _ := by
        rw [Nat.add_sub_cancel,mul_pow,← pow_mul,mul_comm r 2,pow_mul]
        norm_num
        ring
  have minus : (U^2 - 2*(U*V) + V^2)^(r+1) ≤
      4^r * ((U^r*U)^2 - 2*(U^r*(V^r*(U*V))) + (V^r*V)^2) := by
    have b := pow_le_pow_left₀ (by positivity) (scalar_sub U0 V0 r) 2
    rw [← pow_mul,mul_comm (r+1),pow_mul,sq_abs,sq_abs] at b
    calc (U^2 - 2*(U*V) + V^2)^(r+1) = ((U-V)^2)^(r+1) := by ring
      _ ≤ (U^(r+1) - V^(r+1))^2 := b
      _ ≤ 4^r * (U^(r+1) - V^(r+1))^2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
      _ = _ := by ring
  rcases (mul_nonneg U0 V0).eq_or_lt with z | z
  · have I0 : I = 0 := le_antisymm (hi.trans z.ge) (by linarith only [lo,z])
    rw [I0]
    rw [← z] at plus
    simpa using plus
  let s := (U*V + I) / (2*(U*V))
  have s0 : 0 ≤ s := div_nonneg (by linarith only [lo]) (by positivity)
  have s1 : 0 ≤ 1-s := by
    rw [sub_nonneg]
    exact (div_le_one (by positivity)).mpr (by linarith only [hi])
  have hs : I = (2*s-1) * (U*V) := by
    have a : s * (2*(U*V)) = U*V + I := div_mul_cancel₀ _ (by positivity)
    linarith only [a]
  have c := (convexOn_pow (𝕜 := ℝ) (r+1)).2 (x := U^2 + 2*(U*V) + V^2) (y := U^2 - 2*(U*V) + V^2)
    (by simp only [Set.mem_Ici]; positivity) (by
      simp only [Set.mem_Ici]
      nlinarith only [sq_nonneg (U-V)]) s1 s0 (by ring)
  simp only [smul_eq_mul] at c
  calc (U^2 - 2*I + V^2)^(r+1)
      = ((1-s) * (U^2 + 2*(U*V) + V^2) + s * (U^2 - 2*(U*V) + V^2))^(r+1) := by
        rw [hs]
        ring
    _ ≤ _ := c
    _ ≤ (1-s) * (4^r * ((U^r*U)^2 + 2*(U^r*(V^r*(U*V))) + (V^r*V)^2)) +
        s * (4^r * ((U^r*U)^2 - 2*(U^r*(V^r*(U*V))) + (V^r*V)^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left plus s1) (mul_le_mul_of_nonneg_left minus s0)
    _ = _ := by
      rw [hs]
      ring

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [Nonempty N] in
/-- Reflection positivity for matrix functions. -/
theorem _root_.Theory.WilsonVacuum.Limit.inner_positive (h : Limit R ν β P) (a : Axis)
    {F : (Cell → G) → Matrix N N ℂ} (cF : Continuous F) (hF : Needs (fun e => 0 ≤ e.1 a) F) :
    0 ≤ ∫ x, ⟪F (reflectAlong a x),F x⟫_ℝ ∂P := by
  have := h.prob
  obtain ⟨s,up,use⟩ := hF
  let b := stdOrthonormalBasis ℝ (Matrix N N ℂ)
  have e (x : Cell → G) : ⟪F (reflectAlong a x),F x⟫_ℝ =
      ∑ i, ⟪b i,F (reflectAlong a x)⟫_ℝ * ⟪b i,F x⟫_ℝ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  have cr := along_cont (G := G) a
  simp only [e]
  rw [integral_finsetSum _ fun i _ => cont_int P (by fun_prop)]
  refine Finset.sum_nonneg fun i _ => ?_
  exact h.along_positive a (s := s) (F := ⟨fun x => ⟪b i,F x⟫_ℝ,by fun_prop⟩) up fun x y k => by
    change ⟪b i,F x⟫_ℝ = ⟪b i,F y⟫_ℝ
    rw [use x y k]

omit [Nonempty N] in
/-- **The difference of a function and its mirror image.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_sub (h : Limit R ν β P) (a : Axis)
    {F : (Cell → G) → Matrix N N ℂ} (cF : Continuous F) (hF : Needs (fun e => 0 ≤ e.1 a) F)
    {r : ℕ} (hr : 1 ≤ r) {A : ℝ} (hA : Small P (2*r) F A) :
    Small P (2*r) (fun x => F x - F (reflectAlong a x)) ((2 - 1/(2*r)) * A) := by
  have := h.prob
  have cr := along_cont (G := G) a
  let θ (x : Cell → G) := reflectAlong a x
  obtain ⟨n,rfl⟩ : ∃ n, r = n+1 := ⟨r-1,by omega⟩
  let Q (x : Cell → G) : Matrix N N ℂ := ‖F x‖^n • F x
  have cQ : Continuous Q := by fun_prop
  have hQ : Needs (fun e => 0 ≤ e.1 a) Q := by
    obtain ⟨s,up,use⟩ := hF
    exact ⟨s,up,fun x y k => by simp only [Q,use x y k]⟩
  have pos := h.inner_positive a cQ hQ
  have size (x : Cell → G) : ‖Q x‖^2 = ‖F x‖^(2*(n+1)) := by
    simp only [Q,norm_smul,norm_pow,norm_norm]
    ring
  obtain ⟨A0,_,iF,bF⟩ := (Small.iff_integral (by omega)).mp hA
  have turn {f : (Cell → G) → ℝ} (cf : Continuous f) :
      ∫ x, f (reflectAlong a x) ∂P = ∫ x, f x ∂P := by
    have e := integral_map (μ := P) cr.measurable.aemeasurable
      (cf.aestronglyMeasurable (μ := P.map (reflectAlong a)))
    rw [(h.along_law a).map_eq] at e
    exact e.symm
  have cD : Continuous fun x => F x - F (reflectAlong a x) := by fun_prop
  have n1 : (1:ℝ) ≤ n+1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have k0 : (0:ℝ) ≤ 2 - 1/(2*(n+1 : ℕ)) := by
    push_cast
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [n1]
  refine (Small.iff_integral (by omega)).mpr ⟨mul_nonneg k0 A0,(cont_int P cD).aestronglyMeasurable,
    cont_int P (by fun_prop),?_⟩
  have bern : (2:ℝ)^(2*n+1) ≤ (2 - 1/(2*(n+1 : ℕ)))^(2*(n+1)) := by
    have b := one_add_mul_le_pow (a := -(1/(4*((n+1 : ℕ) : ℝ)))) (by
      push_cast
      rw [neg_le_neg_iff,div_le_iff₀ (by positivity)]
      linarith only [n1]) (2*(n+1))
    have e : (2:ℝ) - 1/(2*(n+1 : ℕ)) = 2 * (1 + -(1/(4*(n+1 : ℕ)))) := by
      push_cast
      field_simp
      ring
    rw [e,mul_pow]
    have f : 1 + ((2*(n+1) : ℕ) : ℝ) * -(1/(4*(n+1 : ℕ))) = 1/2 := by
      push_cast
      field_simp
      ring
    rw [f] at b
    calc (2:ℝ)^(2*n+1) = 2^(2*(n+1)) * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  have iQ : Integrable (fun x => ‖Q x‖^2) P := cont_int P (by fun_prop)
  have iQ' : Integrable (fun x => ‖Q (reflectAlong a x)‖^2) P := cont_int P (by fun_prop)
  have iI : Integrable (fun x => ⟪Q (reflectAlong a x),Q x⟫_ℝ) P := cont_int P (by fun_prop)
  calc ∫ x, ‖F x - F (reflectAlong a x)‖^(2*(n+1)) ∂P
      ≤ ∫ x, 4^n * (‖Q (reflectAlong a x)‖^2 + ‖Q x‖^2 - 2 * ⟪Q (reflectAlong a x),Q x⟫_ℝ) ∂P := by
        refine integral_mono (cont_int P (by fun_prop)) (cont_int P (by fun_prop)) fun x => ?_
        dsimp only
        rw [pow_mul,norm_sub_rev]
        refine (power_sub _ _ n).trans_eq ?_
        rw [norm_sub_sq_real]
        ring
    _ = 4^n * (2 * ∫ x, ‖Q x‖^2 ∂P - 2 * ∫ x, ⟪Q (reflectAlong a x),Q x⟫_ℝ ∂P) := by
        have e1 := integral_sub (iQ'.add iQ) (iI.const_mul 2)
        have e2 := integral_add iQ' iQ
        simp only [Pi.add_apply] at e1
        rw [integral_const_mul,e1,e2,turn (f := fun x => ‖Q x‖^2) (by fun_prop),integral_const_mul]
        ring
    _ ≤ 4^n * (2 * ∫ x, ‖Q x‖^2 ∂P) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith only [pos]
    _ = 2^(2*n+1) * ∫ x, ‖F x‖^(2*(n+1)) ∂P := by
        simp only [size]
        rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
        ring
    _ ≤ (2 - 1/(2*(n+1 : ℕ)))^(2*(n+1)) * A^(2*(n+1)) :=
        mul_le_mul bern bF (integral_nonneg fun x => by positivity) (pow_nonneg k0 _)
    _ = _ := (mul_pow _ _ _).symm

end

end
end Theory.WilsonHalves
