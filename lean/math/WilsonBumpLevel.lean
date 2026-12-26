import math.WilsonBumpStep

/-!
# One level of the recursion for a small change

A change of three fields near one site has the sizes n, ρ and s. After one block average it is a change
near the corresponding site of the coarse lattice, and its sizes are the old ones times the factor
`ratio A m`, up to terms which contain the distance ε of the fields from a flat field (`level`). In the
second difference there is also a term n ρ and a term of the third order.
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonTriple Theory.WilsonUpTo
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ} {B : ℝ}

section
variable (f g : Cell → Matrix N N ℂ) (z : Cell)

theorem coarse_norm : ‖coarse A m f z‖ ≤ coarse A m (fun e => ‖f e‖) z :=
  (norm_mean _).trans (expect_le_expect fun _ _ => norm_sum_le _ _)

omit [Fintype N] [DecidableEq N] in
theorem coarse_sub : coarse A m f z - coarse A m g z = coarse A m (fun e => f e - g e) z := by
  simp only [coarse,sum_sub_distrib,expect_sub_distrib]

omit [Fintype N] [DecidableEq N] in
theorem coarse_add : coarse A m f z + coarse A m g z = coarse A m (fun e => f e + g e) z := by
  simp only [coarse,sum_add_distrib,expect_add_distrib]

omit [Fintype N] [DecidableEq N] in
theorem coarse_smul (r : Cell → ℝ) (K : Matrix N N ℂ) :
    coarse A m r z • K = coarse A m (fun e => r e • K) z := by
  rw [coarse,mean_smul]
  simp only [sum_smul]
  rfl

theorem coarse_add_real (f g : Cell → ℝ) :
    coarse A m f z + coarse A m g z = coarse A m (fun e => f e + g e) z := by
  simp only [coarse,sum_add_distrib,expect_add_distrib]

end

/-- The linear part of a block average, component by component. -/
theorem tilt_coarse (d : Local A m N B) (z : Cell) :
    𝔼 b ∈ brick A m, ∑ k ∈ range (2*m+1), tilt (wide m • z.1 + b + (k:ℤ) • unit z.2,z.2) d =
      (coarse A m d.r z,
        coarse A m (fun e => (d.v e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ)) z,
        coarse A m (fun e => (d.w e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ)) z,
        coarse A m (fun e => (d.v e : Matrix N N ℂ) + (d.w e : Matrix N N ℂ) -
          (2:ℝ) • (d.u e : Matrix N N ℂ) - (d.r e • d.K) * (d.r e • d.K)) z) := by
  rw [← mean4_eq (brick A m) (fun b d => ∑ k ∈ range (2*m+1),
    tilt (wide m • z.1 + b + (k:ℤ) • unit z.2,z.2) d) d]
  refine Prod.ext (expect_congr rfl fun b _ => Prod.fst_sum) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · refine expect_congr rfl fun b _ => ?_
    rw [Prod.snd_sum,Prod.fst_sum]
    rfl
  · refine expect_congr rfl fun b _ => ?_
    rw [Prod.snd_sum,Prod.snd_sum,Prod.fst_sum]
    rfl
  · refine expect_congr rfl fun b _ => ?_
    rw [Prod.snd_sum,Prod.snd_sum,Prod.snd_sum]
    rfl

theorem within_dir {y : Axis → ℤ} {c : Axis} (hc : c ∈ A) {e : Cell}
    (h : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m) e) : e.2 ∈ A := by
  by_contra k
  have a := within_low h e.2
  have b := within_high h e.2
  have ic : e.2 ≠ c := fun q => k (q ▸ hc)
  rw [ite_eq_right k] at a b
  rw [ite_eq_right ic,ite_eq_left rfl] at b
  simp only [add_zero] at b
  omega

theorem near_zero {z : Cell} : z ∈ near A 0 ↔ z.1 ∈ brick A 2 ∧ z.2 ∈ A := by
  rw [mem_near,sub_zero]

/-- The step for the site 0 of the coarse lattice. -/
theorem level_zero (A : Finset Axis) (N : Type) [Fintype N] [DecidableEq N] (hm : 1 ≤ m)
    (B0 : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Local A m N B,
    Bump A 0 (step A m d.u d.τ) (step A m d.v d.τ) (step A m d.w d.τ) d.K (coarse A m d.r)
      (ratio A m * d.n) (ratio A m * d.ρ + C * (sizes A m N B0).e1 d)
      (ratio A m * d.s + C * (sizes A m N B0).e2 d) := by
  let S := sizes A m N B0
  have cons (z : Cell) : ∃ C : ℝ, 0 ≤ C ∧ (z ∈ near A 0 → ∀ d : Local A m N B,
      ‖(step A m d.v d.τ z : Matrix N N ℂ) - (step A m d.u d.τ z : Matrix N N ℂ) -
        coarse A m (fun e => (d.v e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ)) z‖ ≤ C * S.e1 d ∧
      ‖(step A m d.w d.τ z : Matrix N N ℂ) - (step A m d.u d.τ z : Matrix N N ℂ) -
        coarse A m (fun e => (d.w e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ)) z‖ ≤ C * S.e1 d ∧
      ‖(step A m d.v d.τ z : Matrix N N ℂ) + (step A m d.w d.τ z : Matrix N N ℂ) -
        (2:ℝ) • (step A m d.u d.τ z : Matrix N N ℂ) -
          (coarse A m d.r z • d.K) * (coarse A m d.r z • d.K) -
        coarse A m (fun e => (d.v e : Matrix N N ℂ) + (d.w e : Matrix N N ℂ) -
          (2:ℝ) • (d.u e : Matrix N N ℂ) - (d.r e • d.K) * (d.r e • d.K)) z‖ ≤ C * S.e2 d) := by
    by_cases hz : z ∈ near A 0
    · obtain ⟨h1,h2⟩ := near_zero.mp hz
      have J := step_jet (m := m) B0 (N := N) h1 h2
      obtain ⟨C1,c1,p1⟩ := J.p1
      obtain ⟨C2,c2,p2⟩ := J.p2
      obtain ⟨C3,c3,p3⟩ := J.q
      simp only [tilt_coarse] at p1 p2 p3
      refine ⟨C1+C2+C3,by positivity,fun _ d => ⟨(p1 d).trans ?_,(p2 d).trans ?_,(p3 d).trans ?_⟩⟩
      · have := S.e1_nonneg d
        exact mul_le_mul_of_nonneg_right (by linarith) this
      · have := S.e1_nonneg d
        exact mul_le_mul_of_nonneg_right (by linarith) this
      · have := S.e2_nonneg d
        exact mul_le_mul_of_nonneg_right (by linarith) this
    · exact ⟨0,le_rfl,fun k => absurd k hz⟩
  choose C C0 hC using cons
  refine ⟨2 * ∑ z ∈ near A 0, C z,mul_nonneg two_pos.le (sum_nonneg fun z _ => C0 z),fun d => ?_⟩
  have e1 := S.e1_nonneg d
  have e2 := S.e2_nonneg d
  refine ⟨d.bump.skew,fun z hz hn => ?_,?_,?_,?_⟩
  · have far (f : Cell) (hf : Within (wide m • z.1 - rad A m)
        (wide m • (z.1 + unit z.2) + rad A m) f) : f ∉ near A d.p := fun k =>
      hn (near_zero.mpr ⟨near_reach hm d.block hz k hf,hz⟩)
    refine ⟨step_same (A := A) (fun f hf => (d.bump.out f (within_dir hz hf) (far f hf)).1)
      fun _ _ => rfl,step_same (A := A) (fun f hf => (d.bump.out f (within_dir hz hf) (far f hf)).2.1)
      fun _ _ => rfl,?_⟩
    refine expect_eq_zero fun b hb => sum_eq_zero fun k hk => ?_
    have w := lane_within (y := z.1) hb hz (mem_range.mp hk)
    exact (d.bump.out (wide m • z.1 + b + (k:ℤ) • unit z.2,z.2) hz (far _ w)).2.2
  · refine (sum_le_sum fun z _ => ?_).trans ((column (f := fun e => ‖d.r e • d.K‖)
      (fun _ => norm_nonneg _) (p := d.p) (fun e he hn => by
        rw [(d.bump.out e he hn).2.2,zero_smul,norm_zero]) _).trans
          (mul_le_mul_of_nonneg_left d.bump.first ratio_nonneg))
    rw [coarse_smul]
    exact coarse_norm _ _
  · have one (z : Cell) (hz : z ∈ near A 0) :
        ‖(step A m d.v d.τ z : Matrix N N ℂ) - (step A m d.u d.τ z : Matrix N N ℂ) -
            coarse A m d.r z • d.K‖ +
          ‖(step A m d.w d.τ z : Matrix N N ℂ) - (step A m d.u d.τ z : Matrix N N ℂ) +
            coarse A m d.r z • d.K‖ ≤
        coarse A m (fun e => ‖(d.v e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ) - d.r e • d.K‖ +
          ‖(d.w e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ) + d.r e • d.K‖) z + 2 * C z * S.e1 d := by
      obtain ⟨a,b,-⟩ := hC z hz d
      have a' := coarse_norm (A := A) (m := m)
        (fun e => (d.v e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ) - d.r e • d.K) z
      have b' := coarse_norm (A := A) (m := m)
        (fun e => (d.w e : Matrix N N ℂ) - (d.u e : Matrix N N ℂ) + d.r e • d.K) z
      rw [← coarse_sub,← coarse_smul] at a'
      rw [← coarse_add,← coarse_smul] at b'
      rw [← coarse_add_real]
      have x := norm_add_le _ _ |>.trans (add_le_add a a')
      have x' := norm_add_le _ _ |>.trans (add_le_add b b')
      rw [sub_add_sub_cancel] at x
      rw [show ∀ s t u v : Matrix N N ℂ, s - t - u + (u + v) = s - t + v from
        fun s t u v => by abel] at x'
      linarith only [x,x']
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib,← sum_mul,← mul_sum]
    refine add_le_add ((column (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (p := d.p)
      (fun e he hn => ?_) _).trans (mul_le_mul_of_nonneg_left d.bump.rest ratio_nonneg)) le_rfl
    obtain ⟨a,b,c⟩ := d.bump.out e he hn
    simp [a,b,c]
  · have one (z : Cell) (hz : z ∈ near A 0) :
        ‖(step A m d.v d.τ z : Matrix N N ℂ) + (step A m d.w d.τ z : Matrix N N ℂ) -
          (2:ℝ) • (step A m d.u d.τ z : Matrix N N ℂ) -
            (coarse A m d.r z • d.K) * (coarse A m d.r z • d.K)‖ ≤
        coarse A m (fun e => ‖(d.v e : Matrix N N ℂ) + (d.w e : Matrix N N ℂ) -
          (2:ℝ) • (d.u e : Matrix N N ℂ) - (d.r e • d.K) * (d.r e • d.K)‖) z + 2 * C z * S.e2 d := by
      obtain ⟨-,-,a⟩ := hC z hz d
      have a' := coarse_norm (A := A) (m := m) (fun e => (d.v e : Matrix N N ℂ) +
        (d.w e : Matrix N N ℂ) - (2:ℝ) • (d.u e : Matrix N N ℂ) - (d.r e • d.K) * (d.r e • d.K)) z
      have x := norm_add_le _ _ |>.trans (add_le_add a a')
      rw [sub_add_cancel] at x
      have := mul_nonneg (C0 z) e2
      linarith only [x,this]
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib,← sum_mul,← mul_sum]
    refine add_le_add ((column (fun _ => norm_nonneg _) (p := d.p)
      (fun e he hn => ?_) _).trans (mul_le_mul_of_nonneg_left d.bump.second ratio_nonneg)) le_rfl
    obtain ⟨a,b,c⟩ := d.bump.out e he hn
    simp [a,b,c,two_smul]

end
end Theory.WilsonBump
