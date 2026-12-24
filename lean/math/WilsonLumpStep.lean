import math.WilsonLumpBasic
import math.WilsonJetMean
import math.WilsonBumpMove
import math.WilsonLumpLocal

/-!
# One block average of a small change

A change of three fields near one site has the sizes n, ρ and s. After one block average it is a change near the
corresponding site of the coarse lattice, and its sizes are the old ones times the factor `ratio A m`, up to terms
which contain the distance ε of the fields from 1 and are taken one or two levels higher (`one_step`). In the second
difference there is also a term n ρ. The constant depends only on m and on the dimension.
-/

set_option autoImplicit false

namespace Theory.WilsonLump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonUnder Theory.WilsonJet
open Theory.WilsonBump hiding level level_zero
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel
open scoped Matrix BigOperators
noncomputable section

section
variable [Extra] {A : Finset Axis} {m : ℕ}

theorem coarse_level {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] (q : ℕ) (f : Cell → Matrix N N ℂ) (z : Cell) :
    level q (coarse A m f z) ≤ coarse A m (fun e => level q (f e)) z :=
  (level_mean q _ _).trans (expect_le_expect fun _ _ => level_sum q _ _)

theorem coarse_abs (f : Cell → ℝ) (z : Cell) : |coarse A m f z| ≤ coarse A m (fun e => |f e|) z :=
  (abs_expect_le _ _).trans (expect_le_expect fun _ _ => abs_sum_le_sum_abs _ _)

/-- The errors of the linear approximation on one link near 0. -/
theorem link_step (z : Cell) : ∃ C : ℝ, 0 ≤ C ∧ (z ∈ near A 0 → ∀ (d : Local A m) (q : ℕ),
    level q ((step A m d.v d.τ z : Matrix d.N d.N ℂ) - (step A m d.u d.τ z : Matrix d.N d.N ℂ) -
      coarse A m (fun e => (d.v e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ)) z) ≤ C * (sizes A m).e1 d q ∧
    level q ((step A m d.w d.τ z : Matrix d.N d.N ℂ) - (step A m d.u d.τ z : Matrix d.N d.N ℂ) -
      coarse A m (fun e => (d.w e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ)) z) ≤ C * (sizes A m).e1 d q ∧
    level q ((step A m d.v d.τ z : Matrix d.N d.N ℂ) + (step A m d.w d.τ z : Matrix d.N d.N ℂ) -
      (2:ℝ) • (step A m d.u d.τ z : Matrix d.N d.N ℂ) - (coarse A m d.r z • d.K) * (coarse A m d.r z • d.K) -
        coarse A m (fun e => (d.v e : Matrix d.N d.N ℂ) + (d.w e : Matrix d.N d.N ℂ) -
          (2:ℝ) • (d.u e : Matrix d.N d.N ℂ) - (d.r e • d.K) * (d.r e • d.K)) z) ≤ C * (sizes A m).e2 d q) := by
  by_cases hz : z ∈ near A 0
  · obtain ⟨h1,h2⟩ := near_zero.mp hz
    have J := step_jet (m := m) h1 h2
    obtain ⟨C1,c1,p1⟩ := J.p1
    obtain ⟨C2,c2,p2⟩ := J.p2
    obtain ⟨C3,c3,p3⟩ := J.q
    simp only [tilt_coarse] at p1 p2 p3
    refine ⟨C1+C2+C3,by positivity,fun _ d q => ⟨(p1 d q).trans ?_,(p2 d q).trans ?_,(p3 d q).trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) ((sizes A m).e1_nonneg d q)
    · exact mul_le_mul_of_nonneg_right (by linarith) ((sizes A m).e1_nonneg d q)
    · exact mul_le_mul_of_nonneg_right (by linarith) ((sizes A m).e2_nonneg d q)
  · exact ⟨0,le_rfl,fun k => absurd k hz⟩

/-- The step for the site 0 of the coarse lattice. -/
theorem zero_step (A : Finset Axis) {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Local A m,
    Lump A 0 (step A m d.u d.τ) (step A m d.v d.τ) (step A m d.w d.τ) d.K (coarse A m d.r) (fun q => ratio A m * d.n q)
      (fun q => ratio A m * d.ρ q + C * (sizes A m).e1 d q) (fun q => ratio A m * d.s q + C * (sizes A m).e2 d q) := by
  choose C C0 hC using link_step (A := A) (m := m)
  refine ⟨2 * ∑ z ∈ near A 0, C z,mul_nonneg two_pos.le (sum_nonneg fun z _ => C0 z),fun d => ?_⟩
  refine ⟨d.lump.skew,fun z hz hn => ?_,fun q => ?_,fun q => ?_,fun q => ?_⟩
  · have far (f : Cell) (hf : Within (wide m • z.1 - rad A m) (wide m • (z.1 + unit z.2) + rad A m) f) :
        f ∉ near A d.p := fun k => hn (near_zero.mpr ⟨near_reach hm d.block hz k hf,hz⟩)
    refine ⟨step_same (A := A) (fun f hf => (d.lump.out f (within_dir hz hf) (far f hf)).1) fun _ _ => rfl,
      step_same (A := A) (fun f hf => (d.lump.out f (within_dir hz hf) (far f hf)).2.1) fun _ _ => rfl,?_⟩
    refine expect_eq_zero fun b hb => sum_eq_zero fun k hk => ?_
    have w := lane_within (y := z.1) hb hz (mem_range.mp hk)
    exact (d.lump.out (wide m • z.1 + b + (k:ℤ) • unit z.2,z.2) hz (far _ w)).2.2
  · have a : ∑ z ∈ near A 0, |coarse A m d.r z| ≤ ratio A m * ∑ e ∈ near A d.p, |d.r e| :=
      (sum_le_sum fun z _ => coarse_abs _ z).trans (column (fun _ => abs_nonneg _) (p := d.p)
        (fun e he hn => by rw [(d.lump.out e he hn).2.2,abs_zero]) _)
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right a (level_nonneg q _)).trans ?_
    rw [mul_assoc,sum_mul]
    exact mul_le_mul_of_nonneg_left (d.lump.first q) ratio_nonneg
  · have one (z : Cell) (hz : z ∈ near A 0) :
        level q ((step A m d.v d.τ z : Matrix d.N d.N ℂ) - (step A m d.u d.τ z : Matrix d.N d.N ℂ) -
            coarse A m d.r z • d.K) +
          level q ((step A m d.w d.τ z : Matrix d.N d.N ℂ) - (step A m d.u d.τ z : Matrix d.N d.N ℂ) +
            coarse A m d.r z • d.K) ≤
        coarse A m (fun e => level q ((d.v e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ) - d.r e • d.K) +
          level q ((d.w e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ) + d.r e • d.K)) z +
            2 * C z * (sizes A m).e1 d q := by
      obtain ⟨a,b,-⟩ := hC z hz d q
      have a' := coarse_level (A := A) (m := m) q
        (fun e => (d.v e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ) - d.r e • d.K) z
      have b' := coarse_level (A := A) (m := m) q
        (fun e => (d.w e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ) + d.r e • d.K) z
      rw [← coarse_sub,← coarse_smul] at a'
      rw [← coarse_add,← coarse_smul] at b'
      rw [← coarse_add_real]
      have x := level_add q _ _ |>.trans (add_le_add a a')
      have x' := level_add q _ _ |>.trans (add_le_add b b')
      rw [sub_add_sub_cancel] at x
      rw [show ∀ s t u v : Matrix d.N d.N ℂ, s - t - u + (u + v) = s - t + v from fun s t u v => by abel] at x'
      linarith only [x,x']
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib,← sum_mul,← mul_sum]
    refine add_le_add ((column (fun _ => add_nonneg (level_nonneg _ _) (level_nonneg _ _)) (p := d.p)
      (fun e he hn => ?_) _).trans (mul_le_mul_of_nonneg_left (d.lump.rest q) ratio_nonneg)) le_rfl
    obtain ⟨a,b,c⟩ := d.lump.out e he hn
    simp [a,b,c,WilsonLevel.level_zero]
  · have one (z : Cell) (hz : z ∈ near A 0) :
        level q ((step A m d.v d.τ z : Matrix d.N d.N ℂ) + (step A m d.w d.τ z : Matrix d.N d.N ℂ) -
          (2:ℝ) • (step A m d.u d.τ z : Matrix d.N d.N ℂ) - (coarse A m d.r z • d.K) * (coarse A m d.r z • d.K)) ≤
        coarse A m (fun e => level q ((d.v e : Matrix d.N d.N ℂ) + (d.w e : Matrix d.N d.N ℂ) -
          (2:ℝ) • (d.u e : Matrix d.N d.N ℂ) - (d.r e • d.K) * (d.r e • d.K))) z + 2 * C z * (sizes A m).e2 d q := by
      obtain ⟨-,-,a⟩ := hC z hz d q
      have a' := coarse_level (A := A) (m := m) q (fun e => (d.v e : Matrix d.N d.N ℂ) + (d.w e : Matrix d.N d.N ℂ) -
        (2:ℝ) • (d.u e : Matrix d.N d.N ℂ) - (d.r e • d.K) * (d.r e • d.K)) z
      have x := level_add q _ _ |>.trans (add_le_add a a')
      rw [sub_add_cancel] at x
      have := mul_nonneg (C0 z) ((sizes A m).e2_nonneg d q)
      linarith only [x,this]
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib,← sum_mul,← mul_sum]
    refine add_le_add ((column (fun _ => level_nonneg _ _) (p := d.p)
      (fun e he hn => ?_) _).trans (mul_le_mul_of_nonneg_left (d.lump.second q) ratio_nonneg)) le_rfl
    obtain ⟨a,b,c⟩ := d.lump.out e he hn
    simp [a,b,c,two_smul,WilsonLevel.level_zero]

end

/-- **From one level to the next.** Let u, v, w be a change near the site p with the sizes n, ρ, s, let p' be the site
of the coarse lattice whose block contains p, and let ε bound the distance of all fields from 1 in a region around
this block. Then the block averages are a change near p' with the sizes `ratio A m` n, `ratio A m` ρ + C e1 and `ratio
A m` s + C e2, where e1 = ε (n + ρ) and e2 = ε s + ε (n + ρ)² + (n + ρ) ρ are taken one or two levels higher. The
constant C depends neither on the size of the matrices nor on the level q. -/
theorem one_step [Extra] (A : Finset Axis) {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {u v w τ : Cell → Uni N} {K : Matrix N N ℂ}
      {r : Cell → ℝ} {p p' : Axis → ℤ} {ε n ρ s : ℕ → ℝ}, p - wide m • p' ∈ brick A m →
      Lump A p u v w K r n ρ s → (∀ q, 0 ≤ ε q) → Monotone ε → Monotone n → Monotone ρ → Monotone s →
      (∀ q, ∀ e : Cell, e.2 ∈ A → e.1 - wide m • p' ∈ brick A (8*m+4) →
        level q ((u e : Matrix N N ℂ) - 1) ≤ ε q ∧ level q ((v e : Matrix N N ℂ) - 1) ≤ ε q ∧
          level q ((w e : Matrix N N ℂ) - 1) ≤ ε q ∧ level q ((τ e : Matrix N N ℂ) - 1) ≤ ε q) →
      ∃ r', Lump A p' (step A m u τ) (step A m v τ) (step A m w τ) K r' (fun q => ratio A m * n q)
        (fun q => ratio A m * ρ q + C * (ε (q+1) * (n (q+1) + ρ (q+1))))
        (fun q => ratio A m * s q + C * (ε (q+1) * s (q+1) + ε (q+2) * (n (q+2) + ρ (q+2))^2 +
          (n (q+1) + ρ (q+1)) * ρ (q+1))) := by
  obtain ⟨C,C0,h⟩ := zero_step A hm
  refine ⟨C,C0,fun {N _ _ _ u v w τ K r p p' ε n ρ s} hp b ε0 εm nm ρm sm near => ?_⟩
  let Z := wide m • p'
  have hz (e : Cell) (h2 : e.1 ∈ brick A (8*m+4)) : e.1 + Z - wide m • p' ∈ brick A (8*m+4) := by
    rwa [add_sub_cancel_right]
  let d : Local A m :=
    { N := N, u := WilsonInfinite.shift Z u, v := WilsonInfinite.shift Z v, w := WilsonInfinite.shift Z w
      τ := WilsonInfinite.shift Z τ, K := K, r := fun e => r (e.1 + Z,e.2), p := p - Z, ε := ε, n := n, ρ := ρ, s := s
      block := hp, lump := b.shift Z
      hu := fun q e h1 h2 => (near q (e.1 + Z,e.2) h1 (hz e h2)).1
      hv := fun q e h1 h2 => (near q (e.1 + Z,e.2) h1 (hz e h2)).2.1
      hw := fun q e h1 h2 => (near q (e.1 + Z,e.2) h1 (hz e h2)).2.2.1
      hτ := fun q e h1 h2 => (near q (e.1 + Z,e.2) h1 (hz e h2)).2.2.2
      ε0 := ε0, εm := εm, nm := nm, ρm := ρm, sm := sm }
  have k := (h d).shift (-p')
  have back (x : Cell → Uni N) : WilsonInfinite.shift (-p') (step A m (WilsonInfinite.shift Z x)
      (WilsonInfinite.shift Z τ)) = step A m x τ := by
    rw [step_shift]
    funext e
    simp only [WilsonInfinite.shift,neg_add_cancel_right]
  simp only [d,back,zero_sub,neg_neg] at k
  exact ⟨_,k⟩

end
end Theory.WilsonLump
