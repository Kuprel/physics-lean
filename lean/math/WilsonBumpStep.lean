import math.WilsonBumpSum
import math.WilsonBumpJet

/-!
# The expansion of one block average

Three fields u, v, w which differ near one site, and a fourth field τ, are close to 1 in a region
around 0. Then the block averages of u, v, w in the frame of τ form a jet for each line near 0, and
its linear part is the mean over the block of the sums over the links of a line (`step_jet`). The
linear parts of the transports to the members of the block cancel.
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonTriple Theory.WilsonUpTo
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra]

/-- Three fields with a small change near a site of the block of 0, and a fourth field. All of them
are close to 1 in a region around 0. -/
structure Local (A : Finset Axis) (m : ℕ) (N : Type) [Fintype N] [DecidableEq N] (B : ℝ) where
  u : Cell → Uni N
  v : Cell → Uni N
  w : Cell → Uni N
  τ : Cell → Uni N
  K : Matrix N N ℂ
  r : Cell → ℝ
  p : Axis → ℤ
  ε : ℝ
  n : ℝ
  ρ : ℝ
  s : ℝ
  block : p ∈ brick A m
  bump : Bump A p u v w K r n ρ s
  hu : ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → ‖(u e : Matrix N N ℂ) - 1‖ ≤ ε
  hv : ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → ‖(v e : Matrix N N ℂ) - 1‖ ≤ ε
  hw : ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → ‖(w e : Matrix N N ℂ) - 1‖ ≤ ε
  hτ : ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → ‖(τ e : Matrix N N ℂ) - 1‖ ≤ ε
  ε0 : 0 ≤ ε
  ε1 : ε ≤ B
  n1 : n ≤ B
  ρ1 : ρ ≤ B

variable {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ} {B : ℝ}

/-- The sizes of the errors. -/
def sizes (A : Finset Axis) (m : ℕ) (N : Type) [Fintype N] [DecidableEq N] (B0 : 0 ≤ B) :
    Scale (Local A m N B) N where
  K := fun d => d.K
  ε := fun d => d.ε
  w := fun d => d.n + d.ρ
  ρ := fun d => d.ρ
  s := fun d => d.s
  skew := fun d => d.bump.skew
  ε0 := fun d => d.ε0
  w0 := fun d => add_nonneg d.bump.n0 d.bump.ρ0
  ρ0 := fun d => d.bump.ρ0
  s0 := fun d => d.bump.s0
  bound := 2*B+1
  bound0 := by positivity
  ε1 := fun d => by linarith [d.ε1]
  w1 := fun d => by linarith [d.n1,d.ρ1]
  ρ1 := fun d => by nlinarith [d.bump.n0,d.bump.ρ0,mul_nonneg B0 (add_nonneg d.bump.n0 d.bump.ρ0)]

/-- The three matrices on a link. -/
def trio (e : Cell) (d : Local A m N B) : Uni N × Uni N × Uni N := (d.u e,d.v e,d.w e)

/-- The linear part for a link. -/
def tilt (e : Cell) : Local A m N B → Lin N := lin (trio e) (fun d => d.K) fun d => d.r e

variable (B0 : 0 ≤ B)

theorem trio_jet {e : Cell} (h1 : e.2 ∈ A) (h2 : e.1 ∈ brick A (8*m+4)) :
    Jet (sizes A m N B0) (trio e) (tilt e) := by
  refine Jet.edge (UpTo.of_le fun d => d.hu e h1 h2) (UpTo.of_le fun d => d.hv e h1 h2)
    (UpTo.of_le fun d => d.hw e h1 h2) (UpTo.of_le fun d => ?_) (UpTo.of_le fun d => ?_)
    (UpTo.of_le fun d => ?_) (UpTo.of_le fun d => d.bump.second_le h1)
  · exact (d.bump.first_le h1).trans (le_add_of_nonneg_right d.bump.ρ0)
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (d.bump.rest_le h1)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (d.bump.rest_le h1)

theorem way_trio (v b : Axis → ℤ) : way (fun e => (trio e : Local A m N B → _)) v b =
    fun d => (way d.u v b,way d.v v b,way d.w v b) := by
  funext d
  have a := way_map (fun e => (trio e : Local A m N B → _)) v (Pi.evalMonoidHom _ d) b
  have a1 := way_map (fun e => trio e d) v (MonoidHom.fst _ _) b
  have a2 := way_map (fun e => trio e d) v (MonoidHom.snd _ _) b
  have a3 := way_map (fun e => (trio e d).2) v (MonoidHom.fst _ _) b
  have a4 := way_map (fun e => (trio e d).2) v (MonoidHom.snd _ _) b
  refine a.trans (Prod.ext a1 (a2.trans (Prod.ext a3 a4)))

/-- The matrices of the fourth field. -/
def rest (e : Cell) (d : Local A m N B) : Uni N × Uni N × Uni N := (d.τ e,d.τ e,d.τ e)

theorem way_rest (v b : Axis → ℤ) : way (fun e => (rest e : Local A m N B → _)) v b =
    fun d => (way d.τ v b,way d.τ v b,way d.τ v b) := by
  funext d
  have a := way_map (fun e => (rest e : Local A m N B → _)) v (Pi.evalMonoidHom _ d) b
  have a1 := way_map (fun e => rest e d) v (MonoidHom.fst _ _) b
  have a2 := way_map (fun e => rest e d) v (MonoidHom.snd _ _) b
  have a3 := way_map (fun e => (rest e d).2) v (MonoidHom.fst _ _) b
  have a4 := way_map (fun e => (rest e d).2) v (MonoidHom.snd _ _) b
  refine a.trans (Prod.ext a1 (a2.trans (Prod.ext a3 a4)))

variable {lo hi : Axis → ℤ}

theorem path_jet (h : ∀ e, Within lo hi e → e.2 ∈ A ∧ e.1 ∈ brick A (8*m+4)) {v b : Axis → ℤ}
    (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + b) (k' : v + b ≤ hi) :
    ∃ L, Jet (sizes A m N B0) (fun d => (way d.u v b,way d.v v b,way d.w v b)) L := by
  have q := way_mem (jets (sizes A m N B0)) (x := fun e => trio e)
    (fun e he => ⟨_,trio_jet B0 (h e he).1 (h e he).2⟩) a a' k k'
  rw [way_trio] at q
  exact q

theorem path_still (h : ∀ e, Within lo hi e → e.2 ∈ A ∧ e.1 ∈ brick A (8*m+4)) {v b : Axis → ℤ}
    (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + b) (k' : v + b ≤ hi) :
    Jet (sizes A m N B0) (fun d => (way d.τ v b,way d.τ v b,way d.τ v b)) fun _ => 0 := by
  have q := way_mem (still (sizes A m N B0)) (x := fun e => rest e)
    (fun e he => Jet.same (UpTo.of_le fun d => d.hτ e (h e he).1 (h e he).2)) a a' k k'
  rw [way_rest] at q
  exact q

theorem leg_jet {v : Axis → ℤ} {c : Axis} (n : ℕ)
    (h : ∀ k < n, c ∈ A ∧ v + (k:ℤ) • unit c ∈ brick A (8*m+4)) :
    Jet (sizes A m N B0) (fun d => (leg d.u v c n,leg d.v v c n,leg d.w v c n))
      fun d => ∑ k ∈ range n, tilt (v + (k:ℤ) • unit c,c) d := by
  induction n with
  | zero => exact Jet.one
  | succ n ih =>
    have a := (ih fun k hk => h k (by omega)).mul
      (trio_jet B0 (e := (v + (n:ℤ) • unit c,c)) (h n (by omega)).1 (h n (by omega)).2)
    simp only [Nat.cast_succ,leg_succ,sum_range_succ]
    exact a

/-- The ends of the paths used by a member of the average lie in the region of the average. -/
theorem strand_box {y b : Axis → ℤ} (hb : b ∈ brick A m) (c : Axis) :
    ((wide m • y - rad A m ≤ wide m • y ∧ wide m • y ≤ wide m • (y + unit c) + rad A m) ∧
      wide m • y - rad A m ≤ wide m • y + b ∧ wide m • y + b ≤ wide m • (y + unit c) + rad A m) ∧
    (wide m • y - rad A m ≤ wide m • (y + unit c) ∧
      wide m • (y + unit c) ≤ wide m • (y + unit c) + rad A m) ∧
      wide m • y - rad A m ≤ wide m • (y + unit c) + b ∧
        wide m • (y + unit c) + b ≤ wide m • (y + unit c) + rad A m := by
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
  have a2 : wide m • y ≤ wide m • (y + unit c) := by
    rw [smul_add]
    exact le_add_of_nonneg_right (zsmul_nonneg (unit_nonneg _) (wide_pos m).le)
  have a1 : wide m • y - rad A m ≤ wide m • y := sub_le_self _ r0
  have a3 : wide m • (y + unit c) ≤ wide m • (y + unit c) + rad A m := le_add_of_nonneg_right r0
  refine ⟨⟨⟨a1,a2.trans a3⟩,?_,add_le_add a2 b2⟩,⟨a1.trans a2,a3⟩,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact add_le_add_right b1 _
  · rw [sub_eq_add_neg]
    exact add_le_add a2 b1
  · exact add_le_add_right b2 _

/-- **The expansion of a block average.** Its linear part is the mean over the block of the sums of
the linear parts of the links of a line. -/
theorem step_jet {y : Axis → ℤ} (hy : y ∈ brick A 2) {c : Axis} (hc : c ∈ A) :
    Jet (sizes A m N B0) (fun d => (step A m d.u d.τ (y,c),step A m d.v d.τ (y,c),
      step A m d.w d.τ (y,c))) fun d => 𝔼 b ∈ brick A m, ∑ k ∈ range (2*m+1),
        tilt (wide m • y + b + (k:ℤ) • unit c,c) d := by
  have hr (e : Cell) (h : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m) e) :
      e.2 ∈ A ∧ e.1 ∈ brick A (8*m+4) := reach hy hc h
  have p0 (b : Axis → ℤ) (hb : b ∈ brick A m) : ∃ L, Jet (sizes A m N B0) (fun d =>
      (way d.u (wide m • y) b,way d.v (wide m • y) b,way d.w (wide m • y) b)) L := by
    obtain ⟨⟨⟨a,a'⟩,k,k'⟩,-⟩ := strand_box (y := y) hb c
    exact path_jet B0 hr a a' k k'
  have p1 (b : Axis → ℤ) (hb : b ∈ brick A m) : ∃ L, Jet (sizes A m N B0) (fun d =>
      (way d.u (wide m • (y + unit c)) b,way d.v (wide m • (y + unit c)) b,
        way d.w (wide m • (y + unit c)) b)) L := by
    obtain ⟨-,⟨a,a'⟩,k,k'⟩ := strand_box (y := y) hb c
    exact path_jet B0 hr a a' k k'
  choose! L0 h0 using p0
  choose! L1 h1 using p1
  let T (b : Axis → ℤ) (d : Local A m N B) : Lin N :=
    ∑ k ∈ range (2*m+1), tilt (wide m • y + b + (k:ℤ) • unit c,c) d
  have hT (b : Axis → ℤ) (hb : b ∈ brick A m) : Jet (sizes A m N B0) (fun d =>
      (leg d.u (wide m • y + b) c (wide m),leg d.v (wide m • y + b) c (wide m),
        leg d.w (wide m • y + b) c (wide m))) (T b) := by
    have e : wide m = ((2*m+1 : ℕ) : ℤ) := by simp [wide]
    rw [e]
    exact leg_jet B0 (2*m+1) fun k hk => by
      have a := hr _ (lane_within (y := y) hb hc hk)
      rw [e] at a
      exact a
  have knitted := Jet.mid (A := sizes A m N B0) (s := brick A m) (o := 0) zero_brick
    fun b hb => ((h0 b hb).mul (hT b hb)).mul (h1 b hb).inv
  have t0 := Jet.mid (A := sizes A m N B0) (s := brick A m) (o := 0) zero_brick
    fun b hb => ((h0 b hb).mul Jet.one).mul (path_still B0 hr (strand_box (y := y) hb c).1.1.1
      (strand_box (y := y) hb c).1.1.2 (strand_box (y := y) hb c).1.2.1
        (strand_box (y := y) hb c).1.2.2).inv
  have t1 := Jet.mid (A := sizes A m N B0) (s := brick A m) (o := 0) zero_brick
    fun b hb => ((h1 b hb).mul Jet.one).mul (path_still B0 hr (strand_box (y := y) hb c).2.1.1
      (strand_box (y := y) hb c).2.1.2 (strand_box (y := y) hb c).2.2.1
        (strand_box (y := y) hb c).2.2.2).inv
  have all := (t0.inv.mul knitted).mul t1
  have el : (fun d => -(𝔼 b ∈ brick A m, (L0 b d + 0 + -0)) +
      𝔼 b ∈ brick A m, (L0 b d + T b d + -L1 b d) + 𝔼 b ∈ brick A m, (L1 b d + 0 + -0)) =
        fun d => 𝔼 b ∈ brick A m, T b d := by
    funext d
    simp only [neg_zero,add_zero,expect_add_distrib,expect_neg_distrib]
    abel
  rw [el] at all
  let σ (x τ : Cell → Uni N) : Uni N := (tie A m x τ (fun _ => 1) y)⁻¹ * knit A m x (y,c) *
    tie A m x τ (fun _ => 1) (y + unit c)
  have ee : (fun d : Local A m N B => (step A m d.u d.τ (y,c),step A m d.v d.τ (y,c),
      step A m d.w d.τ (y,c))) = fun d => (σ d.u d.τ,σ d.v d.τ,σ d.w d.τ) := by
    funext d
    rw [step_apply,step_apply,step_apply]
  rw [ee]
  exact all

end
end Theory.WilsonBump
