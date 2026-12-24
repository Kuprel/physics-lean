import math.WilsonLumpBasic
import math.WilsonJetMean
import math.WilsonBumpMove

/-!
# The expansion of one block average, in the normalised norms

Three fields u, v, w which differ near one site, and a fourth field τ, are close to 1 in a region around 0. All these
data together with the size N of the matrices form the type `Local A m`, so a bound up to a constant on this type
holds for all sizes. The block averages of u, v, w in the frame of τ form a jet for each line near 0, and its linear
part is the mean over the block of the sums over the links of a line (`step_jet`). The linear parts of the transports
to the members of the block cancel. The old module `WilsonBumpStep` contains the same for the Frobenius norm and for
matrices of one size.
-/

set_option autoImplicit false

namespace Theory.WilsonLump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonUnder Theory.WilsonJet
open Theory.WilsonBump hiding level level_zero
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel
open scoped Matrix BigOperators
noncomputable section

variable [Extra]

/-- Three fields of unitary matrices of any size with a small change near a site of the block of 0, and a fourth field.
All of them are close to 1 in a region around 0. -/
structure Local (A : Finset Axis) (m : ℕ) where
  N : Type
  [fin : Fintype N]
  [dec : DecidableEq N]
  [non : Nonempty N]
  u : Cell → Uni N
  v : Cell → Uni N
  w : Cell → Uni N
  τ : Cell → Uni N
  K : Matrix N N ℂ
  r : Cell → ℝ
  p : Axis → ℤ
  ε : ℕ → ℝ
  n : ℕ → ℝ
  ρ : ℕ → ℝ
  s : ℕ → ℝ
  block : p ∈ brick A m
  lump : Lump A p u v w K r n ρ s
  hu : ∀ q, ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → level q ((u e : Matrix N N ℂ) - 1) ≤ ε q
  hv : ∀ q, ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → level q ((v e : Matrix N N ℂ) - 1) ≤ ε q
  hw : ∀ q, ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → level q ((w e : Matrix N N ℂ) - 1) ≤ ε q
  hτ : ∀ q, ∀ e : Cell, e.2 ∈ A → e.1 ∈ brick A (8*m+4) → level q ((τ e : Matrix N N ℂ) - 1) ≤ ε q
  ε0 : ∀ q, 0 ≤ ε q
  εm : Monotone ε
  nm : Monotone n
  ρm : Monotone ρ
  sm : Monotone s

attribute [instance] Local.fin Local.dec Local.non

variable {A : Finset Axis} {m : ℕ}

/-- The sizes of the errors. -/
def sizes (A : Finset Axis) (m : ℕ) : Scale (Local A m) Local.N where
  K := fun d => d.K
  ε := fun d => d.ε
  w := fun d q => d.n q + d.ρ q
  ρ := fun d => d.ρ
  s := fun d => d.s
  skew := fun d => d.lump.skew
  ε0 := fun d => d.ε0
  w0 := fun d q => add_nonneg (d.lump.n0 q) (d.lump.ρ0 q)
  ρ0 := fun d => d.lump.ρ0
  s0 := fun d => d.lump.s0
  εm := fun d => d.εm
  wm := fun d => d.nm.add d.ρm
  ρm := fun d => d.ρm
  sm := fun d => d.sm
  ρw := fun d q => le_add_of_nonneg_left (d.lump.n0 q)

/-- The three matrices on a link. -/
def trio (e : Cell) (d : Local A m) : Uni d.N × Uni d.N × Uni d.N := (d.u e,d.v e,d.w e)

/-- The linear part for a link. -/
def tilt (e : Cell) (d : Local A m) : Lin d.N := lin (trio e) (fun d => d.K) (fun d => d.r e) d

theorem trio_jet {e : Cell} (h1 : e.2 ∈ A) (h2 : e.1 ∈ brick A (8*m+4)) : Jet (sizes A m) (trio e) (tilt e) := by
  refine Jet.edge (A := sizes A m) (E := trio e) (r := fun d : Local A m => d.r e)
    (Under.of_le fun d q => d.hu q e h1 h2) (Under.of_le fun d q => d.hv q e h1 h2)
    (Under.of_le fun d q => d.hw q e h1 h2) (Under.of_le fun d q => ?_) (Under.of_le fun d q => ?_)
    (Under.of_le fun d q => ?_) (Under.of_le fun d q => d.lump.second_le q h1)
  · exact (level_smul q d.K _).trans ((d.lump.first_le q h1).trans (le_add_of_nonneg_right (d.lump.ρ0 q)))
  · exact (le_add_of_nonneg_right (level_nonneg _ _)).trans (d.lump.rest_le q h1)
  · exact (le_add_of_nonneg_left (level_nonneg _ _)).trans (d.lump.rest_le q h1)

/-! ## Paths -/

/-- A family of transports along links from a subgroup is in this subgroup. The transport is computed first in the free
group of all links. -/
theorem way_family {D : Type*} {H : D → Type} [∀ d, Group (H d)] (S : Subgroup (∀ d, H d)) {x : Cell → ∀ d, H d}
    {lo hi v b : Axis → ℤ} (h : ∀ e, Within lo hi e → x e ∈ S) (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + b)
    (k' : v + b ≤ hi) : (fun d => way (fun e => x e d) v b) ∈ S := by
  have q := WilsonTriple.way_mem (S.comap (FreeGroup.lift x)) (x := FreeGroup.of)
    (fun e he => by rw [Subgroup.mem_comap,FreeGroup.lift_apply_of]; exact h e he) a a' k k'
  rw [Subgroup.mem_comap] at q
  convert q using 1
  funext d
  have t := way_map FreeGroup.of v ((Pi.evalMonoidHom H d).comp (FreeGroup.lift x)) b
  simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,Pi.evalMonoidHom_apply] at t
  exact t.symm

theorem way_trio {N : Type} [Fintype N] [DecidableEq N] (x y z : Cell → Uni N) (v b : Axis → ℤ) :
    way (fun e => (x e,y e,z e)) v b = (way x v b,way y v b,way z v b) := by
  have h1 := way_map (fun e => (x e,y e,z e)) v (MonoidHom.fst _ _) b
  have h2 := way_map (fun e => (x e,y e,z e)) v (MonoidHom.snd _ _) b
  have h3 := way_map (fun e => (y e,z e)) v (MonoidHom.fst _ _) b
  have h4 := way_map (fun e => (y e,z e)) v (MonoidHom.snd _ _) b
  exact Prod.ext h1 (h2.trans (Prod.ext h3 h4))

variable {lo hi : Axis → ℤ}

theorem path_jet (h : ∀ e, Within lo hi e → e.2 ∈ A ∧ e.1 ∈ brick A (8*m+4)) {v b : Axis → ℤ}
    (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + b) (k' : v + b ≤ hi) :
    ∃ L, Jet (sizes A m) (fun d => (way d.u v b,way d.v v b,way d.w v b)) L := by
  have q := way_family (jets (sizes A m)) (x := trio) (fun e he => ⟨_,trio_jet (h e he).1 (h e he).2⟩) a a' k k'
  simp only [trio,way_trio] at q
  exact q

theorem path_still (h : ∀ e, Within lo hi e → e.2 ∈ A ∧ e.1 ∈ brick A (8*m+4)) {v b : Axis → ℤ}
    (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + b) (k' : v + b ≤ hi) :
    Jet (sizes A m) (fun d => (way d.τ v b,way d.τ v b,way d.τ v b)) fun _ => 0 := by
  have q := way_family (still (sizes A m)) (x := fun e d => (d.τ e,d.τ e,d.τ e))
    (fun e he => Jet.same (Under.of_le fun d q => d.hτ q e (h e he).1 (h e he).2)) a a' k k'
  simp only [way_trio] at q
  exact q

theorem leg_jet {v : Axis → ℤ} {c : Axis} (n : ℕ) (h : ∀ k < n, c ∈ A ∧ v + (k:ℤ) • unit c ∈ brick A (8*m+4)) :
    Jet (sizes A m) (fun d => (leg d.u v c n,leg d.v v c n,leg d.w v c n))
      fun d => ∑ k ∈ range n, tilt (v + (k:ℤ) • unit c,c) d := by
  induction n with
  | zero => exact Jet.one
  | succ n ih =>
    have a := (ih fun k hk => h k (by omega)).mul
      (trio_jet (e := (v + (n:ℤ) • unit c,c)) (h n (by omega)).1 (h n (by omega)).2)
    simp only [Nat.cast_succ,leg_succ,sum_range_succ]
    exact a

/-- **The expansion of a block average.** Its linear part is the mean over the block of the sums of the linear parts
of the links of a line. -/
theorem step_jet {y : Axis → ℤ} (hy : y ∈ brick A 2) {c : Axis} (hc : c ∈ A) :
    Jet (sizes A m) (fun d => (step A m d.u d.τ (y,c),step A m d.v d.τ (y,c),step A m d.w d.τ (y,c)))
      fun d => 𝔼 b ∈ brick A m, ∑ k ∈ range (2*m+1), tilt (wide m • y + b + (k:ℤ) • unit c,c) d := by
  have hr (e : Cell) (h : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m) e) :
      e.2 ∈ A ∧ e.1 ∈ brick A (8*m+4) := reach hy hc h
  have p0 (b : Axis → ℤ) (hb : b ∈ brick A m) : ∃ L, Jet (sizes A m) (fun d =>
      (way d.u (wide m • y) b,way d.v (wide m • y) b,way d.w (wide m • y) b)) L := by
    obtain ⟨⟨⟨a,a'⟩,k,k'⟩,-⟩ := strand_box (y := y) hb c
    exact path_jet hr a a' k k'
  have p1 (b : Axis → ℤ) (hb : b ∈ brick A m) : ∃ L, Jet (sizes A m) (fun d => (way d.u (wide m • (y + unit c)) b,
      way d.v (wide m • (y + unit c)) b,way d.w (wide m • (y + unit c)) b)) L := by
    obtain ⟨-,⟨a,a'⟩,k,k'⟩ := strand_box (y := y) hb c
    exact path_jet hr a a' k k'
  choose! L0 h0 using p0
  choose! L1 h1 using p1
  let T (b : Axis → ℤ) (d : Local A m) : Lin d.N := ∑ k ∈ range (2*m+1), tilt (wide m • y + b + (k:ℤ) • unit c,c) d
  have hT (b : Axis → ℤ) (hb : b ∈ brick A m) : Jet (sizes A m) (fun d => (leg d.u (wide m • y + b) c (wide m),
      leg d.v (wide m • y + b) c (wide m),leg d.w (wide m • y + b) c (wide m))) (T b) := by
    have e : wide m = ((2*m+1 : ℕ) : ℤ) := by simp [wide]
    rw [e]
    exact leg_jet (2*m+1) fun k hk => by
      have a := hr _ (lane_within (y := y) hb hc hk)
      rw [e] at a
      exact a
  have knitted := Jet.mid (A := sizes A m) (s := brick A m) (o := 0) zero_brick
    fun b hb => ((h0 b hb).mul (hT b hb)).mul (h1 b hb).inv
  have t0 := Jet.mid (A := sizes A m) (s := brick A m) (o := 0) zero_brick
    fun b hb => ((h0 b hb).mul Jet.one).mul (path_still hr (strand_box (y := y) hb c).1.1.1
      (strand_box (y := y) hb c).1.1.2 (strand_box (y := y) hb c).1.2.1 (strand_box (y := y) hb c).1.2.2).inv
  have t1 := Jet.mid (A := sizes A m) (s := brick A m) (o := 0) zero_brick
    fun b hb => ((h1 b hb).mul Jet.one).mul (path_still hr (strand_box (y := y) hb c).2.1.1
      (strand_box (y := y) hb c).2.1.2 (strand_box (y := y) hb c).2.2.1 (strand_box (y := y) hb c).2.2.2).inv
  have all := (t0.inv.mul knitted).mul t1
  have el : (fun d => -(𝔼 b ∈ brick A m, (L0 b d + 0 + -0)) + 𝔼 b ∈ brick A m, (L0 b d + T b d + -L1 b d) +
      𝔼 b ∈ brick A m, (L1 b d + 0 + -0)) = fun d => 𝔼 b ∈ brick A m, T b d := by
    funext d
    simp only [neg_zero,add_zero,expect_add_distrib,expect_neg_distrib]
    abel
  rw [el] at all
  have ee (d : Local A m) (x : Cell → Uni d.N) : step A m x d.τ (y,c) = (tie A m x d.τ (fun _ => 1) y)⁻¹ *
      knit A m x (y,c) * tie A m x d.τ (fun _ => 1) (y + unit c) := step_apply ..
  simp only [ee]
  exact all

/-! ## The linear part -/

/-- The linear part of a block average, component by component. -/
theorem tilt_coarse (d : Local A m) (z : Cell) :
    𝔼 b ∈ brick A m, ∑ k ∈ range (2*m+1), tilt (wide m • z.1 + b + (k:ℤ) • unit z.2,z.2) d =
      (coarse A m d.r z,
        coarse A m (fun e => (d.v e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ)) z,
        coarse A m (fun e => (d.w e : Matrix d.N d.N ℂ) - (d.u e : Matrix d.N d.N ℂ)) z,
        coarse A m (fun e => (d.v e : Matrix d.N d.N ℂ) + (d.w e : Matrix d.N d.N ℂ) -
          (2:ℝ) • (d.u e : Matrix d.N d.N ℂ) - (d.r e • d.K) * (d.r e • d.K)) z) := by
  rw [← WilsonTriple.mean4_eq (brick A m) (fun b (_ : Unit) => ∑ k ∈ range (2*m+1),
    tilt (wide m • z.1 + b + (k:ℤ) • unit z.2,z.2) d) ()]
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

end
end Theory.WilsonLump
