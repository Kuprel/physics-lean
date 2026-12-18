import CheckIndependent
import math.WilsonHolonomy

/-!
# Uniform lower bound for the covariance matrix of all blocked plaquettes

Every smearing of the Wilson action has a strictly positive variance
per squared coefficient at a fixed scale, for every selected history
with simple gauge algebra. The block step may use correlated predictions.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

variable {A : History G} (h : A.Selected) (N p m : ℕ) (v : m < N)
  {k : ℕ} {J : Type*} [Fintype J]

theorem blocked_contrasts (s : J → Finset (Bond (A.S.side m p)))
    (small : ∀ j, (s j).card ≤ k)
    (d : Pairwise (fun i j => ¬(↑(s i) : Set (Bond (A.S.side m p))) ⊆ s j))
    (φ : J → C(Config G (A.S.side m p),ℝ))
    (u : ∀ i, ∃ t : ℝ, Contrast (YM.Wilson.prior G (A.S.side m p)) (s i) (φ i - t • 1))
    {g : C(Config G (A.S.side m p),ℝ)}
    (w : ∀ i, ∃ T, ¬(↑(s i) : Set (Bond (A.S.side m p))) ⊆ T ∧ Uses T g) (r : J → ℝ) :
    let V := fluctuations h N p m v
    exp (-(k * bondCost A m)) * ∑ i, r i ^ 2 * haarVariance (YM.Wilson.prior G (A.S.side m p)) (φ i) ≤
      V.pair ((∑ i, r i • φ i) - g) ((∑ i, r i • φ i) - g) := by
  have a := h.represents N p (m+1) v
  have y := A.levels.fits.delayed (m+1)
  have z : 0 ≤ A.β N p (m+1) := by linarith [a.band.1]
  let T := A.levels.clock.op m p
  let β := A.β N p (m+1)
  intro V
  apply transfer_variance T (A.levels.transition_mass m p β)
    (((A.rep N p (m+1)).envelope a.good).integrable _) (law_nonneg h N p (m+1) v)
    (fun W => congrFun (h.steps N p m v).1 W) (law_positive h N p m v)
  intro Q
  have b (j : J) : LocalCost (noiseLaw T β Q) (s j) (k * bondCost A m) := by
    have r : 2*β*T.kernel.penalty ≤ bondCost A m := by
      apply mul_le_mul_of_nonneg_right _ A.levels.clock.kernel.penalty_pos.le
      unfold β
      linarith [a.band.2]
    intro X Y e
    exact (noise_cost T z Q (s j) (small j) X Y e).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))) (noise_positive T β Q Y).le)
  exact weighted_floor (noise_positive T β Q) (fun i => noise_product T β Q (s i)) b d u w r

open scoped Matrix.Norms.Frobenius

def price (G : Gauge) : C(G.El,ℝ) := ⟨G.price,G.continuous_price⟩

theorem price_var_pos (a : G.Simple) : 0 < linkVariance G.probHaar (price G) := by
  by_contra b
  have e (x : G.El) : x = 1 := by
    have hx : G.price x = G.price 1 :=
      by_contra fun u => b (linkVariance_pos G.probHaar (F := price G) (x:=x) (y:=1) u)
    have k := G.chord_price x
    rw [hx,G.price_one,mul_zero,sq_eq_zero_iff,Gauge.chord] at k
    have j : 0 < Real.sqrt (G.repDim:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast G.dimPos)
    exact G.mat_injective (sub_eq_zero.mp (norm_eq_zero.mp ((div_eq_zero_iff.mp k).resolve_right j.ne')))
  obtain ⟨X,hX,Y,_,n⟩ := a.1
  have eq : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => (1 : G.Mat) := by
    ext t : 1
    obtain ⟨x,q⟩ := (G.mem_lie.mp hX) t
    rw [← q,e x,G.mat_one]
  have d : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using! hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [eq] at d
  have z := d.unique (hasDerivAt_const _ _)
  exact n (by rw [z,zero_mul,mul_zero,sub_zero])

abbrev Panel (n : Side) := YM.Lattice.Face (Per n)
def squareLinks (n : Side) : WilsonLocal.Sides (Bond n) (Panel n) :=
  WilsonLocal.grid (YM.Lattice.step (S:=Per n))

def faceAction (G : Gauge) (n : Side) (q : Panel n) : C(Config G n,ℝ) :=
  WilsonResampling.plaquette (squareLinks n) q (price G)

theorem face_eq (q : Panel c) (U : Config G c) :
    faceAction G c q U = G.price (faceValue U q) := by
  apply congrArg G.price
  simp only [faceValue, square, travel, Step.pos_read, Step.neg_read, Step.vec_neg,
    Step.vec_pos, mul_one, squareLinks,WilsonLocal.grid,WilsonLocal.Sides.face]
  congr 4 <;> abel_nf

theorem face_steps (L : 4 ∣ c.val) :
    Function.Injective (YM.Lattice.step (S:=Per c)) ∧
      ∀ i, (YM.Lattice.step i : YM.Lattice.Site c) ≠ 0 := by
  have a := Nat.le_of_dvd c.property L
  have : Fact (1 < c.val) := ⟨lt_of_lt_of_le (by decide : (1:ℕ) < 4) a⟩
  constructor
  · intro i j e
    by_contra h
    have t := congrFun e i
    simp [YM.Lattice.step,Pi.single_eq_of_ne h] at t
  intro i e
  have t := congrFun e i
  simp [YM.Lattice.step] at t

theorem prior_bond (i : Bond c) : MeasurePreserving (Function.eval i)
    (YM.Wilson.prior G c) G.probHaar :=
  measurePreserving_eval (α:=fun _ : Bond c => G.El) (fun _ => G.probHaar) i

theorem face_var (L : 4 ∣ c.val) (q : Panel c) :
    haarVariance (YM.Wilson.prior G c) (faceAction G c q) = linkVariance G.probHaar (price G) :=
  plaquette_variance (squareLinks c) q G.probHaar (YM.Wilson.prior G c) prior_bond
    (grid_regular _ (face_steps L).2 _) (price G)

def faceFloor (A : History G) (m : ℕ) :=
  exp (-(4 * bondCost A m)) * linkVariance G.probHaar (price G)

theorem floor_positive (s : G.Simple) : 0 < faceFloor A m :=
  mul_pos (exp_pos _) (price_var_pos s)

/-- Uniform over all signed smearings at a fixed blocking level. -/
theorem face_matrix (r : Panel (A.S.side m p) → ℝ) :
    let V := fluctuations h N p m v
    let F := ∑ i, r i • faceAction G (A.S.side m p) i
    faceFloor A m * ∑ i, r i ^ 2 ≤ V.pair F F := by
  let n := A.S.side m p
  let L := A.S.side_four m p
  let S := squareLinks n
  have d : Pairwise (fun i j => ¬(S.links i : Set (Bond n)) ⊆ S.links j) :=
    grid_incomparable _ (face_steps L).1
  have b (i : Panel n) : ∃ t : ℝ, Contrast (YM.Wilson.prior G n) (S.links i)
      (faceAction G n i - t • 1) :=
    ⟨_,plaquette_contrast S i G.probHaar (YM.Wilson.prior G n) prior_bond
      (grid_regular _ (face_steps L).2 _) (price G)⟩
  have w (i : Panel n) : ∃ T, ¬(S.links i : Set (Bond n)) ⊆ T ∧
      Uses T (0 : C(Config G n,ℝ)) := by
    refine ⟨∅,fun a => ?_,fun _ _ _ => rfl⟩
    exact a (show S.a i ∈ (S.links i : Set (Bond n)) by simp [WilsonLocal.Sides.links])
  have q := blocked_contrasts h N p m v S.links S.four d (faceAction G n) b w r
  intro V F
  simp only [n,sub_zero,face_var L,← Finset.sum_mul,Nat.cast_ofNat] at q
  rw [faceFloor,mul_assoc,mul_comm _ (∑ i, r i ^ 2)]
  exact q

def totalAction (G : Gauge) (c : Side) : C(Config G c,ℝ) := ⟨_,energy_cont⟩

theorem total_eq : totalAction G c = ∑ i, faceAction G c i := by
  ext U
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (face_eq _ _).symm

theorem total_lower :
    let V := fluctuations h N p m v
    let H := totalAction G (A.S.side m p)
    faceFloor A m * Fintype.card (Panel (A.S.side m p)) ≤ V.pair H H := by
  simpa only [one_smul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,total_eq]
    using face_matrix h N p m v (fun _ => 1)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.face_matrix
#print axioms WilsonPublicCheck.Blocking.total_lower
#print axioms WilsonPublicCheck.Blocking.floor_positive
