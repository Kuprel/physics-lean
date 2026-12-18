import math.ZonalDerivatives

/-!
# From the Legendre equation to a tangent frame

For a normalized zonal kernel with a differentiable finite Gram
factorization, apply the three infinitesimal rotations to each feature.
The Legendre differential equation identifies the resulting Gram kernel
up to the positive eigenvalue. No averaging over rotations is required
for this step.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section

def turn (x : Vec) : Fin 3 → Vec :=
  ![![0,-x 2,x 1],![x 2,0,-x 0],![-x 1,x 0,0]]

theorem turn_orth (x : Dir) (j : Fin 3) : orth x (turn x.val j) := by
  fin_cases j <;> simp [orth,dp,turn,Fin.sum_univ_succ] <;> ring

theorem cancel (x : Vec) : ∑ j, x j • turn x j = 0 := by
  ext i
  fin_cases i <;> simp [turn,Fin.sum_univ_succ] <;> ring

theorem turn_trace (x y : Vec) : ∑ j, dp (turn x j) (turn y j) = 2 * dp x y := by
  simp [turn,dp,Fin.sum_univ_succ]
  ring

theorem turn_cross (x y : Dir) :
    ∑ j, dp x.val (turn y.val j) * dp (turn x.val j) y.val = (dp x.val y.val)^2 - 1 := by
  calc
    _ = (dp x.val y.val)^2 - dp x.val x.val * dp y.val y.val := by
      simp [turn,dp,Fin.sum_univ_succ]
      ring
    _ = _ := by rw [dp_self,dp_self,one_mul]

def angular (D : Vec → Vec →L[ℝ] ℝ) (x : Dir) : Vec :=
  fun j => D x.val (turn x.val j)

theorem tangent (D : Vec → Vec →L[ℝ] ℝ) (x : Dir) : orth x (angular D x) := by
  have e := congrArg (D x.val) (cancel x.val)
  simpa only [orth,dp,angular,map_sum,map_smul,smul_eq_mul,map_zero] using e

structure Zonal (p q r : ℝ → ℝ) (l : ℝ) : Prop where
  value : p 1 = 1
  pos : 0 < l
  first : ∀ t, HasDerivAt p (q t) t
  second : ∀ t, HasDerivAt q (r t) t
  ode : ∀ t, (t^2-1)*r t + 2*t*q t = l*p t

variable {ι : Type*} [Fintype ι] {p q r : ℝ → ℝ} {l : ℝ}
    {f : ι → Vec → ℝ} {D : ι → Vec → Vec →L[ℝ] ℝ}

theorem angular_sum (h : Features p f D) (z : Zonal p q r l) (x y : Dir) :
    ∑ i, dp (angular (D i) x) (angular (D i) y) = l*p (dp x.val y.val) := by
  change ∑ i, ∑ j, D i x.val (turn x.val j) * D i y.val (turn y.val j) = _
  rw [Finset.sum_comm]
  simp_rw [h.mixed z.first z.second (turn_orth x _) (turn_orth y _),mul_assoc (r _)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,turn_cross,turn_trace,← z.ode]
  ring

def normal (l : ℝ) (D : Vec → Vec →L[ℝ] ℝ) (x : Dir) : Vec :=
  fun j => (angular D x j)/Real.sqrt l

theorem normal_orth (l : ℝ) (D : Vec → Vec →L[ℝ] ℝ) (x : Dir) : orth x (normal l D x) := by
  unfold orth dp normal
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,show ∑ j, x.val j * angular D x j = 0 from tangent D x,zero_div]

theorem normal_gram (h : Features p f D) (z : Zonal p q r l) (x y : Dir) :
    ∑ i, dp (normal l (D i) x) (normal l (D i) y) = p (dp x.val y.val) := by
  have eq (i) : dp (normal l (D i) x) (normal l (D i) y) =
      dp (angular (D i) x) (angular (D i) y)/l := by
    unfold dp normal
    simp_rw [div_mul_div_comm,← pow_two (Real.sqrt l),Real.sq_sqrt z.pos.le]
    rw [Finset.sum_div]
  simp_rw [eq]
  rw [← Finset.sum_div,angular_sum h z,mul_div_cancel_left₀ _ z.pos.ne']

theorem zonal_score (h : Features p f D) (z : Zonal p q r l)
    {m n : ℕ} {a : Fin m → Dir} {b : Fin n → Dir} {F : Table m n →ₗ[ℝ] ℝ}
    (best : Best F a b) :
    |F (fun i j => p (dots a b i j))| ≤ F (dots a b) := by
  have hs (x : Dir) : ∑ i, sq (normal l (D i) x) = 1 := by
    unfold sq
    rw [normal_gram h z,dp_self,z.value]
  have g := frame best (fun i => normal l (D i)) (fun i => normal_orth _ _) hs
  simp_rw [normal_gram h z] at g
  exact g
end
end Theory.TangentScore
