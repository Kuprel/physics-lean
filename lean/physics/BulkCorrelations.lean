import math.BulkCorrelations
import physics.SmearFourth

/-!
# Uniform bulk estimates on test functions

A lattice smearing carries its cell area in its coefficients. Bounded
densities of bounded L¹ norm include fixed smooth compactly supported
profiles and all their translates. The estimates allow powers of any
degree at either end.
-/
namespace Theory.BulkCorrelations
open QuarticLattice MassiveGreen StableTilt PolynomialComparison QuadraticTilt
open Real Finset PowerClustering
open SmearFourth (E Weak)
noncomputable section
variable {n : ℕ} {t M R : ℝ} {f g : Site n → ℝ}

def model (n : ℕ) (ht : Weak t) : Model n :=
  ⟨1,t,PositiveSmear.w n,zero_lt_one,ht.1.le,PositiveSmear.wp⟩

theorem read (ht : Weak t) (F : Space n → ℝ) :
    A (model n ht) 0 F = E t F := LatticeSkeleton.original (model n ht) F

theorem pair (ht : Weak t) (i j : Site n) : (model n ht).D i j 0 = PositiveSmear.D t i j :=
  read ht (SecondGriffiths.pair i j)

theorem variance (ht : Weak t) (h : Sample M f) :
    form (model n ht) f f ≤ M*(M+M) := by
  have a (i : Site n) : ∑ j, (model n ht).D i j 0 * f j ≤ M+M := by
    have b := UniformClustering.trial le_rfl ht.1.le ht.2.1 (PositiveSmear.wp (n := n))
      (fun _ => le_rfl)
    have x (j : Site n) : (model n ht).D i j 0 * f j ≤
        M*spacing n^2 * green 1 i j + f j := by
      rw [pair]
      have q : TorusDecay.u i j ≤ 1 := exp_le_one_iff.mpr (by
        linarith only [TorusDecay.positive i j] : -TorusDecay.dist i j / 16 ≤ 0)
      have p : PositiveSmear.D t i j ≤ green 1 i j + 1 :=
        (b.upper i j).trans (add_le_add_right q _)
      linarith only [mul_le_mul_of_nonneg_right p (h.pos j),
        mul_le_mul_of_nonneg_left (h.cell j) (nonneg zero_lt_one i j)]
    have u := sum_le_sum (s := univ) (fun j _ => x j)
    have q := MassiveGreen.mass zero_lt_one i
    rw [one_mul] at q
    rw [sum_add_distrib,← mul_sum,mul_assoc,q,mul_one] at u
    exact u.trans (add_le_add_right h.total _)
  have q := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (a i) (h.pos i)
  rw [← sum_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_right h.total (add_nonneg h.nn h.nn))

theorem decay (ht : Weak t) (h : Sample M f) (u : Sample M g)
    (p : 1 ≤ R) (s : Apart R f g) :
    form (model n ht) f g ≤ M*(110657 * exp (-R/16)*M) := by
  let C := 110657 * exp (-R/16)
  have c : 0 ≤ C := by unfold C; positivity
  have y (i j : Site n) : f i*((model n ht).D i j 0*g j) ≤ f i*(C*g j) := by
    by_cases b : f i = 0
    · simp [b]
    by_cases d : g j = 0
    · simp [d]
    have e := s i j b d
    rw [pair]
    have q := UniformClustering.time le_rfl ht.1.le ht.2.1 PositiveSmear.wp
      (fun _ => le_rfl) i j (p.trans e)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (q.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [e])) (by norm_num)))
        (u.pos j)) (h.pos i)
  unfold form
  have v := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => y i j
  simp only [← mul_sum,← sum_mul] at v
  exact v.trans (mul_le_mul h.total (mul_le_mul_of_nonneg_left u.total c)
    (mul_nonneg c (sum_nonneg (fun i _ => u.pos i))) h.nn)

theorem powers (ht : Weak t) (h : Sample M f) (k : ℕ) :
    E t (fun x => X f x^k) ≤ gauss (M*(M+M)) k := by
  rw [← read ht]
  exact moments (model n ht) h.pos (variance ht h) k le_rfl

theorem uniform (ht : Weak t) (h : Sample M f) (u : Sample M g)
    (p : 1 ≤ R) (s : Apart R f g) (k l : ℕ) :
    0 ≤ covariance t f g k l ∧
    covariance t f g k l ≤ (coeff (M*(M+M)) l k * M^2 * 110657)*exp (-R/16) := by
  have q : covariance t f g k l = corr (model n ht) 0 f g k l := by
    simp only [covariance,corr,read ht]
  rw [q]
  refine ⟨PowerClustering.positive _ h.pos u.pos k l le_rfl,
    (cluster _ h.pos u.pos (variance ht h) (variance ht u) k l le_rfl).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (decay ht h u p s)
    (coeff_pos (mul_nonneg h.nn (add_nonneg h.nn h.nn)) l k)).trans_eq (by ring)

end
end Theory.BulkCorrelations
