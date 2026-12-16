import FromAxioms.SlabContraction

/-!
# Bounded approximations of a scalar insertion

Clipping an observable at a finite height respects the null ideal of
the bulk state and time reflection. All moments exist on the bulk
algebra. This gives an error bound of every inverse power of the height.
-/
namespace FromAxioms.SlabCutoff
open QuarticLattice QuarticGibbs BulkState BulkSymmetry SlabContraction
open ForwardShift Filter MeasureTheory
open BulkTransport (Agree)
open SmearFourth (Weak)
noncomputable section
variable {t R : ℝ} (ht : Weak t) (p : 0 < R) {x y : algebra ht}

def cap (R a : ℝ) := max (-R) (min a R)

theorem lipschitz (R a b : ℝ) : |cap R a-cap R b| ≤ |a-b| := by
  have q := (LipschitzWith.id.min_const R).const_max (-R)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,cap,id_eq] using q.dist_le_mul a b

include p in
theorem abs_cap (a : ℝ) : |cap R a| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [p]) (min_le_right _ _)⟩

include p in
theorem error (a : ℝ) (k : ℕ) : R^k * |cap R a - a| ≤ |a|^(k+1) := by
  rw [pow_succ]
  rcases le_total |a| R with h|h
  · obtain ⟨u,v⟩ := abs_le.mp h
    rw [cap,min_eq_left v,max_eq_right u,sub_self,abs_zero,mul_zero]
    positivity
  refine mul_le_mul (pow_le_pow_left₀ p.le h k) ?_ (abs_nonneg _) (by positivity)
  rw [cap]
  rcases le_total a (-R) with q|q
  · rw [max_eq_left ((min_le_left _ _).trans q),abs_of_nonneg (sub_nonneg.mpr q),
      abs_of_nonpos (by linarith only [p,q] : a ≤ 0)]
    linarith only [p]
  rw [max_eq_right (le_min q (by linarith only [p]))]
  by_cases u : a ≤ R
  · rw [min_eq_left u,sub_self,abs_zero]; exact abs_nonneg _
  rw [min_eq_right (le_of_not_ge u),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge u)),
    abs_of_pos (p.trans (lt_of_not_ge u))]
  linarith only [p]

def cut (p : 0 < R) (x : algebra ht) : algebra ht := by
  let f (n : ℕ) (z : Space n) := cap R (x.val n z)
  have a (n : ℕ) : StableTilt.Observable (law n 1) (f n) := by
    have c := (obs ht x n).cont
    have d : Continuous (f n) := continuous_const.max (c.min continuous_const)
    refine ⟨d,fun _ _ => (memLp_const R).mono' d.aestronglyMeasurable ?_⟩
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_cap p _
  refine ⟨f,show Good t f from ⟨a,fun k => ⟨(R^k)^2,fun n => ?_⟩⟩⟩
  have s := (grid n 1).stable
  rw [← HermiteResponse.const s ht.1.le ((R^k)^2)]
  apply HermiteResponse.mono s ht.1.le (((a n).pow k).pow 2) (StableTilt.Observable.const _ _)
  intro z
  rw [← sq_abs,abs_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (abs_cap p _) k) 2

theorem cap_local (h : Local ht x) : Local ht (cut ht p x) := by
  intro w a
  filter_upwards [h w a] with n hn
  obtain ⟨F,b,e⟩ := hn
  exact ⟨fun z => cap R (F z),measurable_const.max (b.min measurable_const),
    fun z => congrArg (cap R) (e z)⟩

theorem null (a : Agree ht x y) : state ht ((x-y)^2) = 0 := by
  rw [sq,sub_mul,map_sub,a,sub_self]

theorem move (g : Motion) (a : Agree ht x y) :
    Agree ht (Motion.act ht g x) (Motion.act ht g y) := by
  apply BulkTransport.replace
  rw [← map_sub,← Motion.pow,Motion.state_eq,null ht a]

theorem cut_agree (a : Agree ht x y) : Agree ht (cut ht p x) (cut ht p y) := by
  apply BulkTransport.replace
  refine le_antisymm ((BulkDistribution.mono ht (G := (x-y)^2) ?_).trans_eq (null ht a))
    (BulkState.positive ht _)
  intro n z
  change (cap R (x.val n z)-cap R (y.val n z))^2 ≤ (x.val n z-y.val n z)^2
  rw [← sq_abs,← sq_abs (x.val n z-y.val n z)]
  exact pow_le_pow_left₀ (abs_nonneg _) (lipschitz R _ _) 2

def normalized (p : 0 < R) (x : algebra ht) := R⁻¹ • cut ht p x

theorem unit (x : algebra ht) : UnitBound ht (normalized ht p x) := by
  intro n z
  change |R⁻¹ * cap R (x.val n z)| ≤ 1
  rw [abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one]
  exact abs_cap p _

theorem reverse {v : Clock} (a : Agree ht (T ht v (Motion.act ht mirror y)) x) :
    Agree ht (T ht v (Motion.act ht mirror (normalized ht p y))) (normalized ht p x) := by
  intro G
  rw [normalized,normalized,map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,
    map_smul,map_smul]
  exact congrArg (R⁻¹ • ·) (cut_agree ht p a G)

theorem tail (x : algebra ht) (k : ℕ) :
    (R^k)^2 * state ht ((cut ht p x - x)^2) ≤ state ht ((x^(k+1))^2) := by
  rw [← smul_eq_mul,← map_smul]
  apply BulkDistribution.mono
  intro n z
  change (R^k)^2 * (cap R (x.val n z)-x.val n z)^2 ≤ ((x.val n z)^(k+1))^2
  rw [← mul_pow,← sq_abs,abs_mul,abs_of_nonneg (pow_nonneg p.le k),
    ← sq_abs ((x.val n z)^(k+1)),abs_pow]
  exact pow_le_pow_left₀ (by positivity) (error p _ _) 2

theorem product (g l : Motion) (x y : algebra ht) :
    state ht ((Motion.act ht g x * Motion.act ht l y)^2) ≤
    state ht ((x^2)^2)+state ht ((y^2)^2) := by
  have h := BulkState.positive ht ((Motion.act ht g x)^2-(Motion.act ht l y)^2)
  rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add] at h
  rw [mul_pow]
  have a := BulkState.positive ht ((Motion.act ht g x)^2)
  have b := BulkState.positive ht ((Motion.act ht l y)^2)
  rw [← Motion.state_eq ht g ((x^2)^2),← Motion.state_eq ht l ((y^2)^2)]
  simp only [Motion.pow]
  linarith only [h,a,b]

def factor (x y z : algebra ht) (k : ℕ) :=
  Real.sqrt (state ht ((x^(k+1))^2)*(state ht ((y^2)^2)+state ht ((z^2)^2)))

theorem uniform (x y z : algebra ht) (k : ℕ) (g l : Motion) :
    R^k * |state ht (cut ht p x * (Motion.act ht g y * Motion.act ht l z)) -
      state ht (x * (Motion.act ht g y * Motion.act ht l z))| ≤ factor ht x y z k := by
  rw [← map_sub,← sub_mul]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left (BulkDistribution.cs ht _ _) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (tail ht p x k) (product ht g l y z) (BulkState.positive ht _)
    (BulkState.positive ht _)

end
end FromAxioms.SlabCutoff
