import math.SymmetricMomentsBinary
import math.SymmetricMomentsEndpoints

/-!
# The complete feasible region for two pairs of opposite exponential moments

Every attainable pair of geometric means has a realization on one
or two points. No condition on intermediate exponential moments is
part of the definition.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b t w A B : ℝ}

def distribution (w t : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • Measure.dirac t + ENNReal.ofReal (1-w) • Measure.dirac (-t)

theorem distribution_prob (p : 0 ≤ w) (q : w ≤ 1) (t : ℝ) :
    IsProbabilityMeasure (distribution w t) := by
  constructor
  simp only [distribution,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
    (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add p (sub_nonneg.mpr q),show w + (1-w) = 1 by ring,ENNReal.ofReal_one]

theorem atomic_finite (w t : ℝ) (f : ℝ → ℝ) : Integrable f (distribution w t) :=
  ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

theorem distribution_integral (p : 0 ≤ w) (q : w ≤ 1) (t s : ℝ) :
    (∫ x, exp (s*x) ∂distribution w t) = mix w t s := by
  unfold distribution
  rw [integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,mix,ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal
    (sub_nonneg.mpr q),mul_neg]

theorem sample (p : 0 ≤ w) (q : w ≤ 1) (t a : ℝ) :
    Sample (distribution w t) (fun _ => 1) id a (mix w t (-a)) (mix w t a) := by
  refine ⟨atomic_finite _ _ _,atomic_finite _ _ _,?_,?_⟩
  · simpa only [one_mul,id_eq,neg_mul] using distribution_integral p q t (-a)
  simpa only [one_mul,id_eq] using distribution_integral p q t a

def realizes (μ : Measure ℝ) (a A : ℝ) : Prop :=
  ∃ L R, 0 < L ∧ 0 < R ∧ Sample μ (fun _ => 1) id a L R ∧ A = √(L*R)

theorem pair_realizes (p : 0 < w) (q : w < 1) (h : 0 ≤ A)
    (k : mix w t a * mix w t (-a) = A^2) : realizes (distribution w t) a A := by
  refine ⟨_,_,mix_pos p q t (-a),mix_pos p q t a,sample p.le q.le _ _,?_⟩
  rw [mul_comm,k,sqrt_sq h]

theorem two_point (p : 0 < a) (q : a < b) (h : allowed a b A B) :
    ∃ w t : ℝ, 0 < w ∧ w < 1 ∧ realizes (distribution w t) a A ∧
      realizes (distribution w t) b B := by
  rcases h with ⟨rfl,rfl⟩|⟨u,v⟩
  · refine ⟨1/2,0,by norm_num,by norm_num,?_,?_⟩ <;>
      apply pair_realizes (by norm_num) (by norm_num) zero_le_one <;> norm_num [mix]
  obtain ⟨t,w,_,d,e,f,g⟩ := binary p q u v
  have k := (zero_lt_one.trans u).trans_le ((boundary_gt p q u).le.trans v)
  exact ⟨w,t,d,e,pair_realizes d e (zero_lt_one.trans u).le f,pair_realizes d e k.le g⟩

theorem complete (p : 0 < a) (q : a < b) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ realizes μ a A ∧ realizes μ b B) ↔
      allowed a b A B := by
  constructor
  · rintro ⟨μ,i,⟨L,R,l,r,j,rfl⟩,⟨U,V,u,v,k,rfl⟩⟩
    have e : (∫ _ : ℝ, (1:ℝ) ∂μ) = 1 := by simp
    simpa only [div_one] using forced j k p q l r u v (integrable_const 1)
      (Eventually.of_forall fun _ => zero_le_one) zero_lt_one e
  intro h
  obtain ⟨w,t,d,e,f,g⟩ := two_point p q h
  exact ⟨_,distribution_prob d.le e.le t,f,g⟩

end
end Theory.SymmetricMoments
