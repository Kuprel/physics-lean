import math.EinsteinCovariant

/-!
# Polynomial expressions for the metric and Einstein operators

The inverse metric is determined by the metric. Treating its entries
as extra coordinates, the expressions below use only sums and products
of the indicated data at a single point. In particular they are C².
-/
namespace Theory.EinsteinGeometry.LorentzMetric
noncomputable section
open Curvature Matrix
open Lovelock (Idx V Jet Matrix4)
open scoped ContDiff

namespace Formula

def gamma (d : Inputs) (c a b : Idx) :=
  (1/2 : ℝ) * ∑ e, d.1 a e * (d.2.2.1 c e b + d.2.2.1 b e c - d.2.2.1 e c b)

def cross (d : Inputs) (a b c e : Idx) :=
  ∑ k, (∑ j, gamma d e j a * d.2.1 j k) * gamma d c k b

def lower (d : Inputs) (a b c e : Idx) :=
  (1/2 : ℝ) * (d.2.2.2.val a e b c + d.2.2.2.val b c a e -
    d.2.2.2.val b e a c - d.2.2.2.val a c b e) +
    (cross d a b c e - cross d a b e c)

def ric (d : Inputs) (b e : Idx) := ∑ i, ∑ j, d.1 i j * lower d j b i e

def traceRic (d : Inputs) := ∑ i, ∑ j, d.1 i j * ric d i j

def result (a b : ℝ) (d : Inputs) : Matrix4 :=
  fun i j => a * d.2.1 i j + b * (ric d i j - (1/2 * traceRic d) * d.2.1 i j)

variable (M : LorentzMetric) (p : V)

theorem gamma_eq (c a b : Idx) :
    gamma (M.inputs p) c a b = point p (M.patch.connection c a b) := by
  simp only [gamma,inputs,Patch.connection,leviCivita,M.standard,map_smul,map_sum,map_add,
    map_mul,map_sub,smul_eq_mul]

theorem cross_eq (a b c e : Idx) :
    cross (M.inputs p) a b c e =
      point p (((M.patch.connection e)ᵀ * M.patch.g * M.patch.connection c) a b) := by
  simp only [cross,Matrix.mul_apply,transpose_apply,map_sum,map_mul,gamma_eq]
  rfl

theorem lower_eq (a b c e : Idx) :
    lower (M.inputs p) a b c e =
      point p ((M.patch.g * curvature M.patch.δ M.patch.connection c e) a b) := by
  rw [lowered_curvature_formula _ _ _ M.patch.commute M.patch.symm M.patch.torsion
    M.patch.compatible,Matrix.sub_apply,map_add,map_sub,map_smul,smul_eq_mul,
    map_sub,map_sub,map_add,lower,cross_eq,cross_eq]
  rfl

theorem ric_eq (b e : Idx) : ric (M.inputs p) b e = point p (M.patch.Ric b e) := by
  rw [Patch.Ric,ricci_eq_sum_lowered _ _ _ _ M.patch.right]
  simp only [ric,lower_eq,map_sum,map_mul]
  rfl

theorem trace_eq : traceRic (M.inputs p) = point p M.patch.R := by
  simp only [traceRic,ric_eq,Patch.R,Curvature.scalar,map_sum,map_mul]
  rfl

theorem result_eq (a b : ℝ) (i j : Idx) :
    result a b (M.inputs p) i j = point p (combination a b M i j) := by
  simp only [combination,Patch.G,Curvature.einstein,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,map_add,map_smul,map_mul,map_sub,smul_eq_mul,result,ric_eq,trace_eq]
  rfl

theorem gamma_smooth (c a b : Idx) : ContDiff ℝ ∞ (fun d => gamma d c a b) := by
  unfold gamma
  fun_prop

theorem cross_smooth (a b c e : Idx) : ContDiff ℝ ∞ (fun d => cross d a b c e) := by
  refine ContDiff.sum fun k _ => ContDiff.mul (ContDiff.sum fun j _ => ?_) (gamma_smooth c k b)
  exact (gamma_smooth e j a).mul (by fun_prop)

theorem entry_smooth (a b c e : Idx) :
    ContDiff ℝ ∞ (fun d : Inputs => d.2.2.2.val a b c e) := by
  have f : ContDiff ℝ ∞ (fun d : Inputs => d.2.2.2.val) :=
    Lovelock.secondJets.subtypeL.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun d : Inputs => d.2.2.2))
  exact contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp f a) b) c) e

theorem lower_smooth (a b c e : Idx) : ContDiff ℝ ∞ (fun d => lower d a b c e) := by
  exact (contDiff_const.mul ((((entry_smooth a e b c).add (entry_smooth b c a e)).sub
    (entry_smooth b e a c)).sub (entry_smooth a c b e))).add
    ((cross_smooth a b c e).sub (cross_smooth a b e c))

theorem ric_smooth (a b : Idx) : ContDiff ℝ ∞ (fun d => ric d a b) := by
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ContDiff.mul (by fun_prop) (lower_smooth j a i b)

theorem trace_smooth : ContDiff ℝ ∞ traceRic := by
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ContDiff.mul (by fun_prop) (ric_smooth i j)

theorem result_smooth (a b : ℝ) : ContDiff ℝ ∞ (result a b) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have h : ContDiff ℝ ∞ (fun d : Inputs => d.2.1 i j) := by fun_prop
  exact (contDiff_const.mul h).add
    (contDiff_const.mul ((ric_smooth i j).sub ((contDiff_const.mul trace_smooth).mul h)))

end Formula

theorem combination_local (a b : ℝ) : Local (combination a b) :=
  ⟨Formula.result a b,fun _ => ((Formula.result_smooth a b).of_le (by decide)).contDiffAt,
    fun M p i j => Formula.result_eq M p a b i j⟩

theorem combination_geometric (a b : ℝ) : Geometric (combination a b) where
  local_rule := combination_local a b
  covariant := combination_covariant a b
  symmetric M := (conserved (all_combinations a b) M).1
  divergence M := (conserved (all_combinations a b) M).2

end
end Theory.EinsteinGeometry.LorentzMetric
