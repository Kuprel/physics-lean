import FromAxioms.HallAlgebra

/-!
# A smooth frame over one Brillouin cell

On the unit square transport the reference splitting along radial
segments by a finite product of close-projector intertwiners. We use
a cutoff outside the cell to keep these products globally invertible.
No periodicity of the resulting frame is required.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}

def cell : Set Point := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
def cutoff : ContDiffBump (0:Point) := ⟨2,3,by norm_num,by norm_num⟩
def clip (x : Point) := cutoff x • x

theorem clip_reg : ContDiff ℝ 2 clip := cutoff.contDiff.smul contDiff_id

theorem clip_bound (x : Point) : ‖clip x‖ ≤ 3 := by
  rcases le_total 3 ‖x‖ with h|h
  · have hz : cutoff x = 0 := cutoff.zero_of_le_dist (by rwa [dist_zero_right])
    simp [clip,hz]
  · rw [clip,norm_smul,Real.norm_of_nonneg cutoff.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg x) cutoff.le_one).trans h

theorem clip_local {x : Point} (hx : x ∈ cell) : clip =ᶠ[𝓝 x] id := by
  have hp : ‖x‖ < 2 := by
    rw [Prod.norm_def,Real.norm_of_nonneg hx.1.1,Real.norm_of_nonneg hx.2.1]
    exact max_lt (by linarith [hx.1.2]) (by linarith [hx.2.2])
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with y hy
  rw [clip,cutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact hy.le),
    one_smul,id_eq]

def bridge (A B : M n) := A * B + (1-A) * (1-B)

theorem bridge_self {A : M n} (h : A*A = A) : bridge A A = 1 := by
  simp only [bridge,sub_mul,mul_sub,h,one_mul,mul_one]
  abel

theorem bridge_comm {A B : M n} (ha : A*A = A) (hb : B*B = B) :
    A * bridge A B = bridge A B * B := by
  unfold bridge
  rw [mul_add,add_mul,← mul_assoc,ha,← mul_assoc A (1-A),mul_sub A 1 A,mul_one,ha,sub_self,
    zero_mul,Matrix.mul_assoc A B B,hb,Matrix.mul_assoc,sub_mul 1 B B,one_mul,hb,sub_self,mul_zero]

variable {P : Point → M n}

theorem mesh (hp : Continuous P) (he : ∀ x, P x * P x = P x) :
    ∃ N : ℕ, 0 < N ∧ ∀ j : ℕ, j < N → ∀ x : Point, IsUnit
      (bridge (P ((((j:ℝ)+1)/N) • clip x)) (P (((j:ℝ)/N) • clip x))) := by
  let F := fun p : ℝ × ℝ × Point => bridge (P (p.1 • p.2.2)) (P (p.2.1 • p.2.2))
  have hc : Continuous F := by unfold F bridge; fun_prop
  have hk := isCompact_Icc (a := (0:ℝ)) (b := 1)
  have hu := (hk.prod (hk.prod (isCompact_closedBall (0:Point) 3))).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨ε,hε,huε⟩ := Metric.mem_nhds_iff.mp
    (Units.isOpen.mem_nhds (show IsUnit (1:M n) from isUnit_one))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hN' : 0 < (N:ℝ) := lt_trans (by positivity) hN
  refine ⟨N,by exact_mod_cast hN',?_⟩
  intro j hj x
  have hle : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  have h1 : ((j:ℝ)+1)/N ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hN').mpr hle⟩
  have h2 : (j:ℝ)/N ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hN').mpr (by linarith)⟩
  have hx : clip x ∈ Metric.closedBall (0:Point) 3 := by
    simpa [Metric.mem_closedBall] using clip_bound x
  apply huε
  rw [Metric.mem_ball]
  have hh := hd (((j:ℝ)+1)/N,(j:ℝ)/N,clip x) ⟨h1,h2,hx⟩
    ((j:ℝ)/N,(j:ℝ)/N,clip x) ⟨h2,h2,hx⟩
  simp only [F,bridge_self (he _)] at hh
  apply hh
  rw [Prod.dist_eq,dist_self,Real.dist_eq,← sub_div,add_sub_cancel_left,
    abs_of_pos (by positivity)]
  exact max_lt ((div_lt_iff₀ hN').mpr (by linarith [(div_lt_iff₀ hδ).mp hN])) hδ


def chain (P : Point → M n) (N : ℕ) (x : Point) : ℕ → M n
  | 0 => 1
  | j+1 => bridge (P ((((j:ℝ)+1)/N) • clip x)) (P (((j:ℝ)/N) • clip x)) * chain P N x j

theorem chain_reg (hp : ContDiff ℝ 2 P) (N j : ℕ) :
    ContDiff ℝ 2 (fun x => chain P N x j) := by
  induction j with
  | zero => exact contDiff_const
  | succ j ih =>
    have hc (r : ℝ) : ContDiff ℝ 2 (fun x => P (r • clip x)) :=
      hp.comp (clip_reg.const_smul r)
    simp only [chain,bridge]
    exact (((hc _).mul (hc _)).add ((contDiff_const.sub (hc _)).mul
      (contDiff_const.sub (hc _)))).mul ih

theorem chain_comm (he : ∀ x, P x * P x = P x) (N j : ℕ) (x : Point) :
    P (((j:ℝ)/N) • clip x) * chain P N x j = chain P N x j * P 0 := by
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    rw [chain,Nat.cast_succ,← mul_assoc,bridge_comm (he _) (he _),
      Matrix.mul_assoc,ih,Matrix.mul_assoc]

structure Frame (Q : Point → M n) where
  E : M n
  idem : E * E = E
  W : Point → M n
  V : Point → M n
  reg : ContDiff ℝ 2 W
  invReg : ContDiff ℝ 2 V
  left : ∀ p, V p * W p = 1
  right : ∀ p, W p * V p = 1
  intertwines : ∀ p, Q p * W p = W p * E

theorem cell_frame (hp : ContDiff ℝ 2 P) (he : ∀ x, P x * P x = P x) :
    Nonempty (Frame (P ∘ clip)) := by
  obtain ⟨N,hN,hu⟩ := mesh hp.continuous he
  have hin (x : Point) (j) (hj : j ≤ N) : IsUnit (chain P N x j) := by
    induction j with
    | zero => exact isUnit_one
    | succ j ih => exact (hu j hj x).mul (ih (by omega))
  let W := fun x => chain P N x N
  have hW : ContDiff ℝ 2 W := chain_reg hp N N
  have hi (x) : IsUnit (W x) := hin x N le_rfl
  refine ⟨P 0,he _,W,Ring.inverse ∘ W,hW,?_,
    fun x => Ring.inverse_mul_cancel _ (hi x),fun x => Ring.mul_inverse_cancel _ (hi x),?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact (contDiffAt_ringInverse ℝ (hi x).unit).comp x hW.contDiffAt
  · intro p
    have hn : (N : ℝ) ≠ 0 := by positivity
    simpa [W,hn] using chain_comm he N N p


end
end FromAxioms.Hall
