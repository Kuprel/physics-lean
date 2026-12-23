import math.WilsonStrip
import math.WilsonWeave

/-!
# The decay of a product of looms

By `Limit.charged_decay` the pairing of two neighbouring slices of a product of M looms is at most
exp(-σ r M) times the mean square (`Limit.string_decay`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonCharge
open Theory.WilsonTension Theory.WilsonStrongCoupling
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G Λ Ω N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  [Fintype Λ] [DecidableEq Λ] [Fintype Ω] {r : ℕ} (T : Loom G Λ Ω r)

omit [CompactSpace G] [T2Space G] [Nonempty N] in
/-- One step in time in the axial gauge. -/
theorem corr_axial {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix N N ℂ}
    (k : Charged R E p q A) (P : Measure (Cell → G)) :
    corr P A 1 = ∫ z, ⟪A (shift (unit 0) z),A z⟫_ℝ ∂P.map axial ∧
      corr P A 0 = ∫ z, ‖A z‖^2 ∂P.map axial := by
  have cA := k.cont
  have cs := shift_cont (G := G) (unit 0)
  constructor
  · rw [axial_mean (f := fun z => ⟪A (shift (unit 0) z),A z⟫_ℝ) ((cA.comp cs).inner cA)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have e : shift (unit 0) (axial x) = carry 1 (axial x) := by
      rw [carry,one_smul]
      have o : (fun v => path 0 v 1 (axial x)) = fun _ => 1 := funext fun v => path_time v 1 x
      rw [o]
      funext c
      rw [regauge_apply,one_mul,inv_one,mul_one]
    rw [e,axial,carry_regauge,k.pair]
  rw [axial_mean (f := fun z => ‖A z‖^2) (cA.norm.pow 2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [carry_zero,real_inner_self_eq_norm_sq,axial,k.gauge,norm_right,norm_left]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.sheet_up (M : ℕ) (z : Cell → G) :
    stack (T.sheet R) r M z = stack (T.base R) r M (shift (unit 0) z) := T.stack_up R M z

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.sheet_down (M : ℕ) (z : Cell → G) :
    stack (T.sheet R) r M (fold z) = stack (T.base R) r M z := T.stack_down R M z

theorem _root_.Theory.WilsonVacuum.Limit.sheet_square (l : Limit R ν β P) (hb : 0 < β) (M : ℕ) :
    ∫ z, ‖ofMat (stack (T.sheet R) r M z)‖^2 ∂P.map axial =
      ∫ z, ‖ofMat (stack (T.base R) r M z)‖^2 ∂P.map axial := by
  have c1 : Continuous fun z : Cell → G => ‖ofMat (stack (T.sheet R) r M z)‖^2 :=
    (ofMat_cont.comp (stack_cont (T.sheet_cont R) r M)).norm.pow 2
  obtain ⟨S,hS,u⟩ := stack_late (T.sheet_late R) r M
  have a := l.fold_swap hb.le (S := S) hS (q := fun x _ => ‖ofMat (stack (T.sheet R) r M x)‖^2)
    (c1.comp continuous_fst) (fun x x' _ _ s _ => by dsimp only; rw [u x x' s])
  simp only [T.sheet_down] at a
  exact a

/-- The decay of one part. -/
theorem _root_.Theory.WilsonVacuum.Limit.part_decay (l : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {M : ℕ} (hM : 1 ≤ M*r) (h k : Λ) :
    ∫ z, ⟪part h k (ofMat (stack (T.base R) r M z)),
      part h k (ofMat (stack (T.base R) r M (shift (unit 0) z)))⟫_ℝ ∂P.map axial ≤
        Real.exp (-(tension R P * (M*r : ℕ))) *
          ∫ z, ‖part h k (ofMat (stack (T.base R) r M z))‖^2 ∂P.map axial := by
  have q := T.charged R M h k
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hM)
  have d := l.charged_decay hb small q (T := n) (fun x y s => congrArg (cut h k)
    (T.stack_uses R M s)) (fun e he => by
      obtain ⟨_,_,a,b⟩ := T.strip_flat M e he
      rw [hn] at b
      push_cast at b
      exact ⟨a,by omega⟩) (T.side h) (by
      rw [Pi.add_apply,T.side,ahead_side,zero_add,hn]
      push_cast
      ring)
  obtain ⟨e1,e2⟩ := corr_axial q P
  have hn' : M*r = n+1 := hn
  rw [e1,e2,← hn'] at d
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z => ?_)) d
  exact real_inner_comm _ _

/-- **The decay of a product of looms.** -/
theorem _root_.Theory.WilsonVacuum.Limit.string_decay (l : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (hr : 1 ≤ r) (M : ℕ) :
    ∫ z, ⟪ofMat (stack (T.sheet R) r M (fold z)),ofMat (stack (T.sheet R) r M z)⟫_ℝ
      ∂P.map axial ≤ Real.exp (-(tension R P * (M*r : ℕ))) *
        ∫ z, ‖ofMat (stack (T.sheet R) r M z)‖^2 ∂P.map axial := by
  have := l.prob
  have := l.axial_prob
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine le_of_eq ?_
    change ∫ _, ⟪ofMat (1 : Matrix (Λ × N) (Λ × N) ℂ),ofMat 1⟫_ℝ ∂P.map axial =
      _ * ∫ _, ‖ofMat (1 : Matrix (Λ × N) (Λ × N) ℂ)‖^2 ∂P.map axial
    simp
  rw [l.sheet_square T hb]
  have c0 := stack_cont (T.base_cont R) r M
  have cu : Continuous fun z : Cell → G => stack (T.base R) r M (shift (unit 0) z) :=
    c0.comp (shift_cont _)
  have pc (h k : Λ) := part_cont (N := N) h k
  have i1 (h k : Λ) : Integrable (fun z => ⟪part h k (ofMat (stack (T.base R) r M z)),
      part h k (ofMat (stack (T.base R) r M (shift (unit 0) z)))⟫_ℝ) (P.map axial) :=
    cont_int (((pc h k).comp (ofMat_cont.comp c0)).inner ((pc h k).comp (ofMat_cont.comp cu)))
  have i2 (h k : Λ) : Integrable (fun z => ‖part h k (ofMat (stack (T.base R) r M z))‖^2)
      (P.map axial) := cont_int (((pc h k).comp (ofMat_cont.comp c0)).norm.pow 2)
  simp only [T.sheet_down]
  simp only [T.sheet_up,inner_parts,norm_parts]
  rw [integral_finsetSum _ fun h _ => integrable_finsetSum _ fun k _ => i1 h k,
    integral_finsetSum _ fun h _ => integrable_finsetSum _ fun k _ => i2 h k,Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [integral_finsetSum _ fun k _ => i1 h k,integral_finsetSum _ fun k _ => i2 h k,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => l.part_decay T hb small (Nat.mul_pos hM hr) h k

end

end
end Theory.WilsonLoom
