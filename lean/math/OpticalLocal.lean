import math.OpticalEnergy

/-!
# Coefficient equations on the domain of dependence
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

namespace Chart

variable (C : Chart) {S : Fn} {A : ℕ → Two} {D : Set Event} {N : ℕ}

/-- Smooth alternating extensions are convenient. The coefficient
equations themselves hold only on D. -/
structure Hierarchy (D : Set Event) (S : Fn) (A : ℕ → Two) (N : ℕ) : Prop where
  skew : ∀ m, m ≤ N → (A m)ᵀ = -A m
  closed : ∀ p ∈ D, ∀ i j k,
    realize (exteriorSymbol (grad (smoothD 4) S) (A 0) i j k) p = 0
  vacuum : ∀ p ∈ D, ∀ d, realize (contract C.q (grad (smoothD 4) S) (A 0) d) p = 0
  closedStep : ∀ p ∈ D, ∀ m, m < N → ∀ i j k,
    realize (FieldOptics.exterior (smoothD 4) (A m) i j k +
      exteriorSymbol (grad (smoothD 4) S) (A (m+1)) i j k) p = 0
  vacuumStep : ∀ p ∈ D, ∀ m, m < N → ∀ d,
    realize (current (smoothD 4) C.conn C.q (A m) d +
      contract C.q (grad (smoothD 4) S) (A (m+1)) d) p = 0

theorem restrict (h : C.Matching S A N) : C.Hierarchy D S A N where
  skew _ l := Matched.skew _ _ _ (Matched.lower _ _ _ h l)
  closed _ _ _ _ _ := by rw [h.first.bianchi,map_zero]; rfl
  vacuum _ _ _ := by rw [h.first.source,map_zero]; rfl
  closedStep _ _ m hm _ _ _ := by rw [(h.steps m hm).bianchi,map_zero]; rfl
  vacuumStep _ _ m hm _ := by rw [(h.steps m hm).source,map_zero]; rfl

theorem shorten (h : C.Hierarchy D S A N) {m} (hm : m ≤ N) : C.Hierarchy D S A m :=
  ⟨fun _ l => h.skew _ (l.trans hm),h.closed,h.vacuum,
    fun p hp j l => h.closedStep p hp j (l.trans_le hm),
    fun p hp j l => h.vacuumStep p hp j (l.trans_le hm)⟩

variable {ε : ℝ} {p : Event}

theorem packet_alternating (h : C.Hierarchy D S A N) (ε θ) :
    (packet S A N ε θ)ᵀ = -packet S A N ε θ := by
  induction N with
  | zero => rw [packet,series,transpose_smul,h.skew _ le_rfl,smul_neg]
  | succ n ih =>
    have e := ih (C.shorten h (Nat.le_succ _))
    unfold packet at *
    rw [series,transpose_add,e,transpose_smul,h.skew _ le_rfl,smul_neg,neg_add]

theorem exterior_at (h : C.Hierarchy D S A N) (hp : p ∈ D) (he : ε ≠ 0) (θ) (i j k) :
    realize (FieldOptics.exterior (smoothD 4) (packet S A N ε θ) i j k) p =
    realize (oscillation S ε θ N) p * realize (FieldOptics.exterior (smoothD 4) (A N) i j k) p := by
  have a := real_carrier S he θ
  unfold packet
  induction N with
  | zero =>
    obtain ⟨_,b⟩ := a.leading
    rw [series,exterior_scale _ _ b,map_add,map_mul,map_mul,Pi.add_apply,Pi.mul_apply,
      Pi.mul_apply,h.closed p hp,mul_zero,add_zero]
  | succ n ih =>
    rw [series,exterior_add,exterior_scale _ _ (a.step n),map_add,map_add,map_mul,map_mul,
      Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,ih (C.shorten h (Nat.le_succ _))]
    have e := h.closedStep p hp n (Nat.lt_succ_self n) i j k
    rw [map_add,Pi.add_apply] at e
    linear_combination realize (oscillation S ε θ n) p * e

theorem current_at (h : C.Hierarchy D S A N) (hp : p ∈ D) (he : ε ≠ 0) (θ) (d) :
    realize (current (smoothD 4) C.conn C.q (packet S A N ε θ) d) p =
    realize (oscillation S ε θ N) p * realize (current (smoothD 4) C.conn C.q (A N) d) p := by
  have a := real_carrier S he θ
  unfold packet
  induction N with
  | zero =>
    obtain ⟨_,b⟩ := a.leading
    rw [series,current_scale _ _ _ C.sym _ b,map_add,map_mul,map_mul,Pi.add_apply,Pi.mul_apply,
      Pi.mul_apply,h.vacuum p hp,mul_zero,add_zero]
  | succ n ih =>
    have add (U V : Two) : current (smoothD 4) C.conn C.q (U+V) d =
        current (smoothD 4) C.conn C.q U d + current (smoothD 4) C.conn C.q V d :=
      divergence_add ..
    rw [series,add,current_scale _ _ _ C.sym _ (a.step n),map_add,map_add,map_mul,map_mul,
      Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,ih (C.shorten h (Nat.le_succ _))]
    have e := h.vacuumStep p hp n (Nat.lt_succ_self n) d
    rw [map_add,Pi.add_apply] at e
    linear_combination realize (oscillation S ε θ n) p * e

theorem div_at (h : C.Hierarchy D S A N) (hp : p ∈ D) (he : ε ≠ 0) (θ) (i) :
    divergence4 (upper C.frame C.l (tensor (packet S A N ε θ))) i p =
      realize (oscillation S ε θ N) p * divergence4 (upper C.frame C.l (tensor (A N))) i p := by
  rw [C.divergence_eq (C.packet_alternating h ε θ),C.divergence_eq (h.skew _ le_rfl)]
  simp only [map_mul,map_sum,Pi.mul_apply,Finset.sum_apply,C.current_at h hp he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem d_at (h : C.Hierarchy D S A N) (hp : p ∈ D) (he : ε ≠ 0) (θ) (i j k) :
    CurvedMaxwell.exterior (tensor (packet S A N ε θ)) i j k p =
      realize (oscillation S ε θ N) p * CurvedMaxwell.exterior (tensor (A N)) i j k p := by
  rw [exterior_tensor,exterior_tensor,C.exterior_at h hp he]

theorem defect_at (h : C.Hierarchy D S A N) (hp : p ∈ D) (he : ε ≠ 0) (θ) (i) :
    defect C.frame C.l (tensor (packet S A N ε θ)) i p =
      realize (oscillation S ε θ N) p * defect C.frame C.l (tensor (A N)) i p := by
  cases i <;>
    simp only [defect,join3,elim_inl,elim_inr,Pi.neg_apply,apply3,electricError,magneticError,
      Pi.mul_apply,Finset.sum_apply,C.div_at h hp he,C.d_at h hp he,mul_neg,Finset.mul_sum]
  · exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A solution on D written using any smooth alternating extension. -/
structure VacuumOn (D : Set Event) (V : TensorField) : Prop where
  smooth : SmoothTensor V
  skew : ∀ p, (V p)ᵀ = -V p
  closed : ∀ p ∈ D, ∀ i j k, CurvedMaxwell.exterior V i j k p = 0
  div : ∀ p ∈ D, ∀ i, divergence4 (upper C.frame C.l V) i p = 0

theorem vacuum_on {V} (h : Laws C.frame C.l 0 0 V) : C.VacuumOn D V := by
  refine ⟨h.smooth,h.skew,fun p _ i j k => congrFun (h.homogeneous i j k) p,?_⟩
  rintro p _ (⟨⟩|i) <;> exact congrFun (h.source _) p

theorem vacuum_evolves {V} (h : C.VacuumOn D V) (hp : p ∈ D) :
    EvolvesAt C.frame.operator 0 (state C.frame V) p := by
  intro i
  rw [energy_equation _ _ V (fun x => (C.pos x).ne') h.smooth h.skew,Pi.add_apply]
  congr 1
  cases i <;> simp [defect,join3,apply3,electricError,magneticError,Finset.sum_apply,
    h.closed p hp,h.div p hp]




end Chart

end
end Theory.WKB
