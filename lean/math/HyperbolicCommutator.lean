import math.HyperbolicStencil

/-!
# Differentiating a spatial stencil without losing order

Each term in the commutator has at least one derivative on a coefficient.
The centred difference therefore costs at most one of the derivatives
already present in the energy. All coefficients here are mesh independent.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

abbrev Profile (ι : Type) := { u : Vector ι // ∀ j, ContDiff ℝ ∞ (u j) }
abbrev Expression (ι : Type) := ℝ → Profile ι → Scalar

variable {ι : Type} {K : Set Space} {n r : ℕ}

inductive Terms (K : Set Space) (n r : ℕ) : Expression ι → Prop
  | zero : Terms K n r 0
  | atom {c : Scalar} (hc : Localized K c) (b : Slot) (j : ι) (w : Word)
      (hw : w.length ≤ n) (ho : w.length + order b ≤ n + r) :
      Terms K n r (fun h u => c * step h b (jet w (u.val j)))
  | add {P Q : Expression ι} (hp : Terms K n r P) (hq : Terms K n r Q) :
      Terms K n r (P+Q)

variable {P : Expression ι}

theorem Terms.sum {I : Type} (s : Finset I) {F : I → Expression ι}
    (ht : ∀ j, Terms K n r (F j)) : Terms K n r (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Terms.zero (ι := ι) (K := K) (n := n) (r := r))
  | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (ht _).add ih

theorem Terms.loc (hp : Terms K n r P) (h u) : Localized K (P h u) := by
  induction hp with
  | zero => exact Localized.zero
  | atom hc b j w _ _ => exact hc.mul (smooth_step (smooth_jet (u.property j) w) h b)
  | add _ _ ep eq => exact ep.add eq

theorem Terms.diff (hp : Terms K n r P) (hk : IsCompact K) (k) :
    Terms K (n+1) r (fun h u => dir (axis k) (P h u)) := by
  induction hp with
  | zero =>
    simp only [Pi.zero_apply,dir_null]
    exact Terms.zero
  | @atom c hc b j w hw ho =>
    have e : (fun h (u : Profile ι) => dir (axis k) (c * step h b (jet w (u.val j)))) =
        (fun h u => dir (axis k) c * step h b (jet w (u.val j))) +
        (fun h u => c * step h b (jet (k :: w) (u.val j))) := by
      funext h u p
      rw [dir_product hc.smooth (smooth_step (smooth_jet (u.property j) w) h b),
        step_dir (smooth_jet (u.property j) w)]
      rfl
    rw [e]
    exact (Terms.atom (hc.diff hk _) _ _ _ (by omega) (by omega)).add
      (Terms.atom hc _ _ _ (by simp [hw]) (by simp; omega))
  | @add P Q hp hq ep eq =>
    convert ep.add eq using 1
    funext h u
    exact dir_add (hp.loc h u).smooth (hq.loc h u).smooth _

variable [Fintype ι] {A : Coeff ι}

def liftJet (w : Word) (u : Vector ι) : Vector ι := fun j => jet w (u j)

theorem principal (ha : A.In K) (w : Word) (i) :
    Terms K w.length 1 (fun h (u : Profile ι) => stencil A h (liftJet w u.val) i) := by
  convert Terms.sum Finset.univ (fun b => Terms.sum Finset.univ (fun j =>
    Terms.atom (ha b i j) b j w le_rfl (show w.length + order b ≤ w.length + 1 from
      Nat.add_le_add_left (by cases b <;> simp [order]) _))) using 1
  funext h u
  simp [stencil,action,liftJet,Finset.sum_apply]

theorem differentiated (ha : A.In K) (hk : IsCompact K) (w : Word) (i) :
    Terms K w.length 1 (fun h (u : Profile ι) => jet w (stencil A h u.val i)) := by
  induction w with
  | nil => exact principal ha [] i
  | cons k w ih => exact ih.diff hk k

theorem differentiated_principal (ha : A.In K) (hk : IsCompact K)
    (k : Index) (w : Word) (i) :
    Terms K (w.length+1) 0 (fun h (u : Profile ι) =>
      dir (axis k) (stencil A h (liftJet w u.val) i) -
        stencil A h (liftJet (k::w) u.val) i) := by
  convert Terms.sum Finset.univ (fun b => Terms.sum Finset.univ fun j =>
    Terms.atom ((ha b i j).diff hk (axis k)) b j w (Nat.le_succ w.length)
      (show w.length + order b ≤ (w.length+1) + 0 from
        Nat.add_le_add_left (by cases b <;> simp [order]) _)) using 1
  funext h u
  have hs (b j) : ContDiff ℝ ∞ (A.entry b i j * step h b (jet w (u.val j))) := (ha b i j).smooth.mul (smooth_step (smooth_jet (u.property j) w) h b)
  simp only [stencil,action,liftJet,dir_sum Finset.univ (fun b => smooth_sum Finset.univ (hs b)),
    dir_sum Finset.univ (hs _),Finset.sum_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  funext p
  rw [Pi.sub_apply,dir_product (ha b i j).smooth (smooth_step (smooth_jet (u.property j) w) h b),
    step_dir (smooth_jet (u.property j) w),jet_cons,Pi.mul_apply,Pi.mul_apply]
  ring

theorem commutator (ha : A.In K) (hk : IsCompact K) (w : Word) (i) :
    Terms K w.length 0 (fun h (u : Profile ι) =>
      jet w (stencil A h u.val i) - stencil A h (liftJet w u.val) i) := by
  induction w with
  | nil =>
    convert (Terms.zero (ι := ι) (K := K) (n := 0) (r := 0)) using 1
    · rfl
    funext h u
    exact sub_self _
  | cons k w ih =>
    convert (ih.diff hk k).add (differentiated_principal ha hk k w i) using 1
    · rfl
    funext h u
    rw [Pi.add_apply,Pi.add_apply,
      dir_sub (smooth_jet (ha.stencil u.property h i).smooth w)
        ((principal ha w i).loc h u).smooth,jet_cons]
    abel

end
end Theory.Hyperbolic
