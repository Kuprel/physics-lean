import FromAxioms.ChiralRegulator

/-!
# Testing charge conservation on the regulated current

There is one current for each multiplet. Its coefficient is the trace
over the regulated spin levels of that multiplet. Test the actual soft
amplitude as the cutoff is removed. No matching of an external probe
phase to a prescribed anomaly coefficient is required. A correction to
the amplitude is permitted whenever its polarization difference tends to
zero. Both directions of the test are proved.
-/
namespace FromAxioms.RegulatedWard
open Filter Topology Charges WardTraces HigherSpin AnomalyTraces ChiralRegulator
noncomputable section

structure Geometry (ι : Type) where
  p : ι → Fin 4 → ℂ
  q : Fin 4 → ℂ
  e : Fin 4 → ℂ
  regular : ∀ i, mink (p i) q ≠ 0

variable {ι : Type} [Fintype ι]

def Stable (D : Geometry ι) (A : ℕ → (Fin 4 → ℂ) → ℂ) :=
  ∀ c : ℂ, Tendsto (fun N => A N (D.e + c • D.q) - A N D.e) atTop (𝓝 0)

theorem soft_limit (D : Geometry ι) (w : ℕ → ι → ℂ) (v : ι → ℂ)
    (h : ∀ i, Tendsto (fun N => w N i) atTop (𝓝 (v i))) (e : Fin 4 → ℂ) :
    Tendsto (fun N => soft 1 (w N) D.p D.q e) atTop (𝓝 (soft 1 v D.p D.q e)) := by
  exact tendsto_finsetSum _ fun i _ => ((h i).mul_const _).div_const _

theorem conservation (D : Geometry ι) (w : ℕ → ι → ℂ) (v : ι → ℂ)
    (h : ∀ i, Tendsto (fun N => w N i) atTop (𝓝 (v i)))
    (R : ℕ → (Fin 4 → ℂ) → ℂ) (hr : Stable D R) :
    Stable D (fun N e => soft 1 (w N) D.p D.q e + R N e) ↔ ∑ i, v i = 0 := by
  have hlim (c : ℂ) : Tendsto (fun N =>
      (soft 1 (w N) D.p D.q (D.e + c • D.q) + R N (D.e + c • D.q)) -
      (soft 1 (w N) D.p D.q D.e + R N D.e)) atTop
      (𝓝 (soft 1 v D.p D.q (D.e + c • D.q) - soft 1 v D.p D.q D.e)) := by
    have ht := ((soft_limit D w v h (D.e + c • D.q)).sub
      (soft_limit D w v h D.e)).add (hr c)
    simpa only [add_zero,add_sub_add_comm] using ht
  rw [← spin_one_charge_conservation v D.p D.q D.e D.regular]
  constructor
  · intro hs c
    exact sub_eq_zero.mp (tendsto_nhds_unique (hlim c) (hs c))
  · intro hi c
    simpa only [hi c,sub_self] using hlim c

structure Direction where
  a : ℝ
  b : ℝ
  u : ℝ
  t : ℝ

def combine (d : Direction) (k : Kind) (f : ℝ → ℝ) := weights k f d.a d.b d.u d.t

def current (τ : ℝ) (B : Background) (g : Kind → ℝ) (d : Direction) (k : Kind) (N : ℕ) :=
  combine d k (fun q => insertion B τ (g k) q N)

def limitCharge (B : Background) (g : Kind → ℝ) (d : Direction) (k : Kind) :=
  combine d k (fun q => q^3 + g k ^ 2 * ChiralRegulator.index B * q)

theorem current_limit {τ : ℝ} (ht : 0 < τ) (B : Background) (g : Kind → ℝ)
    (d : Direction) (k : Kind) :
    Tendsto (current τ B g d k) atTop (𝓝 (limitCharge B g d k)) := by
  unfold current limitCharge combine AnomalyTraces.weights
  split_ifs <;> repeat' first | apply Tendsto.const_mul | apply Tendsto.add |
    exact insertion_limit ht B (g k) _

variable (l : List Kind) (g : Kind → ℝ) (B : Background)
abbrev Channels (l : List Kind) := Fin l.length

def amplitude (τ : ℝ) (D : Geometry (Channels l)) (d : Direction)
    (N : ℕ) (e : Fin 4 → ℂ) : ℂ :=
  soft 1 (fun i => (current τ B g d (l.get i) N : ℂ)) D.p D.q e

theorem test {τ : ℝ} (ht : 0 < τ) (D : Geometry (Channels l)) (d : Direction)
    (R : ℕ → (Fin 4 → ℂ) → ℂ) (hr : Stable D R) :
    Stable D (fun N e => amplitude l g B τ D d N e + R N e) ↔
      response l g d.a d.b d.u d.t (ChiralRegulator.index B) = 0 := by
  refine (conservation D (fun N i => (current τ B g d (l.get i) N : ℂ))
    (fun i => (limitCharge B g d (l.get i) : ℂ))
    (fun i => (current_limit ht B g d (l.get i)).ofReal) R hr).trans ?_
  have hs : ∑ i : Channels l, limitCharge B g d (l.get i) =
      response l g d.a d.b d.u d.t (ChiralRegulator.index B) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map l (limitCharge B g d))
  rw [← Complex.ofReal_sum,hs,Complex.ofReal_eq_zero]

def Test (τ : ℝ) (D : Geometry (Channels l)) (d : Direction) :=
  Stable D (amplitude l g B τ D d)

theorem test_iff {τ : ℝ} (ht : 0 < τ) (D : Geometry (Channels l)) (d : Direction) :
    Test l g B τ D d ↔ response l g d.a d.b d.u d.t (ChiralRegulator.index B) = 0 := by
  simpa only [Test,add_zero] using test l g B ht D d (fun _ _ => 0)
    (fun _ => by simp)

end
end FromAxioms.RegulatedWard
