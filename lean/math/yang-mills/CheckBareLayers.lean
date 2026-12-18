import CheckCheapTurns

/-!
# An inverse-coupling lower bound on loss at the bare lattice scale

At β ≥ 1 take n between √β and twice √β. The action cost of
the favorable change, multiplied by β, is bounded independently
of β. Its effect on the walk is at least a constant times 1/β.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonWalk
namespace Blocking
open YM YM.Lattice YM.Wilson
open scoped Classical

variable {G : Gauge} {c : Side}

open WilsonResampling
variable {k : ℕ}

open MarkovAverage Real
attribute [local instance] prior_haar

def rawWeight (G : Gauge) (c : Side) (β : ℝ) : C(Config G c,ℝ) :=
  ⟨bare β,bare_cont _⟩

theorem rawPositive (G : Gauge) (c : Side) (β : ℝ) :
    ∀ U, 0 < rawWeight G c β U := bare_pos _

def rawState (G : Gauge) (c : Side) (β : ℝ) : Law (Config G c) where
  mean := mean (YM.Wilson.prior G c) (rawWeight G c β)
  one := mean_one _ _ (rawPositive G c β)
  pos _ u := div_nonneg
    (integral_nonneg (fun x => mul_nonneg (rawPositive _ _ β x).le (u x)))
    (partition_pos _ _ (rawPositive G c β)).le

variable {β C a : ℝ} {n l : ℕ}

theorem root_steps (b : 1 ≤ β) :
    ∃ n : ℕ, 0 < n ∧ β ≤ (n:ℝ)^2 ∧ (n:ℝ)^2 ≤ 4*β := by
  have q := Real.one_le_sqrt.mpr b
  let i := ⌈√β⌉₊
  have x : √β ≤ (i:ℝ) := Nat.le_ceil _
  have y : (i:ℝ) < √β + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have z : 0 < (i:ℝ) := zero_lt_one.trans_le (q.trans x)
  have e := sq_sqrt (zero_le_one.trans b)
  refine ⟨i,by exact_mod_cast z,?_,?_⟩
  · nlinarith only [x,q,e]
  · nlinarith only [z,q,y,e]

theorem change_weight (p : 0 < β) (h : β ≤ (n:ℝ)^2) (U V : Config G c)
    (e : energy V - energy U ≤ (k:ℝ) * (3*(C/n)^2)) :
    exp (-(k:ℝ)*(3*C^2)) * bare β U ≤ bare β V := by
  have y := mul_le_mul_of_nonneg_left e p.le
  have q : β * ((k:ℝ) * (3*(C/n)^2)) ≤ k * (3*C^2) := by
    have r : 0 < (n:ℝ)^2 := p.trans_le h
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ r,mul_comm β]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [bare,bare,← exp_add,exp_le_exp]
  linarith only [q,y]

def outcome (k : ℕ) (C a : ℝ) := exp (-(k:ℝ)*(3*C^2)) * ((a/3^k)^2/32)

theorem outcome_le (p : 0 < β) (h : (n:ℝ)^2 ≤ 4*β) (b : 0 < n) :
    (a/3^k)^2/32/β ≤ (a/n/3^k)^2/8 := by
  have y : 0 < (n:ℝ)^2 := by positivity
  rw [div_right_comm a,div_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

theorem bare_pointwise [NeZero k] (d : G.lieDim ≤ k) (s : 4 ∣ c.val)
    (i : 2*k < c.val) (b : 1 ≤ β) (p : 0 < n)
    (h : β ≤ (n:ℝ)^2) (j : (n:ℝ)^2 ≤ 4*β)
    (q : 0 < a) (t : a ≤ 1) {u : Fin l → G.El} (r : ∀ i, G.chord (u i) ≤ C/n)
    (m : ∀ v : G.Color, ∃ i, 2*(a/n)*‖v‖ ≤ ‖G.adjoint (u i) v-v‖)
    (x : Site c) (U : Config G c) :
    ∃ σ : Fin k → OptionStep l,
      outcome k C a / β * rawWeight G c β U ≤
        rawWeight G c β (stepField i x u σ * U) *
          onPatch (strip i x) (stripLoss G k) (stepField i x u σ * U) := by
  have z := zero_lt_one.trans_le b
  have y : a/n ≤ 1 := div_le_one_of_le₀ (t.trans (by exact_mod_cast p)) (by positivity)
  obtain ⟨σ,cost,gain⟩ := cheap_turns d s i r (by positivity) y m x U
  refine ⟨σ,?_⟩
  have w := change_weight z h _ _ cost
  have g := (outcome_le z j p).trans gain
  apply le_trans _ (mul_le_mul w g (by positivity) (bare_pos _ _).le)
  change outcome k C a / β * bare β U ≤ _
  unfold outcome
  exact le_of_eq (by ring)

def stripRate (k l : ℕ) (C a : ℝ) :=
  min 1 (outcome k C a / Fintype.card (Fin k → OptionStep l))

theorem stripRate_pos (k l : ℕ) (C : ℝ) (q : 0 < a) : 0 < stripRate k l C a := by
  have t : Nonempty (Fin k → OptionStep l) := ⟨fun _ => none⟩
  unfold stripRate outcome
  positivity

theorem bare_reward [NeZero k] (d : G.lieDim ≤ k) (s : 4 ∣ c.val)
    (i : 2*k < c.val) (b : 1 ≤ β) (p : 0 < n)
    (h : β ≤ (n:ℝ)^2) (j : (n:ℝ)^2 ≤ 4*β)
    (q : 0 < a) (t : a ≤ 1) {u : Fin l → G.El} (r : ∀ i, G.chord (u i) ≤ C/n)
    (m : ∀ v : G.Color, ∃ i, 2*(a/n)*‖v‖ ≤ ‖G.adjoint (u i) v-v‖)
    (x : Site c) (w : C(Config G c,ℝ)) (e : Uses (range (strip i x))ᶜ w)
    (z : ∀ U, 0 ≤ w U) :
    stripRate k l C a / β * (rawState G c β).mean w ≤
      (rawState G c β).mean (w * onPatch (strip i x) (stripLoss G k)) := by
  let F := onPatch (strip i x) (stripLoss G k)
  have y := shift_reward (YM.Wilson.prior G c) (rawPositive G c β) (stepField i x u)
    (show ∀ U, 0 ≤ F U from fun U => (stripLoss_range (U ∘ strip i x)).1)
    z (fun σ => change_outside i x (signedStep u ∘ σ) e)
    (bare_pointwise d s i b p h j q t r m x)
  apply le_trans _ y
  apply mul_le_mul_of_nonneg_right _ ((rawState G c β).pos w z)
  rw [div_right_comm (outcome k C a)]
  exact div_le_div_of_nonneg_right (min_le_right _ _) (zero_le_one.trans b)

theorem bare_layers (s : G.Simple) :
    ∃ R : ℕ, 0 < R ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ (c : Side), 4 ∣ c.val → R ≤ c.val → ∀ β : ℝ, 1 ≤ β →
        ∃ δ : Site c → C(Config G c,ℝ), Nonempty (Layers (rawState G c β) height δ R (η/β)) ∧
          ∀ x U, Turns (colorWalk U) x R (δ x U) := by
  let k := G.lieDim
  have d : G.lieDim ≤ k := le_rfl
  have a : 0 < k := by
    have := s.nontrivial_color
    have t : 0 < Module.finrank ℝ G.Color := Module.finrank_pos
    rwa [finrank_euclideanSpace,Fintype.card_fin] at t
  have : NeZero k := ⟨a.ne'⟩
  obtain ⟨l,_,C,y,_,q,t,u⟩ := small_rotations s
  have r : 0 < duration (2*k) := by unfold duration; omega
  refine ⟨duration (2*k),r,stripRate k l C y,stripRate_pos _ _ _ q,min_le_left _ _,?_⟩
  intro c h o β b
  have i : 2*k < c.val := by unfold duration at o; omega
  obtain ⟨n,p,j,w⟩ := root_steps b
  obtain ⟨V,v,m⟩ := u n p
  have sep (x z : Site c) (e : height z + duration (2*k) ≤ height x) :=
    strip_disjoint i x z (by omega)
  refine ⟨fun x => onPatch (strip i x) (stripLoss G k),⟨?_⟩,stripLoss_turns i⟩
  exact rewardLayers _ (fun x => range (strip i x)) sep
    (fun _ => onPatch_local _ _) (fun x U => (stripLoss_range (U ∘ strip i x)).2)
    (bare_reward d h i b p j w q t v m)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.bare_pointwise
#print axioms WilsonPublicCheck.Blocking.bare_reward
#print axioms WilsonPublicCheck.Blocking.bare_layers
