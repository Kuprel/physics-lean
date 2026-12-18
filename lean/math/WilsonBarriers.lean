import math.WilsonWalk
import math.MarkovAverage

/-!
# Exponential attenuation through separated layers

A bounded vector source can depend on the full random environment.
The required loss at a layer is averaged only against weights from
strictly higher layers. The walk may cross a layer more than once.
There is no assumption on the time taken to reach the source.
-/

set_option autoImplicit false

namespace Theory.WilsonWalk
noncomputable section
open Finset MarkovAverage

variable {X J E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype J] [TopologicalSpace Ω] {B : Board X J}

/-- The height changes by at most one toward the source. On a layer
at a positive multiple of D, keep a fraction 1−δ of the incoming
weight. All the layers share the same strict contraction of its mean. -/
structure Layers (μ : Law Ω) (height : X → ℕ) (δ : X → C(Ω,ℝ)) (D : ℕ) (η : ℝ) where
  eligible : ℕ → C(Ω,ℝ) → Prop
  start : ∀ j, eligible j 1
  positive : ∀ j w, eligible j w → ∀ ω, 0 ≤ w ω
  relax : ∀ j w, eligible (j+1) w → eligible j w
  keep : ∀ j w, eligible (j+1) w → ∀ x, height x = (j+1)*D → eligible j (w - w*δ x)
  drop : ∀ j w, eligible (j+1) w → ∀ x, height x = (j+1)*D →
    μ.mean (w - w*δ x) ≤ (1-η)*μ.mean w

variable {height : X → ℕ} {μ : Law Ω} {δ : X → C(Ω,ℝ)} {D R : ℕ} {η : ℝ}

def factor (B : Board X J) (R : ℕ) (η : ℝ) := 1-B.chance^R*η

theorem factor_range (B : Board X J) (R : ℕ) (p : 0 < η) (q : η ≤ 1) :
    0 ≤ factor B R η ∧ factor B R η < 1 :=
  ⟨sub_nonneg.mpr (mul_le_one₀ (pow_le_one₀ B.positive.le B.chance_le) p.le q),
    sub_lt_self _ (mul_pos (pow_pos B.positive R) p)⟩

omit [Fintype J] in
theorem Layers.mass (c : Layers μ height δ D η) {j : ℕ} {w : C(Ω,ℝ)}
    (h : c.eligible j w) : 0 ≤ μ.mean w := μ.pos _ (c.positive _ _ h)

/-- Scalar comparison for the mean norm. At a layer the stationary
path in the scalar walk pays for the change of weight. -/
theorem Layers.cross (c : Layers μ height δ D η) (s : B.Slow height)
    (r : 0 < R) (d : R ≤ D) (p : 0 < η) (q : η ≤ 1)
    (F : C(Ω,ℝ) → ℕ → X → ℝ)
    (cap : ∀ w, (∀ ω, 0 ≤ w ω) → ∀ n x, F w n x ≤ μ.mean w)
    (far : ∀ w n x, n < height x → F w n x = 0)
    (step : ∀ w, (∀ ω, 0 ≤ w ω) → ∀ n x, F w (n+1) x ≤ B.average (F w n) x)
    (cost : ∀ w, (∀ ω, 0 ≤ w ω) → ∀ n x, F w (n+R) x ≤ B.walk (F w n) R x -
      B.chance^R * (F w n x - F (w - w * δ x) n x)) (n j : ℕ) (w : C(Ω,ℝ))
    (x : X) (h : c.eligible j w) (b : j*D ≤ height x) :
    F w n x ≤ factor B R η ^ j * μ.mean w := by
  have z := (factor_range B R p q).1
  induction n using Nat.strong_induction_on generalizing j w x with
  | h n ih =>
    have u := c.positive _ _ h
    by_cases v : n < height x
    · rw [far w n x v]
      exact mul_nonneg (pow_nonneg z _) (c.mass h)
    by_cases a : j * D < height x
    · obtain _|m := n
      · omega
      apply (step w u m x).trans
      apply Board.average_le
      exact fun i => ih m (by omega) j w (B.next x i) h (by have := s x i; omega)
    rcases j with _|j
    · simpa using cap w u n x
    have t : height x = (j+1)*D := le_antisymm (le_of_not_gt a) b
    have y : j*D+R ≤ height x := by rw [t,Nat.succ_mul];omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show R ≤ n by omega)
    have e := ih m (by omega) j (w - w*δ x) x (c.keep _ _ h _ t) (by omega)
    have f := e.trans (mul_le_mul_of_nonneg_left (c.drop _ _ h _ t) (pow_nonneg z _))
    have g := B.walk_bound s (fun y a => ih m (by omega) j w y
      (c.relax j w h) a) y
    apply (cost w u m x).trans
    rw [pow_succ]
    unfold factor at f g ⊢
    linarith only [g,mul_le_mul_of_nonneg_left f (pow_nonneg B.positive.le R)]



section

variable (T : Ω → Rotation B E) (f : X → C(Ω,E))

def SmoothTurns : Prop :=
  ∀ (x : X) (i : J) (v : C(Ω,E)), Continuous fun ω => (T ω).act x i (v ω)

omit [Fintype J] in
theorem law_order {g h : C(Ω,ℝ)} (e : ∀ ω, g ω ≤ h ω) : μ.mean g ≤ μ.mean h := by
  rw [← sub_nonneg,← map_sub]
  exact μ.pos (h-g) (fun ω => sub_nonneg.mpr (e ω))

variable {T} (u : SmoothTurns T)

include u in
theorem flow_cont (n : ℕ) (x : X) :
    Continuous fun ω => (T ω).flow (fun y => f y ω) n x := by
  induction n generalizing x with
  | zero => exact (f x).continuous
  | succ n ih =>
    simp only [Rotation.flow,Rotation.advance]
    apply continuous_const.smul
    exact continuous_finsetSum _ fun i _ => u x i ⟨_,ih (B.next x i)⟩

def fieldNorm (u : SmoothTurns T) (n : ℕ) (x : X) : C(Ω,ℝ) :=
  ⟨_,(flow_cont f u n x).norm⟩

def costAt (u : SmoothTurns T) (μ : Law Ω) (w : C(Ω,ℝ)) (n : ℕ) (x : X) :=
  μ.mean (w * fieldNorm f u n x)

def walkMap (B : Board X J) (g : X → C(Ω,ℝ)) : ℕ → X → C(Ω,ℝ)
  | 0 => g
  | n+1 => fun x => B.chance • ∑ j, walkMap B g n (B.next x j)

theorem walkMap_apply (g : X → C(Ω,ℝ)) (n : ℕ) (x : X) (ω : Ω) :
    walkMap B g n x ω = B.walk (fun y => g y ω) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walkMap,Board.walk,Board.average,ContinuousMap.smul_apply,
      ContinuousMap.sum_apply,smul_eq_mul,ih]

theorem walkMap_mean (g : X → C(Ω,ℝ)) (n : ℕ) (x : X) (w : C(Ω,ℝ)) :
    μ.mean (w * walkMap B g n x) = B.walk (fun y => μ.mean (w*g y)) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walkMap,Board.walk,Board.average,mul_smul_comm,Finset.mul_sum,map_smul,
      smul_eq_mul,map_sum,ih]

theorem cost_cap (a : ∀ x ω, ‖f x ω‖ ≤ 1) (w : C(Ω,ℝ)) (z : ∀ ω, 0 ≤ w ω)
    (n : ℕ) (x : X) : costAt f u μ w n x ≤ μ.mean w := by
  apply law_order
  intro ω
  apply mul_le_of_le_one_right (z ω)
  change ‖(T ω).flow (fun y => f y ω) n x‖ ≤ 1
  induction n generalizing x with
  | zero => exact a x ω
  | succ n ih =>
    rw [Rotation.flow]
    exact ((T ω).advance_norm _ _).trans (Board.average_le (fun _ => ih _))

theorem cost_far (s : B.Slow height) (a : ∀ x, 0 < height x → ∀ ω, f x ω = 0)
    (w : C(Ω,ℝ)) (n : ℕ) (x : X) (r : n < height x) :
    costAt f u μ w n x = 0 := by
  have j : fieldNorm f u n x = 0 := by
    ext ω
    change ‖(T ω).flow (fun y => f y ω) n x‖ = 0
    rw [(T ω).speed s (f:=fun y => f y ω) (fun y b => a y b ω) r,norm_zero]
  rw [costAt,j,mul_zero,map_zero]

theorem cost_step (w : C(Ω,ℝ)) (z : ∀ ω, 0 ≤ w ω) (n : ℕ) (x : X) :
    costAt f u μ w (n+1) x ≤ B.average (costAt f u μ w n) x := by
  apply le_trans _ (walkMap_mean (μ:=μ) (B:=B) (fieldNorm f u n) 1 x w).le
  apply law_order
  intro ω
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,walkMap_apply]
  apply mul_le_mul_of_nonneg_left _ (z ω)
  exact (T ω).advance_norm ((T ω).flow (fun y => f y ω) n) x

theorem cost_layer (a : ∀ x ω, Turns (T ω) x R (δ x ω))
    (w : C(Ω,ℝ)) (z : ∀ ω, 0 ≤ w ω) (n : ℕ) (x : X) :
    costAt f u μ w (n+R) x ≤ B.walk (costAt f u μ w n) R x -
      B.chance^R * (costAt f u μ w n x - costAt f u μ (w - w * δ x) n x) := by
  let g := fieldNorm f u n
  have e : costAt f u μ w (n+R) x ≤
      μ.mean (w*walkMap B g R x - (B.chance^R) • (w*g x - (w-w*δ x)*g x)) := by
    apply law_order
    intro ω
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      smul_eq_mul,walkMap_apply,g,fieldNorm,ContinuousMap.coe_mk,Rotation.flow_add]
    linarith only [mul_le_mul_of_nonneg_left
      ((a x ω).loss ((T ω).flow (fun y => f y ω) n)) (z ω)]
  rw [map_sub,walkMap_mean,map_smul,smul_eq_mul,map_sub] at e
  exact e


/-- The bound is uniform in the averaging time n and in the initial
field, even for a source chosen as a function of the environment. -/
theorem Layers.attenuation (c : Layers μ height δ D η) (s : B.Slow height)
    (r : 0 < R) (d : R ≤ D) (p : 0 < η) (q : η ≤ 1)
    (a : ∀ x ω, Turns (T ω) x R (δ x ω))
    (b : ∀ x ω, ‖f x ω‖ ≤ 1) (z : ∀ x, 0 < height x → ∀ ω, f x ω = 0)
    (n j : ℕ) (x : X) (h : j*D ≤ height x) :
    μ.mean (fieldNorm f u n x) ≤ factor B R η ^ j := by
  have y := c.cross s r d p q (costAt f u μ) (cost_cap f u b) (cost_far f u s z)
    (cost_step f u) (cost_layer f u a) n j 1 x (c.start j) h
  rwa [costAt,one_mul,μ.one,mul_one] at y

end


end
end Theory.WilsonWalk
