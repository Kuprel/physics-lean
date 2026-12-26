import CheckSpaced

/-!
# Simultaneous color movement at a quadratic action cost

For each link one chooses between the identity and a signed step.
The sign giving lower action has exactly the same displacement as
the other sign. The possible global changes form one fixed finite set.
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

variable {l : ℕ} {ε K : ℝ}

abbrev OptionStep (l : ℕ) := Option (Fin l × Bool)

def signedStep (u : Fin l → G.El) : OptionStep l → G.El
  | none => 1
  | some (i,false) => u i
  | some (i,true) => (u i)⁻¹

def chosen (U : Config G c) (e : Bond c) (u : Fin l → G.El) (K : ℝ)
    (i : OptionStep l) :=
  if energy (kick e (signedStep u i)*U) - energy U ≤ 3*K^2 then signedStep u i else 1

theorem chosen_cost (U : Config G c) (e : Bond c) (u : Fin l → G.El) (K : ℝ)
    (i : OptionStep l) :
    energy (kick e (chosen U e u K i)*U) - energy U ≤ 3*K^2 := by
  unfold chosen
  split
  · assumption
  · rw [kick_one,one_mul,sub_self]
    positivity

theorem chosen_step (b : 4 ∣ c.val) (U : Config G c) (e : Bond c)
    {u : Fin l → G.El} (q : ∀ i, G.chord (u i) ≤ K) (i : Fin l) :
    ∃ j : OptionStep l, chosen U e u K j = u i ∨ chosen U e u K j = (u i)⁻¹ := by
  obtain ⟨v,r,t⟩ := cheap_direction b e U (u i)
  have w := t.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (G.chord_nonneg _) (q i) 2) (by norm_num))
  rcases r with rfl|rfl
  · exact ⟨some (i,false),Or.inl (ite_eq_left w)⟩
  · exact ⟨some (i,true),Or.inr (ite_eq_left w)⟩

theorem displacement_inv (g : G.El) (v : G.Color) :
    ‖G.adjoint g⁻¹ v-v‖ = ‖G.adjoint g v-v‖ := by
  rw [← G.norm_adjoint g (G.adjoint g⁻¹ v-v),map_sub,← G.adjoint_mul,
    mul_inv_cancel,G.adjoint_one,norm_sub_rev]

theorem displacement_conj (g z : G.El) (v : G.Color) :
    ‖G.adjoint (z*g*z⁻¹) v-v‖ = ‖G.adjoint g (G.adjoint z⁻¹ v) - G.adjoint z⁻¹ v‖ := by
  rw [← G.norm_adjoint z (G.adjoint g _ - _),map_sub,← G.adjoint_mul z g,
    ← G.adjoint_mul,← G.adjoint_mul,mul_inv_cancel,G.adjoint_one]

theorem chosen_movement (b : 4 ∣ c.val) (U : Config G c) (e : Bond c)
    {u : Fin l → G.El} (q : ∀ i, G.chord (u i) ≤ K)
    (t : ∀ v : G.Color, ∃ i, 2*ε*‖v‖ ≤ ‖G.adjoint (u i) v - v‖)
    (z H : G.El) (v : G.Color) :
    ∃ i : OptionStep l, ε * ‖v‖ ≤
      ‖G.adjoint (z * chosen U e u K i * z⁻¹ * H) v - v‖ := by
  by_cases h : ε * ‖v‖ ≤ ‖G.adjoint H v - v‖
  · have y : chosen U e u K none = 1 := by simp [chosen,signedStep]
    exact ⟨none,by simpa only [y,mul_one,mul_inv_cancel,one_mul]⟩
  let w := G.adjoint H v
  obtain ⟨j,r⟩ := t (G.adjoint z⁻¹ w)
  rw [G.norm_adjoint,show ‖w‖ = ‖v‖ from G.norm_adjoint H v] at r
  obtain ⟨i,m⟩ := chosen_step b U e q j
  let y := z * chosen U e u K i * z⁻¹
  have l : 2*ε*‖v‖ ≤ ‖G.adjoint y w - w‖ := by
    unfold y
    rw [displacement_conj]
    rcases m with d|d
    · rwa [d]
    · rwa [d,displacement_inv]
  have p := norm_sub_le_norm_sub_add_norm_sub (G.adjoint y w) v w
  rw [norm_sub_rev v w] at p
  refine ⟨i,?_⟩
  rw [G.adjoint_mul]
  change ε*‖v‖ ≤ ‖G.adjoint y w - v‖
  change ¬ε*‖v‖ ≤ ‖w-v‖ at h
  linarith only [p,l,h]

def stepField (a : 2*k < c.val) (x : Site c) (u : Fin l → G.El)
    (σ : Fin k → OptionStep l) : Config G c :=
  parallel (changes a x) (signedStep u ∘ σ)

def stripLoss (G : Gauge) (k : ℕ) [NeZero k] : C(Strip (2*k) → G.El,ℝ) :=
  (turnLoss (rotate G) (rotate_cont G) (I := Fin k)).comp
    ⟨fun V => loops V ∘ evenSlot,
      continuous_pi fun i => (continuous_apply (evenSlot i)).comp (loopMap _ _).continuous⟩

theorem stripLoss_range [NeZero k] (V : Strip (2*k) → G.El) :
    stripLoss G k V ∈ Icc 0 1 :=
  turnLoss_range (rotate G) (rotate_cont G) (loops V ∘ evenSlot)

theorem stripLoss_turns [NeZero k] (a : 2*k < c.val) (x : Site c) (U : Config G c) :
    Turns (colorWalk U) x (duration (2*k)) (onPatch (strip a x) (stripLoss G k) U) := by
  intro v
  obtain ⟨i,h⟩ := turnLoss_attained (rotate G) (rotate_cont G)
    (loops (U ∘ strip a x) ∘ evenSlot) v
  refine ⟨_,?_,h⟩
  have t := color_route x U (excursion (evenSlot i).val) v
  rw [excursion_stop,strip_value a,excursion_length] at t
  exact t.pad (by unfold duration; omega)

theorem cheap_turns [NeZero k] (d : G.lieDim ≤ k) (b : 4 ∣ c.val) (a : 2*k < c.val)
    {u : Fin l → G.El} (q : ∀ i, G.chord (u i) ≤ K)
    (p : 0 < ε) (m : ε ≤ 1)
    (t : ∀ v : G.Color, ∃ i, 2*ε*‖v‖ ≤ ‖G.adjoint (u i) v-v‖)
    (x : Site c) (U : Config G c) :
    ∃ σ : Fin k → OptionStep l,
      energy (stepField a x u σ * U) - energy U ≤ (k:ℝ) * (3*K^2) ∧
      (ε/3^k)^2/8 ≤ onPatch (strip a x) (stripLoss G k) (stepField a x u σ * U) := by
  let z (i : Fin k) := stemValue (U ∘ strip a x) (evenSlot i).val
  let H (i : Fin k) := loops (U ∘ strip a x) (evenSlot i)
  let g (i : Fin k) := chosen U (changes a x i) u K
  let M (i : Fin k) (j : OptionStep l) := z i * g i j * (z i)⁻¹ * H i
  have l' : Module.finrank ℝ G.Color ≤ Fintype.card (Fin k) := by
    rw [finrank_euclideanSpace,Fintype.card_fin,Fintype.card_fin]
    exact d
  have e (i : Fin k) (v : G.Color) : ∃ j, ε * ‖v‖ ≤ ‖rotate G (M i j) v-v‖ :=
    chosen_movement b U _ q t _ _ v
  obtain ⟨τ,r⟩ := select_penalty (rotate G) (rotate_cont G) M p m l' e
  rw [Fintype.card_fin] at r
  let V (i : Fin k) := g i (τ i)
  have y (i : Fin k) : ∃ j, signedStep u j = V i := by
    unfold V g chosen
    split
    · exact ⟨τ i,rfl⟩
    · exact ⟨none,rfl⟩
  choose σ h using y
  have eq : stepField a x u σ = parallel (changes a x) V := by
    rw [stepField,show signedStep u ∘ σ = V from funext h]
  refine ⟨σ,?_⟩
  rw [eq,change_sum]
  constructor
  · have y := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => chosen_cost U (changes a x i) u K (τ i))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using y
  · have w : loops ((parallel (changes a x) V * U) ∘ strip a x) ∘ evenSlot =
        fun i => M i (τ i) := funext (change_loop a x V U)
    rw [← w] at r
    exact r

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.displacement_inv
#print axioms WilsonPublicCheck.Blocking.chosen_movement
#print axioms WilsonPublicCheck.Blocking.stripLoss_turns
#print axioms WilsonPublicCheck.Blocking.cheap_turns
