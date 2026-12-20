import math.CoupledClock

/-!
# A dynamical test on the probability reports

Use the derived time to differentiate the signed position blocks.
The resulting force formula uses products and differences, even at a
focus. The converse uses a local uniqueness argument for the Jacobi
initial value problem on the actual observed interval.
-/

namespace Theory.JacobiEvolution.Coupled
noncomputable section
open Matrix Set Filter Topology Raychaudhuri
open scoped Matrix.Norms.Operator

variable {m : ℕ} [NeZero m] {E : Type*} (r : Fin m) (P : E → Report m)

def leftBlock := curve (time r P) (fun e => (P e).A)
def rightBlock := curve (time r P) (fun e => (P e).B)

/-- Neither position block has to be inverted. -/
def force (t : ℝ) :=
  deriv (deriv (rightBlock r P)) t * (deriv (leftBlock r P) t)ᵀ -
  deriv (deriv (leftBlock r P)) t * (deriv (rightBlock r P) t)ᵀ

structure Test : Prop where
  domain : IsOpen (range (time r P))
  interval : Convex ℝ (range (time r P))
  launch : 0 ∈ range (time r P)
  regular : ∀ t ∈ range (time r P), 0 < deriv (rightBlock r P) t r r
  data : ∀ e, P e = encode (leftBlock r P (time r P e)) (rightBlock r P (time r P e))
  left_start : leftBlock r P 0 = 1 ∧ deriv (leftBlock r P) 0 = 0
  right_start : rightBlock r P 0 = 0 ∧ deriv (rightBlock r P) 0 = 1
  left_law : ∀ t ∈ range (time r P),
    Deviation (leftBlock r P) (deriv (leftBlock r P)) (force r P) t
  right_law : ∀ t ∈ range (time r P),
    Deviation (rightBlock r P) (deriv (rightBlock r P)) (force r P) t

def Compatible := Test r P ∧ ∃ k : ℝ → Screen m,
  Continuous k ∧ (∀ t, (k t).IsSymm) ∧ EqOn k (force r P) (range (time r P))

variable {r P} {F : Tidal m} {τ : E → ℝ}

namespace Describes
variable (h : Describes r P F τ)
include h

theorem left_eq {t : ℝ} (ht : t ∈ range τ) : leftBlock r P =ᶠ[𝓝 t] A F := by
  filter_upwards [h.domain.mem_nhds ht] with u hu
  rw [leftBlock,h.elapsed]
  apply curve_eq hu
  intro e he
  rw [h.data,read_A,he]

theorem right_eq {t : ℝ} (ht : t ∈ range τ) : rightBlock r P =ᶠ[𝓝 t] B F := by
  filter_upwards [h.domain.mem_nhds ht] with u hu
  rw [rightBlock,h.elapsed]
  apply curve_eq hu
  intro e he
  rw [h.data,read_B,he]

theorem left_rate {t : ℝ} (ht : t ∈ range τ) : deriv (leftBlock r P) =ᶠ[𝓝 t] C F := by
  have a : deriv (A F) = C F := funext fun s => (deviation F.cont 0 (1,0) s).velocity.deriv
  exact (h.left_eq ht).deriv.trans (EventuallyEq.of_eq a)

theorem right_rate {t : ℝ} (ht : t ∈ range τ) : deriv (rightBlock r P) =ᶠ[𝓝 t] D F := by
  have a : deriv (B F) = D F := funext fun s => (deviation F.cont 0 (0,1) s).velocity.deriv
  exact (h.right_eq ht).deriv.trans (EventuallyEq.of_eq a)

theorem recovery {t : ℝ} (ht : t ∈ range τ) : force r P t = F.K t := by
  have a : deriv (C F) t = -(F.K t * A F t) := (deviation F.cont 0 (1,0) t).law.deriv
  have b : deriv (D F) t = -(F.K t * B F t) := (deviation F.cont 0 (0,1) t).law.deriv
  erw [force,(h.left_rate ht).deriv_eq,(h.right_rate ht).deriv_eq,
    (h.left_rate ht).eq_of_nhds,(h.right_rate ht).eq_of_nhds,a,b]
  calc
    _ = F.K t * (A F t * (D F t)ᵀ - B F t * (C F t)ᵀ) := by noncomm_ring
    _ = _ := by rw [area,mul_one]

theorem test : Test r P := by
  have same : range (time r P) = range τ := by rw [h.elapsed]
  refine ⟨same.symm ▸ h.domain,same.symm ▸ h.interval,same.symm ▸ h.launch,?_,?_,?_,?_,?_,?_⟩
  · rw [same]
    intro t ht
    rw [(h.right_rate ht).eq_of_nhds]
    exact h.chart t ht
  · intro e
    rw [h.elapsed,(h.left_eq (mem_range_self e)).eq_of_nhds,
      (h.right_eq (mem_range_self e)).eq_of_nhds,h.data,sample_eq]
  · rw [(h.left_eq h.launch).eq_of_nhds,(h.left_rate h.launch).eq_of_nhds]
    exact parallel_start F.cont 0
  · rw [(h.right_eq h.launch).eq_of_nhds,(h.right_rate h.launch).eq_of_nhds]
    simp [B,D,JacobiEvolution.J,V,initial F.cont]
  · rw [same]
    intro t ht
    have d := deviation F.cont 0 (1,0) t
    constructor
    · rw [(h.left_rate ht).eq_of_nhds]
      exact d.velocity.congr_of_eventuallyEq (h.left_eq ht)
    · rw [h.recovery ht,(h.left_eq ht).eq_of_nhds]
      exact d.law.congr_of_eventuallyEq (h.left_rate ht)
  · rw [same]
    intro t ht
    have d := deviation F.cont 0 (0,1) t
    constructor
    · rw [(h.right_rate ht).eq_of_nhds]
      exact d.velocity.congr_of_eventuallyEq (h.right_eq ht)
    · rw [h.recovery ht,(h.right_eq ht).eq_of_nhds]
      exact d.law.congr_of_eventuallyEq (h.right_rate ht)

theorem fit : EqOn F.K (force r P) (range (time r P)) := by
  rw [h.elapsed]
  exact fun _ ht => (h.recovery ht).symm

theorem compatible : Compatible r P := ⟨h.test,F.K,F.cont,F.symm,h.fit⟩

end Describes

private theorem transport_on {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] {I : Set ℝ} (o : IsOpen I) (c : Convex ℝ I)
    (z : 0 ∈ I) {L : ℝ → H →L[ℝ] H} (con : Continuous L) {Z : ℝ → H}
    (dz : ∀ s ∈ I, HasDerivAt Z (L s (Z s)) s) {t : ℝ} (m₀ : t ∈ I) :
    Z t = Dyson.U L 0 t (Z 0) := by
  let f := fun s => Dyson.U L s t (Z s)
  have df (s : ℝ) (hs : s ∈ I) : HasDerivAt f 0 s := by
    apply ((Dyson.reverse_rate con s t).clm_apply (dz s hs)).congr_deriv
    simp
  have eq : EqOn f (fun _ => f 0) I := by
    apply o.eqOn_of_deriv_eq c.isPreconnected
      (fun s hs => (df s hs).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) _ z
    · rfl
    · exact fun s hs => (df s hs).deriv.trans (hasDerivAt_const s (f 0)).deriv.symm
  have e := eq m₀
  change Dyson.U L t t (Z t) = Dyson.U L 0 t (Z 0) at e
  rw [Dyson.initial t con,one_apply_eq_self] at e
  exact e

/-- A solution on an open interval is fixed by the values at launch. -/
theorem local_unique {I : Set ℝ} (o : IsOpen I) (c : Convex ℝ I) (z : 0 ∈ I)
    {X Y : ℝ → Screen m} (d : ∀ t ∈ I, Deviation X Y F.K t)
    {t : ℝ} (m₀ : t ∈ I) :
    (X t,Y t) = evolve F.K 0 (X 0,Y 0) t := by
  exact transport_on o c z (continuous_generator F.K F.cont) (Z := fun s => (X s,Y s))
    (fun s hs => (d s hs).velocity.prodMk (d s hs).law) m₀

theorem Test.realize (h : Test r P) (fit : EqOn F.K (force r P) (range (time r P))) :
    Describes r P F (time r P) := by
  have col {X : ℝ → Screen m}
      (d : ∀ t ∈ range (time r P), Deviation X (deriv X) (force r P) t)
      {t : ℝ} (ht : t ∈ range (time r P)) :
      (X t,deriv X t) = evolve F.K 0 (X 0,deriv X 0) t := by
    apply local_unique h.domain h.interval h.launch _ ht
    intro s hs
    refine ⟨(d s hs).velocity,?_⟩
    rw [fit hs]
    exact (d s hs).law
  have l {t : ℝ} (ht : t ∈ range (time r P)) :
      (leftBlock r P t,deriv (leftBlock r P) t) = (A F t,C F t) := by
    rw [col h.left_law ht,h.left_start.1,h.left_start.2]
    rfl
  have b {t : ℝ} (ht : t ∈ range (time r P)) :
      (rightBlock r P t,deriv (rightBlock r P) t) = (B F t,D F t) := by
    rw [col h.right_law ht,h.right_start.1,h.right_start.2]
    rfl
  refine ⟨h.domain,h.interval,h.launch,?_,?_⟩
  · intro t ht
    rw [speed,← (Prod.mk.inj (b ht)).2]
    exact h.regular t ht
  · intro e
    rw [sample_eq,← (Prod.mk.inj (l (mem_range_self e))).1,
      ← (Prod.mk.inj (b (mem_range_self e))).1]
    exact h.data e

theorem coupled_iff : Compatible r P ↔ ∃! τ : E → ℝ, ∃ F, Describes r P F τ := by
  constructor
  · rintro ⟨h,k,c,s,fit⟩
    refine ⟨time r P,⟨⟨k,c,s⟩,h.realize fit⟩,?_⟩
    rintro τ ⟨_,d⟩
    exact d.elapsed.symm
  · rintro ⟨_,⟨_,d⟩,_⟩
    exact d.compatible

end
end Theory.JacobiEvolution.Coupled
