import math.WilsonFlux

/-!
# Flux through a cutoff surrounding several marked points

A linear functional obtained by integrating compactly supported
derivatives against fields smooth off finitely many points is
determined on cutoffs constant near those points by its values
around one point at a time. Only continuity away from the points
is needed.
-/

set_option autoImplicit false

namespace Theory.WilsonFlux
noncomputable section
open WilsonShell WilsonAxes MeasureTheory Set Filter Topology Function
open scoped ContDiff

variable {I : Type*} [DecidableEq I] {p : I → Point}
  {φ ψ : Cutoff} {s : Finset I} {i : I}

/-- A compactly supported smooth function indicating membership
in the specified subset in a neighbourhood of every marked point. -/
structure Patch (p : I → Point) (s : Finset I) (φ : Cutoff) : Prop extends Smooth φ where
  localValue : ∀ i, φ =ᶠ[𝓝 (p i)] (fun _ => if i ∈ s then 1 else 0)

namespace Patch

theorem flat (h : Patch p s φ) : Flat p φ :=
  ⟨h.toSmooth,fun i => ⟨_,h.localValue i⟩⟩

theorem near_one (h : Patch p s φ) (k : i ∈ s) : φ =ᶠ[𝓝 (p i)] (fun _ => 1) := by
  simpa only [ite_eq_left k] using h.localValue i

theorem off (h : Patch p s φ) (k : i ∉ s) : p i ∉ tsupport φ := by
  rw [notMem_tsupport_iff_eventuallyEq]
  change φ =ᶠ[𝓝 (p i)] (fun _ => 0)
  simpa only [ite_eq_right k] using h.localValue i

theorem remove (h : Patch p (insert i s) φ) (a : i ∉ s) (k : Patch p {i} ψ) :
    Patch p s (φ-ψ) := by
  refine ⟨h.toSmooth.sub k.toSmooth,?_⟩
  intro j
  filter_upwards [h.localValue j,k.localValue j] with y u v
  by_cases e : j = i
  · subst j
    simp [u,v,a]
  simp [u,v,e]

theorem single [Finite I] (e : Injective p) (i : I) : ∃ φ, Patch p {i} φ := by
  let K := p '' ({i} : Set I)ᶜ
  have m : p i ∈ Kᶜ := by
    rintro ⟨j,h,k⟩
    exact h (e k)
  have z : IsClosed K := ((Set.toFinite _).image _).isClosed
  obtain ⟨r,hr,d⟩ := Metric.mem_nhds_iff.mp (z.isOpen_compl.mem_nhds m)
  let b : ContDiffBump (p i) := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨b,⟨b.contDiff,b.hasCompactSupport⟩,?_⟩
  intro j
  by_cases k : j = i
  · subst j
    simp only [Finset.mem_singleton,ite_true]
    exact b.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self b.rIn_pos)
  have a : r ≤ dist (p j) (p i) :=
    le_of_not_gt fun q => d (Metric.mem_ball.mpr q) (mem_image_of_mem _ k)
  have f : b.rOut < dist (p j) (p i) := by change r/2 < _; linarith
  filter_upwards [(continuousAt_id.dist (continuousAt_const (y:=p i))).eventually
    (lt_mem_nhds f)] with y hy
  simp only [Finset.mem_singleton,ite_eq_right k]
  exact b.zero_of_le_dist (le_of_lt hy)

end Patch


def balance (F : Fin 4 → Point → ℂ) (φ : Cutoff) :=
  -∑ a : Fin 4, form (axis a) φ (F a)

variable {F G : Fin 4 → Point → ℂ}

omit [DecidableEq I] in
theorem balance_congr (h : Flat p φ) (e : ∀ a x, x ∉ range p → F a x = G a x) :
    balance F φ = balance G φ := by
  unfold balance
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards with x
  by_cases b : x ∈ range p
  · obtain ⟨i,rfl⟩ := b
    simp [weight,h.vanish]
  rw [weight,weight,e a x b]

omit [DecidableEq I] in
theorem balance_sub (u : ∀ a, Regular p (F a)) (h : Flat p φ) (k : Flat p ψ) :
    balance F (φ-ψ) = balance F φ - balance F ψ := by
  have e (a : Fin 4) := h.form_sub k (u a) (axis a)
  simp only [balance,e,Finset.sum_sub_distrib]
  abel

theorem balance_patch [Finite I] (e : Injective p) (u : ∀ a, Regular p (F a))
    (g : I → ℂ) (one : ∀ i φ, Patch p {i} φ → balance F φ = g i)
    (a : s.Nonempty) (h : Patch p s φ) : balance F φ = ∑ i ∈ s, g i := by
  induction s using Finset.induction_on generalizing φ with
  | empty => simp at a
  | @insert i s k ih =>
    rcases s.eq_empty_or_nonempty with rfl|b
    · simpa using one i φ h
    obtain ⟨ψ,m⟩ := Patch.single e i
    have l := ih b (h.remove k m)
    rw [balance_sub u h.flat m.flat,one _ _ m] at l
    rw [Finset.sum_insert k,← l]
    abel



variable {L : ℝ}

theorem cutoff_patch (l : 0 < L) (i : ∀ j ∈ s, ‖p j‖ < L/16)
    (o : ∀ j ∉ s, L/8 < ‖p j‖) : Patch p s (cutoff L) := by
  refine ⟨smooth_cutoff l,?_⟩
  intro j
  by_cases b : j ∈ s
  · simpa only [ite_eq_left b] using inside l (i j b)
  simpa only [ite_eq_right b] using outside l (o j b)

omit [DecidableEq I] in
theorem balance_bound (l : 0 < L) (h : Flat p (cutoff L)) (u : ∀ a, Regular p (F a))
    (M b : Fin 4 → ℝ)
    (g : ∀ a x, L/16 ≤ ‖x‖ → ‖x‖ ≤ L/8 → |(F a x).re - b a| ≤ M a) :
    |(balance F (cutoff L)).re| ≤ L^3 * ∑ a, cost (axis a) bump * M a := by
  rw [balance,Complex.neg_re,abs_neg,Complex.re_sum,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  have k := form_bound h (u a) (axis a) (b:=b a) (B:=M a)
    (fun x d => g a x (band l d).1 (band l d).2)
  rwa [surface_cost l,mul_assoc] at k


end
end Theory.WilsonFlux
