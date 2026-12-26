import math.JacobiReadout

/-!
# Elapsed time from unordered records of an arbitrary scalar Jacobi law

On an interval without a zero of A, the observable ratio x = B / A
has positive derivative 1 / A². Sorting by x and integrating A² against x
recovers elapsed time. The event type needs no time labels or ordering.
-/

namespace Theory.JacobiEvolution.Relational
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

def Record.coordinate (p : Record) := p.B / p.A

variable {E : Type*}

/-- Read a quantity at a given value of an observable coordinate.
Only occupied fibers will matter. The proof shows the choice is immaterial. -/
def lookup (index value : E → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ e, index e = x then value h.choose else 0

theorem lookup_eq {index value : E → ℝ} {x c : ℝ} (m : x ∈ range index)
    (h : ∀ e, index e = x → value e = c) : lookup index value x = c := by
  have a : ∃ e, index e = x := m
  rw [lookup,dite_eq_left a]
  exact h _ a.choose_spec

def weight (P : E → Record) :=
  lookup (fun e => (P e).coordinate) (fun e => (P e).A^2)

/-- This definition takes only a collection of probabilities and an event. -/
def time (P : E → Record) (e : E) :=
  ∫ x in (0:ℝ)..(P e).coordinate, weight P x

def ratio (F : Tidal 1) (t : ℝ) := B F 0 t / A F 0 t

theorem ratio_zero (F : Tidal 1) : ratio F 0 = 0 := by
  simp [ratio,B,J,initial F.cont]

theorem rate_A (F : Tidal 1) (t : ℝ) :
    HasDerivAt (A F 0) (V F.K 0 (1,0) t 0 0) t :=
  (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 (1,0) t).velocity 0 0

theorem rate_B (F : Tidal 1) (t : ℝ) :
    HasDerivAt (B F 0) (V F.K 0 (0,1) t 0 0) t :=
  (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 (0,1) t).velocity 0 0

theorem unit_area (F : Tidal 1) (t : ℝ) :
    A F 0 t * V F.K 0 (0,1) t 0 0 - V F.K 0 (1,0) t 0 0 * B F 0 t = 1 := by
  have w := wronskian F.symm (deviation F.cont 0 (1,0)) (deviation F.cont 0 (0,1)) 0 t
  have start (z : Data 1) : J F.K 0 z 0 = z.1 := congrArg Prod.fst (initial F.cont 0 z)
  have speed (z : Data 1) : V F.K 0 z 0 = z.2 := congrArg Prod.snd (initial F.cont 0 z)
  rw [start,speed,start,speed] at w
  simpa [A,B,Matrix.mul_apply] using congrArg (fun X : Screen 1 => X 0 0) w

theorem ratio_rate {F : Tidal 1} {t : ℝ} (a : A F 0 t ≠ 0) :
    HasDerivAt (ratio F) (1 / A F 0 t ^ 2) t := by
  apply ((rate_B F t).div (rate_A F t) a).congr_deriv
  rw [mul_comm _ (A F 0 t),mul_comm (B F 0 t),unit_area]

/-- A candidate physical interpretation, used only to verify the
probability-only formula. The parameter may run on any open interval. -/
structure Describes (P : E → Record) (F : Tidal 1) (τ : E → ℝ) : Prop where
  domain : IsOpen (range τ)
  interval : Convex ℝ (range τ)
  launch : 0 ∈ range τ
  regular : ∀ t ∈ range τ, A F 0 t ≠ 0
  data : ∀ e, P e = sample F 0 (τ e)

theorem open_range {I : Set ℝ} {f : ℝ → ℝ} (o : IsOpen I) (c : Convex ℝ I)
    (con : ContinuousOn f I) (inc : StrictMonoOn f I) : IsOpen (f '' I) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨a,b,ab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds ht)
  obtain ⟨u,au,ut⟩ := exists_between ab.1
  obtain ⟨v,tv,vb⟩ := exists_between ab.2
  have hu := sub (show u ∈ Ioo a b from ⟨au,ut.trans ab.2⟩)
  have hv := sub (show v ∈ Ioo a b from ⟨ab.1.trans tv,vb⟩)
  exact mem_of_superset (Icc_mem_nhds (inc hu ht ut) (inc ht hv tv))
    (c.isPreconnected.intermediate_value hu hv con)

namespace Describes
variable {P : E → Record} {F : Tidal 1} {τ : E → ℝ} (h : Describes P F τ)
include h

theorem coordinate (e : E) : (P e).coordinate = ratio F (τ e) := by
  rw [h.data,Record.coordinate,read_A,read_B,ratio]

theorem continuous : ContinuousOn (ratio F) (range τ) :=
  fun t ht => (ratio_rate (h.regular t ht)).continuousAt.continuousWithinAt

theorem ordered : StrictMonoOn (ratio F) (range τ) := by
  apply strictMonoOn_of_deriv_pos h.interval h.continuous
  intro t ht
  have a := h.regular t (interior_subset ht)
  rw [(ratio_rate a).deriv]
  exact one_div_pos.mpr (sq_pos_of_ne_zero a)

theorem before (e f : E) : (P e).coordinate < (P f).coordinate ↔ τ e < τ f := by
  rw [h.coordinate,h.coordinate]
  exact h.ordered.lt_iff_lt (mem_range_self e) (mem_range_self f)

theorem weight_at {t : ℝ} (ht : t ∈ range τ) : weight P (ratio F t) = A F 0 t ^ 2 := by
  refine lookup_eq ?_ ?_
  · obtain ⟨e,rfl⟩ := ht
    exact ⟨e,h.coordinate e⟩
  · intro e he
    have eq := h.ordered.injOn (mem_range_self e) ht ((h.coordinate e).symm.trans he)
    rw [h.data e,read_A,eq]

theorem image_open : IsOpen (ratio F '' range τ) :=
  open_range h.domain h.interval h.continuous h.ordered

theorem inverse_cont {x : ℝ} (hx : x ∈ ratio F '' range τ) :
    ContinuousAt (Function.invFunOn (ratio F) (range τ)) x := by
  let g := Function.invFunOn (ratio F) (range τ)
  have left : LeftInvOn g (ratio F) (range τ) := h.ordered.injOn.leftInvOn_invFunOn
  have mono : StrictMonoOn g (ratio F '' range τ) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ lt
    rw [left hu,left hv]
    exact (h.ordered.lt_iff_lt hu hv).mp lt
  have image : g '' (ratio F '' range τ) = range τ :=
    h.ordered.injOn.invFunOn_image (Subset.refl _)
  exact mono.continuousAt_of_image_mem_nhds (h.image_open.mem_nhds hx)
    (by rw [image]; exact h.domain.mem_nhds (Function.invFunOn_mem hx))

theorem weight_cont : ContinuousOn (weight P) (ratio F '' range τ) := by
  let g := Function.invFunOn (ratio F) (range τ)
  have left : LeftInvOn g (ratio F) (range τ) := h.ordered.injOn.leftInvOn_invFunOn
  have c : ContinuousOn (fun x => A F 0 (g x) ^ 2) (ratio F '' range τ) := by
    apply h.image_open.continuousOn_iff.mpr
    intro x hx
    exact ((rate_A F (g x)).continuousAt.comp (h.inverse_cont hx)).pow 2
  refine c.congr ?_
  rintro _ ⟨t,ht,rfl⟩
  exact (h.weight_at ht).trans (by dsimp; rw [left ht])

theorem elapsed : time P = τ := by
  let T := fun x => ∫ r in (0:ℝ)..x, weight P r
  have zero : 0 ∈ ratio F '' range τ := ⟨0,h.launch,ratio_zero F⟩
  have ht (t : ℝ) (m : t ∈ range τ) : HasDerivAt (T ∘ ratio F) 1 t := by
    have img : ratio F t ∈ ratio F '' range τ := ⟨t,m,rfl⟩
    have sub := (h.interval.isPreconnected.image _ h.continuous).ordConnected.uIcc_subset zero img
    have u : HasDerivAt T (weight P (ratio F t)) (ratio F t) :=
      intervalIntegral.integral_hasDerivAt_right (h.weight_cont.mono sub).intervalIntegrable
        (h.weight_cont.stronglyMeasurableAtFilter h.image_open _ img)
        (h.image_open.continuousOn_iff.mp h.weight_cont img)
    apply (u.comp t (ratio_rate (h.regular t m))).congr_deriv
    rw [h.weight_at m,mul_one_div,div_self (pow_ne_zero 2 (h.regular t m))]
  have eq : EqOn (T ∘ ratio F) id (range τ) := by
    apply h.domain.eqOn_of_deriv_eq h.interval.isPreconnected
      (fun t m => (ht t m).differentiableAt.differentiableWithinAt)
      differentiableOn_id _ h.launch
    · simp [T,ratio_zero]
    · intro t m
      exact (ht t m).deriv.trans (hasDerivAt_id t).deriv.symm
  funext e
  rw [time,h.coordinate]
  exact eq (mem_range_self e)

end Describes

/-- Recover the first Jacobi column as a function of the inferred time. -/
def amplitude (P : E → Record) := lookup (time P) (fun e => (P e).A)

/-- Signed tidal coefficient inferred from records alone. -/
def tidal (P : E → Record) (e : E) :=
  -deriv (deriv (amplitude P)) (time P e) / (P e).A

theorem acceleration (F : Tidal 1) (t : ℝ) :
    deriv (deriv (A F 0)) t = -(F.K t 0 0 * A F 0 t) := by
  rw [show deriv (A F 0) = (fun s => V F.K 0 (1,0) s 0 0)
    from funext fun s => (rate_A F s).deriv]
  have d := (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 (1,0) t).law 0 0
  simpa [A,Matrix.mul_apply] using d.deriv

theorem Describes.recovery {P : E → Record} {F : Tidal 1} {τ : E → ℝ}
    (h : Describes P F τ) (e : E) : tidal P e = F.K (τ e) 0 0 := by
  have eq : amplitude P =ᶠ[𝓝 (τ e)] A F 0 := by
    filter_upwards [h.domain.mem_nhds (mem_range_self e)] with t ht
    rw [amplitude,h.elapsed]
    apply lookup_eq ht
    intro i hi
    rw [h.data,read_A,hi]
  rw [tidal,h.elapsed,eq.deriv.deriv_eq,acceleration,h.data,read_A,neg_neg,
    mul_div_cancel_right₀ _ (h.regular _ (mem_range_self e))]

/-- Every continuous scalar law admits such a branch near preparation. -/
theorem some_branch (F : Tidal 1) :
    ∃ I : Set ℝ, Describes (fun e : I => sample F 0 e.val) F (fun e => e.val) := by
  have one : A F 0 0 = 1 := by simp [A,J,initial F.cont]
  have nh := (rate_A F 0).continuousAt.eventually_ne (by rw [one]; exact one_ne_zero)
  obtain ⟨a,b,ab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
  have eq : range (fun e : Ioo a b => e.val) = Ioo a b := by ext; simp
  exact ⟨Ioo a b, by
    constructor
    · rw [eq]; exact isOpen_Ioo
    · rw [eq]; exact convex_Ioo a b
    · rw [eq]; exact ab
    · rw [eq]; exact fun _ ht => sub ht
    · intro; rfl⟩

end
end Theory.JacobiEvolution.Relational
