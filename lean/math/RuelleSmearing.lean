import math.FilteredScattering

/-!
# From scalar propagation to localized operators

Work on either time ray. The kernel estimates here concern ordinary
complex functions of spacetime. Truncate the convolution to an open tube
of half the requested radius to leave room for the local source.
-/
namespace Theory.Ruelle.Smearing
open MeasureTheory Filter Set
open scoped Topology SchwartzMap
noncomputable section
attribute [local instance] event_haar

abbrev Test := 𝓢(Event,ℂ)

/-- Reverse both space and time on the incoming ray. -/
def orient {E : Type*} [Neg E] (past : Bool) (x : E) := if past then -x else x

def core (s : Set Velocity) (r t : ℝ) : Set Event :=
  ⋃ v ∈ s, {p | |p.1-t| < r*t ∧ dist p.2 (t • v) < r*t}

def region (past : Bool) (s : Set Velocity) (r t : ℝ) : Set Event :=
  orient past ⁻¹' core s r t

theorem measurable (past : Bool) (s : Set Velocity) (r t : ℝ) :
    MeasurableSet (region past s r t) := by
  have h : IsOpen (core s r t) := isOpen_iUnion fun v => isOpen_iUnion fun _ =>
    (isOpen_lt (show Continuous (fun p : Event => |p.1-t|) by fun_prop)
      (continuous_const (y := r*t))).inter
      (isOpen_lt (show Continuous (fun p : Event => dist p.2 (t • v)) by fun_prop)
        (continuous_const (y := r*t)))
  have c : Measurable (orient (E := Event) past) := by
    cases past
    · exact measurable_id
    · exact measurable_neg
  exact h.measurableSet.preimage c

theorem fits {s : Set Velocity} {d r t : ℝ} {a x : Event} {past : Bool}
    (ht : d/8 ≤ r/2*t) (ha : a ∈ region past s (r/2) t) (hx : x ∈ box d) :
    a + x ∈ orient past '' tube s r t := by
  have hx' : orient past x ∈ box d := by
    cases past <;> simpa [orient,box] using hx
  refine ⟨orient past a + orient past x,?_,by cases past <;> simp [orient,add_comm]⟩
  obtain ⟨v,hv,hu,h⟩ := mem_iUnion₂.mp (show orient past a ∈ core s (r/2) t from ha)
  constructor
  · rw [Prod.fst_add,add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith [hx'.1])
  refine ⟨v,hv,?_⟩
  rw [Prod.snd_add]
  apply (dist_triangle _ (orient past a).2 _).trans
  rw [dist_eq_norm,add_sub_cancel_left]
  linarith [hx'.2]

/-- The L¹ propagation estimates can be checked without any reference to
the Hilbert space, the translation representation or the local net. -/
structure Propagation (s : Set Velocity) (f : ℝ → Test) : Prop where
  size : ∀ past, Tame fun t => ∫ a, ‖f (orient past t) a‖
  tail : ∀ past, ∀ r > 0, Rapid fun t =>
    ∫ a in (region past s r t)ᶜ, ‖f (orient past t) a‖

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {W : World H} {A : Op H} {s : Set Velocity} {f : ℝ → Test}

def directed (N : Net H) (past : Bool) := if past then N.reflect else N

theorem alg (N : Net H) (past : Bool) (u : Set Event) :
    (directed N past).alg u = N.alg (orient past '' u) := by
  cases past
  · change N.alg u = N.alg (id '' u)
    rw [image_id]
  · rfl

omit [CompleteSpace H] in
theorem estimate (W : World H) (A : Op H) (g : Test) (u : Set Event) :
    ‖∫ a in u, W.integrand A g a‖ ≤ ‖∫ a in u, ‖g a‖‖ * ‖A‖ := by
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),← integral_mul_const]
  exact norm_integral_le_of_norm_le (g.integrable.norm.integrableOn.mul_const ‖A‖)
    (.of_forall (W.integrand_le A g))

omit [CompleteSpace H] in
theorem growth (W : World H) (A : Op H) (p : Propagation s f) (past : Bool) :
    Tame (fun t => W.filterOp A (f (orient past t))) := by
  exact (p.size past).product (Tame.const A) fun t => by
    simpa only [setIntegral_univ,World.filterOp] using estimate W A (f (orient past t)) univ

theorem truncate (R : Regular N W) {d r t : ℝ} (hd : A ∈ N.alg (box d))
    (hc : Continuous fun a => W.shift a A) (g : Test) (past : Bool) (s : Set Velocity)
    (ht : d/8 ≤ r/2*t) :
    (∫ a in region past s (r/2) t, W.integrand A g a) ∈ (directed N past).alg (tube s r t) := by
  obtain ⟨L,hL,hl⟩ := R.linear (orient past '' tube s r t)
  have : IsClosed (L : Set (Op H)) := hl
  rw [alg,← hL]
  apply (Submodule.Quotient.mk_eq_zero L).mp
  change L.mkQL (∫ a in region past s (r/2) t, W.integrand A g a) = 0
  rw [← L.mkQL.integral_comp_comm (W.integrable A g hc).integrableOn]
  apply integral_eq_zero_of_ae
  apply ae_restrict_of_forall_mem (measurable _ _ _ _)
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero L).mpr
  apply L.smul_mem
  change W.shift a A ∈ (L : Set (Op H))
  rw [hL]
  refine R.isotone ?_ (R.covariance a _ _ hd)
  rintro _ ⟨x,hx,rfl⟩
  exact fits ht ha hx

theorem localized (R : Regular N W) (h : LocalTest N W A)
    (p : Propagation s f) (past : Bool) :
    Localized (directed N past) s (fun t => W.filterOp A (f (orient past t))) := by
  obtain ⟨⟨d,hd⟩,hc⟩ := h
  intro r hr
  let g := fun t => f (orient past t)
  let u := fun t => region past s (r/2) t
  let L := fun t => ∫ a in u t, W.integrand A (g t) a
  refine ⟨fun t => if d/8 ≤ r/2*t then L t else 0,?_,?_⟩
  · intro t _
    dsimp only
    split
    · exact truncate R hd hc _ _ _ ‹_›
    rw [alg]
    obtain ⟨V,hV,_⟩ := R.linear (orient past '' tube s r t)
    rw [← hV]
    exact V.zero_mem
  have e : Rapid (fun t => ∫ a in (u t)ᶜ, W.integrand A (g t) a) :=
    (p.tail past (r/2) (half_pos hr)).product (Tame.const A) fun t =>
      estimate W A (g t) (u t)ᶜ
  apply e.congr
  filter_upwards [eventually_ge_atTop (d/8 / (r/2))] with t ht
  rw [ite_eq_left ((div_le_iff₀' (half_pos hr)).mp ht)]
  change _ = (∫ a, W.integrand A (g t) a) - L t
  rw [← integral_add_compl (show MeasurableSet (u t) from measurable ..)
    (W.integrable A (g t) hc),add_sub_cancel_left]

end
end Theory.Ruelle.Smearing
