import math.FrameProbes
import math.ContinuousLift
import math.SchrodingerMath

/-!
# Schrödinger dynamics from probability functions

The hypotheses mention an affine action of the additive real line and
measurability of a finite table of probability functions. The conclusions
produce a single unitary group, its Schrödinger equation, and the
commutator equation for the density of every input.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms StateEffects KadisonWigner UnitaryActions
open ModelOperations SchrodingerMath
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {n : ℕ} {f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- A single group of matrices, with a common choice of phase for every input. -/
theorem Motion.lift (hn : 1 ≤ n) (h : Motion f) {b : Probes n} (m : b.Measured f) :
    ∃ W : ℝ → M, GroupCurve W ∧ ∀ t, ∀ X ∈ densities (Fin n),
      f t (table _ X) = table _ (conjN (W t) X) := by
  obtain ⟨g,law,act⟩ := h.linear
  let a (t : ℝ) := Clock.operator (family n) (g t)
  have hg (t) : a t ∈ (family n).changes := Clock.allowed _ _
  have z (x) (hx : x ∈ (family n).states) : a 0 x = x :=
    view_inj n ((act 0 x hx).trans (h.zero _ hx))
  have mul (s t) (x) (_ : x ∈ (family n).states) : a (s+t) x = a s (a t x) := by
    unfold a
    rw [law,map_mul]; rfl
  have prob (x) (hx : x ∈ (family n).states) (e) (he : e ∈ (family n).effects) :
      Continuous fun t => e (a t x) := by
    obtain ⟨E,hE,read⟩ := identify_tests he
    obtain ⟨v,hv⟩ := resolve hE
    have cont : Continuous fun t => ∑ i, f t (view n x) (v i) :=
      continuous_finsetSum _ fun i _ => b.automatic h m _ hx _
    apply cont.congr
    intro t
    have eq : view n (a t x) = f t (view n x) := act t _ hx
    rw [read _ (moves _ (hg t) hx),← eq,← chart_image,table_sum,hv]
    exact congrArg Complex.re (trace_mul_comm _ _)
  obtain ⟨W,_,_,cw,uw,aw,rep,_⟩ :=
    ContinuousLift.hamiltonian (identifies n) hn a hg z mul prob
  refine ⟨W,⟨aw,uw,cw.continuousAt⟩,fun t X hx => ?_⟩
  obtain ⟨x,hx',rfl⟩ := chart_full hx
  rw [← rep t x hx',chart_image,chart_image]
  exact (act t x hx').symm

/-- This statement includes the differential equation in the matrix norm. -/
theorem schrodinger_from_probabilities (hn : 1 ≤ n) (h : Motion f) {b : Probes n}
    (m : b.Measured f) :
    ∃ (U : ℝ → M) (H : M), H.IsHermitian ∧ GroupCurve U ∧ Solves H U ∧
      ∀ t, ∀ X ∈ densities (Fin n), f t (table _ X) = table _ (conjN (U t) X) := by
  obtain ⟨U,g,a⟩ := h.lift hn m
  obtain ⟨H,⟨hh,sol⟩,_⟩ := (schrodinger U).mp g
  exact ⟨U,H,hh,g,sol,a⟩

/-- Agreement on laws, leaving unconstrained values off the convex set. -/
structure Generates (f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)) (H : M) : Prop where
  hermitian : H.IsHermitian
  acts : ∀ t, ∀ X ∈ densities (Fin n),
    f t (table _ X) = table _ (conjN (propagator H t) X)

variable {H : Matrix (Fin n) (Fin n) ℂ}

theorem Generates.motion (h : Generates f H) : Motion f := by
  have g := group_of_selfAdjoint (show star H = H from h.hermitian)
  constructor
  · exact fun t => ((reversible_iff _).mpr ⟨_,g.unitary t,h.acts t⟩).1.1
  · intro p hp
    obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
    rw [h.acts _ _ hx,g.zero,conjN_one]
  · intro s t p hp
    obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
    rw [h.acts _ _ hx,h.acts t _ hx,h.acts s _ (conj_mem (g.unitary t) hx),g.add,conjN_mul]

theorem Generates.von_neumann (h : Generates f H) {p} (hp : Law p) :
    Conjugates H (decode _ p) (fun t => decode _ (f t p)) := by
  refine (conjugation (show star H = H from h.hermitian) _ _).mpr (fun t => ?_)
  obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
  have g := group_of_selfAdjoint (show star H = H from h.hermitian)
  rw [h.acts _ _ hx,decode_table hx.1.isHermitian,
    decode_table (conj_mem (g.unitary t) hx).1.isHermitian]
  rfl

/-- Each scalar probability has an explicit derivative. -/
theorem Generates.derivative (h : Generates f H) {p} (hp : Law p) (v : Outcome (Fin n))
    (t : ℝ) :
    HasDerivAt (fun s => f s p v)
      (odds (panel v) (-(Complex.I • (H * decode _ (f t p) - decode _ (f t p) * H)))) t := by
  have d := (h.von_neumann hp).2 t
  let L := (odds (panel v)).toContinuousLinearMap
  have eq : (fun s => f s p v) = (fun s => L (decode _ (f s p))) := by
    funext s
    exact congrFun (law_coordinates ((h.motion.affine s).maps _ hp)).2.symm v
  rw [eq]
  exact L.hasFDerivAt.comp_hasDerivAt t d

theorem Generates.measured (h : Generates f H) (b : Probes n) : b.Measured f := by
  intro i j
  exact (continuous_iff_continuousAt.mpr fun t =>
    (h.derivative (ray_extreme (b.vectors i)).1 (outcome (b.vectors j)) t).continuousAt).measurable

/-- Finite measurable data characterize precisely the exponential actions. -/
theorem dynamics_iff (hn : 1 ≤ n) (b : Probes n)
    (f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)) :
    Motion f ∧ b.Measured f ↔ ∃ H : M, Generates f H := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨U,H,hh,_,sol,a⟩ := schrodinger_from_probabilities hn h m
    rw [(solves_iff H U).mp sol] at a
    exact ⟨H,hh,a⟩
  · rintro ⟨H,h⟩
    exact ⟨h.motion,h.measured b⟩

end
end Theory.FrameTheory
