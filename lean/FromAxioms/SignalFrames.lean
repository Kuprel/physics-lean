import FromAxioms.FrameLines
import FromAxioms.Connections

/-!
# Step 6: frame regularity from signals carried by clocks

A clock can carry a record at rest for any positive time. Assume each observer sees
the reception later than the transmission, with the distance bounded by a common
speed times the elapsed time (`ClockSignals`). This is a use of causal locality with a physical
input: the resting record exists and all frames agree on its time order.

In one space dimension, homogeneity and the frame laws of `MapRelativity` now give
continuity without assuming that arbitrary subluminal signals can be sent. First the
image of a clock is bounded over a short time, so its additive displacement is
continuous. A moving clock supplies a second direction. Composition of boosts gives
continuity along that direction too. The two directions span all events.
-/

namespace FromAxioms.SignalFrames

open FromAxioms.FrameLines FromAxioms.Relativity Set Topology Matrix

noncomputable section

/-- A record stored at one place travels forward in time and respects the speed bound
in the new coordinates. The origins of the clocks need not coincide. -/
def ClockSignals (s : ℝ) (f : Event → Event) : Prop :=
  ∀ t : ℝ, 0 < t →
    0 < (f ![0, t] - f 0) 1 ∧ |(f ![0, t] - f 0) 0| ≤ s * (f ![0, t] - f 0) 1

/-- Displacement of the clock as a function of its reading. -/
def tick (f : Event → Event) (hf : Homogeneous f) : ℝ →+ Event where
  toFun t := addPart f hf ![0, t]
  map_zero' := by
    have h : (![0, 0] : Event) = 0 := by ext i; fin_cases i <;> simp
    rw [h, map_zero]
  map_add' t u := by
    have h : (![0, t + u] : Event) = ![0, t] + ![0, u] := by
      ext i
      fin_cases i <;> simp
    rw [h, map_add]

/-- A finite signal speed and forward time order bound the displacement between
readings zero and one, hence also between minus one and zero by additivity. -/
theorem continuous_tick {s : ℝ} (hs : 0 < s) {f : Event → Event}
    (hf : Homogeneous f) (sig : ClockSignals s f) : Continuous (tick f hf) := by
  let T := tick f hf
  have bounds (t : ℝ) (ht : 0 < t) : 0 < T t 1 ∧ |T t 0| ≤ s * T t 1 := sig t ht
  have h1 := (bounds 1 one_pos).1
  have small (t : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
      ‖T t‖ ≤ (s + 1) * T 1 1 := by
    rcases ht.eq_or_lt with h | h
    · subst t
      rw [map_zero, norm_zero]
      positivity
    have later := (bounds (1 - t) (sub_pos.mpr hu)).1
    rw [map_sub, Pi.sub_apply] at later
    obtain ⟨htime, hspace⟩ := bounds t h
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    fin_cases i
    · change ‖T t 0‖ ≤ _
      rw [Real.norm_eq_abs]
      nlinarith
    · change ‖T t 1‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos htime]
      nlinarith
  apply T.continuous_of_isBounded_nhds_zero (Ioo_mem_nhds (neg_lt_zero.mpr one_pos) one_pos)
  refine isBounded_iff_forall_norm_le.mpr ⟨(s + 1) * T 1 1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total 0 t with h | h
  · exact small t h ht.2
  · simpa only [map_neg, norm_neg] using small (-t) (neg_nonneg.mpr h) (neg_lt.mpr ht.1)

variable {Vel : Set ℝ} {φ : ℝ → Event → Event}

/-- The displacement of a moving clock over one tick has nonzero spatial part.
Otherwise the clock would fill the time axis, and two distinct events would have
the same image. -/
theorem moving_tick {u s : ℝ} (hu : u ∈ Vel) (hne : u ≠ 0)
    (h : MapRelativity Vel φ) (hf : Homogeneous (φ u))
    (ho : OriginMoves (φ u) u) (hs : 0 < s) (sig : ClockSignals s (φ u)) :
    tick (φ u) hf 1 0 ≠ 0 := by
  let T := tick (φ u) hf
  have hT : 0 < T 1 1 := (sig 1 one_pos).1
  intro hz
  change T 1 0 = 0 at hz
  let t := (φ u ![u * 1, 1] 1 - φ u 0 1) / T 1 1
  have e : T t = t • T 1 := by
    simpa only [smul_eq_mul, mul_one] using map_real_smul T (continuous_tick hs hf sig) t 1
  have eq : φ u ![0, t] - φ u 0 = φ u ![u * 1, 1] - φ u 0 := by
    change T t = _
    rw [e]
    ext i
    fin_cases i
    · change t * T 1 0 = φ u ![u * 1, 1] 0 - φ u 0 0
      rw [hz, mul_zero, ho 1, origin_zero ho, sub_zero]
    · exact div_mul_cancel₀ _ hT.ne'
  obtain ⟨c, hc⟩ := h.inverse (-u) (h.neg_mem u hu)
  rw [neg_neg] at hc
  have he := congrArg (φ (-u)) (sub_left_inj.mp eq)
  rw [hc, hc] at he
  have := congrFun (add_left_cancel he) 0
  exact hne (by simpa using this.symm)

/-- A resting clock and one moving clock suffice for continuity on the whole plane. -/
theorem continuous_of_clock_signals {s : ℝ} (hs : 0 < s)
    (h : MapRelativity Vel φ) (hom : ∀ v ∈ Vel, Homogeneous (φ v))
    (origin : ∀ v ∈ Vel, OriginMoves (φ v) v) (sig : ∀ v ∈ Vel, ClockSignals s (φ v))
    (v : ℝ) (hv : v ∈ Vel) : Continuous (φ v) := by
  obtain ⟨u, hu, hne⟩ := h.exists_ne
  let T := tick (φ u) (hom u hu)
  have hx : T 1 0 ≠ 0 := moving_tick hu hne h (hom u hu) (origin u hu) hs (sig u hu)
  obtain ⟨w, hw, c, hc⟩ := h.compose v hv u hu
  let a (p : Event) := p 0 / T 1 0
  let b (p : Event) := p 1 - a p * T 1 1
  have ha : Continuous a := (continuous_apply 0).div_const _
  have hb : Continuous b := (continuous_apply 1).sub (ha.mul continuous_const)
  have split (p : Event) : T (a p) + ![0, b p] = p := by
    have e : T (a p) = a p • T 1 := by
      simpa only [smul_eq_mul, mul_one] using
        map_real_smul T (continuous_tick hs (hom u hu) (sig u hu)) (a p) 1
    rw [e]
    ext i
    fin_cases i
    · change a p * T 1 0 + 0 = p 0
      rw [add_zero, show a p = p 0 / T 1 0 from rfl, div_mul_cancel₀ _ hx]
    · change a p * T 1 1 + (p 1 - a p * T 1 1) = p 1
      ring
  let L := addPart (φ v) (hom v hv)
  have comp (t : ℝ) : L (T t) = tick (φ w) (hom w hw) t := by
    change L (φ u ![0, t] - φ u 0) = φ w ![0, t] - φ w 0
    rw [map_sub]
    change (φ v (φ u ![0, t]) - φ v 0) - (φ v (φ u 0) - φ v 0) = _
    rw [hc, hc]
    abel
  have decomp : φ v = fun p =>
      tick (φ w) (hom w hw) (a p) + tick (φ v) (hom v hv) (b p) + φ v 0 := by
    funext p
    change φ v p = _ + L ![0, b p] + φ v 0
    rw [← comp, ← map_add, split]
    exact (sub_add_cancel _ _).symm
  rw [decomp]
  exact (((continuous_tick hs (hom w hw) (sig w hw)).comp ha).add
    ((continuous_tick hs (hom v hv) (sig v hv)).comp hb)).add continuous_const

/-- A single clock tick fixes the sign of D. The frame laws give D = A, so the
same tick fixes the spatial orientation and bounds the frame speed. -/
theorem axis_and_speed {s : ℝ} (h : MapRelativity Vel φ)
    (hf : ∀ v ∈ Vel, IsFrameChange (φ v) v) (sig : ∀ v ∈ Vel, ClockSignals s (φ v))
    (v : ℝ) (hv : v ∈ Vel) : 0 < (framesOf Vel φ).A v ∧ |v| ≤ s := by
  let F := framesOf Vel φ
  have hDA : F.D v = F.A v := D_eq_A F (relativity_of_maps Vel φ hf h) v hv
  obtain ⟨ht, hx⟩ := sig v hv 1 one_pos
  change 0 < F.D v at ht
  change |φ v ![0, 1] 0 - φ v 0 0| ≤ s * F.D v at hx
  rw [hDA] at ht hx
  have hr : φ v ![0, 1] 0 = F.A v * (0 - v * 1) := first_row (hf v hv) 0 1
  rw [hr, origin_zero (hf v hv).origin, sub_zero, mul_one, zero_sub, abs_mul,
    abs_neg, abs_of_pos ht, mul_comm] at hx
  exact ⟨ht, (mul_le_mul_iff_left₀ ht).mp hx⟩

/-- The input for the signal argument, expressed entirely in terms of event maps.
Neither continuity nor a bound on frame velocities occurs here. -/
structure SignalFamily (Vel : Set ℝ) (φ : ℝ → Event → Event) (s : ℝ) : Prop where
  positive : 0 < s
  frames : MapRelativity Vel φ
  hom : ∀ v ∈ Vel, Homogeneous (φ v)
  origin : ∀ v ∈ Vel, OriginMoves (φ v) v
  signals : ∀ v ∈ Vel, ClockSignals s (φ v)

variable {s : ℝ}

/-- Supply all the hypotheses of the earlier affine frame calculation. -/
theorem frame_change (H : SignalFamily Vel φ s) (v : ℝ) (hv : v ∈ Vel) :
    IsFrameChange (φ v) v :=
  ⟨H.hom v hv, continuous_of_clock_signals H.positive H.frames H.hom H.origin H.signals v hv,
    H.origin v hv⟩

/-- The map is affine and the direction of the spatial axis is preserved. -/
theorem affine_frames (H : SignalFamily Vel φ s) (v : ℝ) (hv : v ∈ Vel) :
    0 < (framesOf Vel φ).A v ∧ ∀ p, φ v p = φ v 0 + (framesOf Vel φ).mat v *ᵥ p :=
  ⟨(axis_and_speed H.frames (frame_change H) H.signals v hv).1, eq_matOf (frame_change H v hv)⟩

/-- The allowed frame velocities are bounded above by the bound on signal speeds. -/
theorem bounded_velocities (H : SignalFamily Vel φ s) : BddAbove Vel :=
  ⟨s, fun v hv => (le_abs_self v).trans
    (axis_and_speed H.frames (frame_change H) H.signals v hv).2⟩

/-- The Lorentz family meets the signal assumptions for every positive invariant speed.
A frame moving at v sees a resting record travel a distance |v| times its elapsed time. -/
theorem lorentz_signal_family (c : ℝ) (hc : 0 < c) :
    SignalFamily (lorentz c).Vel (mapsOf (lorentz c)) c where
  positive := hc
  frames := mapRelativity_mapsOf _ (lorentz_relativity c hc)
  hom v _ := (isFrameChange_mapsOf _ v).homogeneous
  origin v _ := (isFrameChange_mapsOf _ v).origin
  signals v hv t ht := by
    have hg := gam_pos hc hv
    have hvc : |v| < c := abs_lt.mpr hv
    simp only [mapsOf, Matrix.mulVec_zero, sub_zero, lorentz_mat, Matrix.mulVec_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
    refine ⟨mul_pos hg ht, ?_⟩
    change |(-v * gam c v) * t| ≤ c * (gam c v * t)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hg, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_right hvc.le (mul_pos hg ht).le

/-- Only the bound on signals is supplied. The invariant speed c is obtained
from the group law. The input s can be any common upper bound. -/
theorem top_speed (H : SignalFamily Vel φ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Vel, |v| < c ∧
      (framesOf Vel φ).C v = -(v / c ^ 2) * (framesOf Vel φ).A v ∧
      (v + c) / (1 + v * c / c ^ 2) = c :=
  Connections.bounded_frames (framesOf Vel φ)
    (relativity_of_maps Vel φ (frame_change H) H.frames)
    (fun v hv => (affine_frames H v hv).1) (bounded_velocities H)

/-! ## Any finite number of spatial dimensions

In three dimensions a single moving direction need not determine the map in
transverse directions. It suffices to have signals along a spanning set of rays
in spacetime. For example one can use a stationary clock and one clock moving
along each coordinate axis. No signal at the limiting speed is required.
-/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every positive duration along each available ray gives an ordered pair of
events satisfying the signal bound in the new frame. -/
def SignalRays (D : Set (V × ℝ)) (s : ℝ) (f : V × ℝ → V × ℝ) : Prop :=
  ∀ d ∈ D, ∀ t : ℝ, 0 < t →
    0 < (f (t • d) - f 0).2 ∧ ‖(f (t • d) - f 0).1‖ ≤ s * (f (t • d) - f 0).2

/-- A signal ray is continuous in its duration. -/
theorem continuous_ray (T : ℝ →+ V × ℝ) (hs : 0 < s)
    (bound : ∀ t : ℝ, 0 < t → 0 < (T t).2 ∧ ‖(T t).1‖ ≤ s * (T t).2) :
    Continuous T := by
  have h1 := (bound 1 one_pos).1
  have small (t : ℝ) (ht : 0 ≤ t) (hu : t < 1) : ‖T t‖ ≤ (s + 1) * (T 1).2 := by
    rcases ht.eq_or_lt with h | h
    · subst t
      rw [map_zero, norm_zero]
      positivity
    have later := (bound (1 - t) (sub_pos.mpr hu)).1
    rw [map_sub] at later
    change 0 < (T 1).2 - (T t).2 at later
    obtain ⟨htime, hspace⟩ := bound t h
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos htime]
    exact max_le (by nlinarith) (by nlinarith)
  apply T.continuous_of_isBounded_nhds_zero (Ioo_mem_nhds (neg_lt_zero.mpr one_pos) one_pos)
  refine isBounded_iff_forall_norm_le.mpr ⟨(s + 1) * (T 1).2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total 0 t with h | h
  · exact small t h ht.2
  · simpa only [map_neg, norm_neg] using small (-t) (neg_nonneg.mpr h) (neg_lt.mpr ht.1)

/-- A homogeneous change of frame is affine if the signal rays span spacetime.
This applies in particular to V = EuclideanSpace ℝ (Fin 3). -/
theorem affine_of_spanning_signals [FiniteDimensional ℝ V] {D : Set (V × ℝ)}
    {f : V × ℝ → V × ℝ} (hom : ∀ p q a, f (p + a) - f (q + a) = f p - f q)
    (hs : 0 < s) (sig : SignalRays D s f) (span : Submodule.span ℝ D = ⊤) :
    ∃ L : (V × ℝ) →L[ℝ] (V × ℝ), ∀ p, f p = f 0 + L p := by
  let A : (V × ℝ) →+ (V × ℝ) :=
    { toFun := fun p => f p - f 0
      map_zero' := sub_self _
      map_add' := by
        intro p q
        have e := hom p 0 q
        rw [zero_add] at e
        change f (p + q) - f 0 = (f p - f 0) + (f q - f 0)
        rw [← e]
        abel }
  have scale (p : V × ℝ) : ∀ r : ℝ, A (r • p) = r • A p := by
    have hp : p ∈ Submodule.span ℝ D := by rw [span]; exact Submodule.mem_top
    induction hp using Submodule.span_induction with
    | mem d hd =>
      let T : ℝ →+ V × ℝ :=
        { toFun := fun t => A (t • d)
          map_zero' := by simp
          map_add' := by intros; simp only [add_smul, map_add] }
      intro r
      have e := map_real_smul T (continuous_ray T hs (sig d hd)) r 1
      rw [smul_eq_mul, mul_one] at e
      change A (r • d) = r • A ((1 : ℝ) • d) at e
      rwa [one_smul] at e
    | zero => simp
    | add x y _ _ hx hy =>
      intro r
      rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | smul a x _ hx =>
      intro r
      rw [smul_smul, hx, hx, mul_smul]
  let L : (V × ℝ) →ₗ[ℝ] (V × ℝ) :=
    { toFun := A
      map_add' := map_add A
      map_smul' := fun r p => scale p r }
  refine ⟨⟨L, L.continuous_of_finiteDimensional⟩, fun p => ?_⟩
  change f p = f 0 + (f p - f 0)
  abel

end

end FromAxioms.SignalFrames
