import math.MaxwellDomain

/-!
# The full smooth Cauchy problem for Maxwell fields in flat spacetime

Starting from two spatial fields and a spacetime source, construct the
unique global evolution whenever the initial flux constraints and charge
continuity hold. Neither the fields nor the smooth sources need decay,
finite energy or compact support. All propagation speeds are normalized
to one.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded MaxwellPotential Poynting Kirchhoff Filter Set Topology
open scoped ContDiff

abbrev State := Field × Field

def SmoothData (e : Spatial) := ∀ i, ContDiff ℝ ∞ (e i)

def extend (e : Spatial) : Field := fun i x => e i x.2

def evolve (s : ℝ) (e b : Spatial) (j : Field) (ρ : Scalar) : State :=
  let U := impulses s (extend e) - drives s j
  let V := impulses s (extend b)
  let P := drive s ρ
  (electricPart U V P, magneticPart U V)

def InitialValue (s : ℝ) (e b : Spatial) (j : Field) (ρ : Scalar) (F : State) :=
  MaxwellLaws F.1 F.2 j ρ ∧ atTime F.1 s = e ∧ atTime F.2 s = b

def Compatible (s : ℝ) (e b : Spatial) (j : Field) (ρ : Scalar) :=
  dir T ρ + div j = 0 ∧ (∀ y, spatialDiv e y = ρ (s,y)) ∧ (∀ y, spatialDiv b y = 0)

variable {e b : Spatial} {E B E' B' j : Field} {ρ : Scalar} {s : ℝ}

theorem regular_extend (he : SmoothData e) : Regular (extend e) :=
  fun i => (he i).comp (f := Prod.snd) contDiff_snd

theorem slice_div (he : Regular E) (t : ℝ) (y : Space) :
    div E (t,y) = spatialDiv (atTime E t) y :=
  (div_at E _).trans (space_deriv he t y).symm

theorem necessary (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) {F : State}
    (h : InitialValue s e b j ρ F) : Compatible s e b j ρ := by
  obtain ⟨h,rfl,rfl⟩ := h
  obtain ⟨hc,he,hb⟩ := (propagate h.toEquations hj hr s).mp h
  exact ⟨hc,fun y => (slice_div h.e s y).symm.trans (he y),
    fun y => (slice_div h.b s y).symm.trans (hb y)⟩

theorem evolve_laws (he : SmoothData e) (hb : SmoothData b)
    (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) (h : Compatible s e b j ρ) :
    MaxwellLaws (evolve s e b j ρ).1 (evolve s e b j ρ).2 j ρ := by
  have hu := regular_extend he
  have hv := regular_extend hb
  have fe : ∀ y, div (extend e) (s,y) = ρ (s,y) :=
    fun y => (slice_div hu s y).trans (h.2.1 y)
  have fb : ∀ y, div (extend b) (s,y) = (0:Scalar) (s,y) :=
    fun y => (slice_div hv s y).trans (h.2.2 y)
  apply vector_solution ((regular_impulses s hu).sub (regular_drives s hj))
    (regular_impulses s hv) (drive_smooth s hr) _ (fun i => impulse_wave s (hv i))
      (right_inverse s hr) (longitudinal s hu hj hr fe h.1)
  · rw [div_impulses s hv,impulse_congr s fb,zero_impulse]
  · intro i
    rw [Pi.sub_apply,impulses,drives,wave_sub (smooth s (hu i)) (drive_smooth s (hj i)),
      impulse_wave s (hu i),right_inverse s (hj i),zero_sub]

theorem evolve_data (s : ℝ) (he : SmoothData e) (hb : SmoothData b)
    (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) :
    atTime (evolve s e b j ρ).1 s = e ∧ atTime (evolve s e b j ρ).2 s = b := by
  have hu := regular_extend he
  have hv := regular_extend hb
  have d (i) (u) := dir_sub (smooth s (hu i)) (drive_smooth s (hj i)) u
  have k (i l : Fin 3) := spatial_initial s (hu i) (u := axis l) rfl
  have l (i k : Fin 3) := spatial_initial s (hv i) (u := axis k) rfl
  constructor
  · funext i y
    simp only [evolve,atTime,electricPart,diff,rot,grad,Pi.sub_apply,Pi.add_apply,
      impulses,drives,d,velocity_initial s (hu _),drive_flat s (hj _),l,drive_flat s hr,
      sub_zero,add_zero]
    rfl
  · funext i y
    simp only [evolve,atTime,magneticPart,diff,rot,Pi.sub_apply,impulses,drives,d,
      velocity_initial s (hv _),k,drive_flat s (hj _),sub_zero]
    rfl

theorem evolution (he : SmoothData e) (hb : SmoothData b)
    (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) (h : Compatible s e b j ρ) :
    InitialValue s e b j ρ (evolve s e b j ρ) :=
  ⟨evolve_laws he hb hj hr h,evolve_data s he hb hj hr⟩

/-- With the source fixed, agreement near the initial light sphere is enough.
No agreement on the interior of the spatial ball is required. -/
theorem maxwell_huygens (h : MaxwellLaws E B j ρ) (h' : MaxwellLaws E' B' j ρ)
    (hj : Regular j) (s : ℝ) (x : Event)
    (he : ∀ y ∈ shell s x, ∀ i, ∀ᶠ z in 𝓝 y, E i (s,z) = E' i (s,z))
    (hb : ∀ y ∈ shell s x, ∀ i, ∀ᶠ z in 𝓝 y, B i (s,z) = B' i (s,z)) :
    ∀ i, E i x = E' i x ∧ B i x = B' i x :=
  cone_local h h' hj hj s x (fun _ _ => ⟨EventuallyEq.rfl,fun _ => EventuallyEq.rfl⟩) he hb

theorem evolution_unique (hj : Regular j) {F G : State}
    (hf : InitialValue s e b j ρ F) (hg : InitialValue s e b j ρ G) : F = G := by
  have h (x) := maxwell_huygens hf.1 hg.1 hj s x
    (fun _ _ i => Eventually.of_forall fun y =>
      congrFun (congrFun (hf.2.1.trans hg.2.1.symm) i) y)
    (fun _ _ i => Eventually.of_forall fun y =>
      congrFun (congrFun (hf.2.2.trans hg.2.2.symm) i) y)
  exact Prod.ext (funext fun i => funext fun x => (h x i).1)
    (funext fun i => funext fun x => (h x i).2)

theorem cauchy_iff (s : ℝ) (he : SmoothData e) (hb : SmoothData b)
    (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) :
    (∃! F, InitialValue s e b j ρ F) ↔ Compatible s e b j ρ := by
  constructor
  · rintro ⟨_,h,_⟩
    exact necessary hj hr h
  · intro h
    exact ⟨_,evolution he hb hj hr h,fun _ hf =>
      evolution_unique hj hf (evolution he hb hj hr h)⟩

end
end Theory.Electrodynamics
