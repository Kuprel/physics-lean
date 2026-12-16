import FromAxioms.FrameReadings
import FromAxioms.ParticleFrames

/-!
# The free action from a massive rest clock

Only the rate on the rest axis is calibrated. Use the same event
endpoints in a rest frame and in a moving one. The equality of the
resulting actions on the open timelike cone then identifies their
endpoint derivatives in every direction.
-/
namespace FromAxioms
noncomputable section
open RecordSignals SourceNode FrameReadings Causality ParticleFrames FreeAction
  SignalAccess RodCalibration Set Filter Topology Matrix
open scoped InnerProductSpace

variable {F X : Type*}

/-- A19 for a straight free flight. The experiment admits a rest frame
for each timelike pair. The mass fixes the magnitude of the negative
action rate there. The other readings are calibrated on one scale. -/
structure SourceNode.A19.massClock (D : Experiment F X Space) (m : ℝ)
    (S : Event → ℝ) (p : F → X × X → Unit → ℝ) : Prop where
  mass : 0 < m
  valid : ∀ i z, p i z () ∈ Icc (0:ℝ) 1
  scale : ∃ meter : ℝ → ℝ, Function.Injective meter ∧
    ∀ i x y, BeforeC D.limit (D.chart i x) (D.chart i y) →
      p i (x,y) () = meter (S (D.chart i y - D.chart i x))
  rest : ∀ i x y, BeforeC D.limit (D.chart i x) (D.chart i y) →
    ∃ j, (D.chart j y - D.chart j x).1 = 0
  rate : ∀ t : ℝ, 0 < t → S (0,t) = -(m * D.limit^2) * t

namespace MassReadings
variable {D : Experiment F X Space}
  (same : A19 D.prob) (records : A19.records D)
  (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance) (trials : A21.trials D)
  {r : F → X × X → Unit → ℝ} (compare : A19 r) (rod : A19.rod D r)
  {m : ℝ} {S : Event → ℝ} {p : F → X × X → Unit → ℝ}
  (agree : A19 p) (clock : A19.massClock D m S p)

local notation "obs" => charts records a20 a21 trials
local notation "groupOf" => changes obs

/-- Charges measured by varying the endpoint of the actual clock reading. -/
def Reads (S : Event → ℝ) (u : Event) (P : Space) (H : ℝ) : Prop :=
  ∀ w : Event, HasDerivAt (fun t : ℝ => S (u + t • w)) (⟪P,w.1⟫_ℝ - H*w.2) 0

include same records a20 a21 trials compare rod agree clock

theorem proper_time {u : Event} (hu : BeforeC D.limit 0 u) :
    S u = action m D.limit u := by
  obtain ⟨i,_,_⟩ := trials.moving
  let x := (obs i).symm 0
  let y := (obs i).symm u
  have hx : obs i x = 0 := Equiv.apply_symm_apply _ _
  have hy : obs i y = u := Equiv.apply_symm_apply _ _
  have hi : BeforeC D.limit (obs i x) (obs i y) := by rwa [hx,hy]
  obtain ⟨j,rest⟩ := clock.rest i x y hi
  let g := (obs i).symm.trans (obs j)
  have hg : g ∈ groupOf := change_mem obs i j
  have move (z : X) : g (obs i z) = obs j z := by simp [g]
  let v := obs j y - obs j x
  have spatial : v.1 = 0 := rest
  have ht := (invariant_speed same records a20 a21 trials compare rod (by simp)).1
  have hj := (protocol same records a20 a21 trials).1.influence g hg _ _ hi
  rw [move,move] at hj
  have pos : 0 < v.2 := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hj) ht.le
  obtain ⟨meter,inj,cal⟩ := clock.scale
  have eq : S u = S v := by
    have d : obs i y - obs i x = u := by rw [hx,hy,sub_zero]
    rw [← d]
    exact inj (((cal i x y hi).symm.trans (agree i j _ _)).trans (cal j x y hj))
  have inv := intervals same records a20 a21 trials compare rod (by simp) g hg (obs i x) (obs i y)
  rw [move,move,hx,hy,sub_zero] at inv
  change minkC D.limit v v = _ at inv
  rw [minkC_self,minkC_self,spatial,norm_zero] at inv
  have len : length D.limit u = D.limit * v.2 := by
    rw [length,show (D.limit*u.2)^2 - ‖u.1‖^2 = (D.limit*v.2)^2 by
      rw [mul_pow,mul_pow]; linarith,Real.sqrt_sq (mul_pos ht pos).le]
  have zero : ((0 : Space),v.2) = v := Prod.ext spatial.symm rfl
  have rate := clock.rate v.2 pos
  rw [zero] at rate
  rw [eq,rate,action,len]
  ring

theorem charges_iff {u : Event} (hu : BeforeC D.limit 0 u) (P : Space) (H : ℝ) :
    Reads S u P H ↔ Charges m D.limit u P H := by
  apply forall_congr'
  intro w
  have near : ∀ᶠ t : ℝ in 𝓝 0, BeforeC D.limit 0 (u + t • w) := by
    simp only [BeforeC,sub_zero] at hu ⊢
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  have eq : (fun t : ℝ => S (u + t • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => action m D.limit (u + t • w)) :=
    near.mono fun _ h => proper_time same records a20 a21 trials compare rod agree clock h
  exact ⟨fun h => h.congr_of_eventuallyEq eq.symm,fun h => h.congr_of_eventuallyEq eq⟩

/-- The same Lorentz matrix moves the displacement and the measured
charges. Every endpoint derivative gives positive energy on one shell. -/
theorem mass_shell {g : Equiv.Perm Event} (hg : g ∈ groupOf) :
    ∃ M : Wigner.timeKeeping, ∀ x y : Event, BeforeC D.limit x y →
      let u := y-x
      let v := g y-g x
      coords D.limit v = Wigner.toMatrix M *ᵥ coords D.limit u ∧
      S v = S u ∧
      coords D.limit (four m D.limit v) = Wigner.toMatrix M *ᵥ coords D.limit (four m D.limit u) ∧
      Reads S v (momentum m D.limit v) (energy m D.limit v) ∧
      ∀ P H, Reads S v P H → 0 < H ∧ H^2 = ‖P‖^2*D.limit^2 + m^2*D.limit^4 := by
  obtain ⟨sig,rods,_⟩ := rod_calibration same records a20 a21 trials compare rod (by simp)
  obtain ⟨M,hM⟩ := energy_momentum_in_every_frame sig rods clock.mass hg
  refine ⟨M,fun x y hxy => ?_⟩
  have hu := ParticleFrames.displacement hxy
  have hv := ParticleFrames.displacement (sig.influence g hg x y hxy)
  have law {u : Event} (hu : BeforeC D.limit 0 u) :=
    proper_time same records a20 a21 trials compare rod agree clock hu
  have read := charges_iff same records a20 a21 trials compare rod agree clock hv
  obtain ⟨mv,act,mom,meas,uniq⟩ := hM x y hxy
  exact ⟨mv,(law hv).trans (act.trans (law hu).symm),mom,(read _ _).mpr meas,
    fun P H h => uniq P H ((read _ _).mp h)⟩

end MassReadings
end
end FromAxioms
