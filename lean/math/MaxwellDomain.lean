import math.MaxwellEvolution

/-!
# Domain of dependence on the light cone

Compare solutions with different sources. For the scalar equation only
the values of the source along the intervening null cone enter. Maxwell
fields use first derivatives of the current there. Initial data strictly
inside the base sphere and source changes away from the cone have no
effect at the vertex.
-/

namespace Theory
noncomputable section
open Retarded MaxwellPotential Poynting Filter Topology Set
open scoped ContDiff

namespace Kirchhoff

def surface (s : ℝ) (x : Event) :=
  {y : Event | y.1 ∈ uIcc s x.1 ∧ radiusSq (y.2 - x.2) = (x.1-y.1)^2}

variable (s : ℝ) {f g : Scalar}

theorem cone_point (x : Event) {r : ℝ} (hr : r ∈ uIcc 0 (x.1-s)) (p : Plane) :
    onCone x r p ∈ surface s x := by
  have hv : (onCone x r p).2 - x.2 = r • sphere.pos p := by simp [onCone,shift,T]
  simp only [surface,mem_ofPred_eq,time,hv,sub_sub_cancel]
  constructor
  · rcases mem_uIcc.mp hr with h | h
    · exact mem_uIcc_of_le (by linarith) (by linarith)
    · exact mem_uIcc_of_ge (by linarith) (by linarith)
  · calc
      _ = r^2 * radiusSq (sphere.pos p) := by simp [radiusSq]; ring
      _ = _ := by rw [sphere_radius,mul_one]

theorem drive_local (x : Event) (h : EqOn f g (surface s x)) :
    drive s f x = drive s g x := by
  unfold drive primitive
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have he (p : Plane) : density f x r p = density g x r p := by
    rw [density,density,h (cone_point s x hr p)]
  simp only [source,he]

theorem cone_local (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Event)
    (hw : EqOn (wave f) (wave g) (surface s x))
    (h₀ : ∀ y ∈ shell s x, ∀ᶠ b in 𝓝 y, f (s,b) = g (s,b))
    (h₁ : ∀ y ∈ shell s x, dir T f (s,y) = dir T g (s,y)) :
    f x = g x := by
  have p := solves s hf (smooth_dir T hf)
  have q := solves s hg (smooth_dir T hg)
  have he := huygens s p.regular q.regular (p.free.trans q.free.symm) x
    (fun y hy => (h₀ y hy).mono fun b h => by rw [p.value,q.value,h])
    (fun y hy => by rw [p.speed,q.speed,h₁ y hy])
  have d := drive_local s x hw
  rw [recover s hf,recover s hg,Pi.sub_apply,Pi.sub_apply,he] at d
  exact sub_left_inj.mp d

end Kirchhoff

namespace Electrodynamics
open Kirchhoff

variable {E B E' B' j j' : Field} {ρ ρ' : Scalar}

theorem curl_local {s : ℝ} (he : Regular E) (hf : Regular E') {y : Space}
    (h : ∀ i, ∀ᶠ z in 𝓝 y, E i (s,z) = E' i (s,z)) (i : Fin 3) :
    rot E i (s,y) = rot E' i (s,y) := by
  have d (k l : Fin 3) : dir (axis k) (E l) (s,y) = dir (axis k) (E' l) (s,y) := by
    have hh := slice_dir_zero s (f := E l - E' l) ((he l).sub (hf l)) (y := y)
      ((h l).mono fun _ e => sub_eq_zero.mpr e) (u := axis k) rfl
    rwa [dir_sub (he l) (hf l),Pi.sub_apply,sub_eq_zero] at hh
  rw [rot,rot,d,d]

theorem cone_local (h : MaxwellLaws E B j ρ) (h' : MaxwellLaws E' B' j' ρ')
    (hj : Regular j) (hj' : Regular j') (s : ℝ) (x : Event)
    (hc : ∀ z ∈ surface s x, ρ =ᶠ[𝓝 z] ρ' ∧ ∀ i, j i =ᶠ[𝓝 z] j' i)
    (he : ∀ y ∈ shell s x, ∀ i, ∀ᶠ z in 𝓝 y, E i (s,z) = E' i (s,z))
    (hb : ∀ y ∈ shell s x, ∀ i, ∀ᶠ z in 𝓝 y, B i (s,z) = B' i (s,z)) :
    ∀ i, E i x = E' i x ∧ B i x = B' i x := by
  intro i
  constructor
  · apply Kirchhoff.cone_local s (h.e i) (h'.e i) x _ (fun y hy => he y hy i)
    · intro y hy
      have hm := ((hc (s,y) ⟨left_mem_uIcc,hy⟩).2 i).eq_of_nhds
      change diff T E i (s,y) = diff T E' i (s,y)
      simp only [electric_rate h.toEquations,electric_rate h'.toEquations,
        Pi.sub_apply,curl_local h.b h'.b (hb y hy),hm]
    · rw [electric_wave h hj,electric_wave h' hj']
      intro y hy
      exact (((dir_local T ((hc y hy).2 i)).neg).sub
        (dir_local (axis i) (hc y hy).1)).eq_of_nhds
  · apply Kirchhoff.cone_local s (h.b i) (h'.b i) x _ (fun y hy => hb y hy i)
    · intro y hy
      rw [h.faraday,h'.faraday,curl_local h.e h'.e (he y hy)]
    · rw [magnetic_wave h hj,magnetic_wave h' hj']
      intro y hy
      rw [rot,rot,(dir_local _ ((hc y hy).2 (i+2))).eq_of_nhds,
        (dir_local _ ((hc y hy).2 (i+1))).eq_of_nhds]

end Electrodynamics
end
end Theory
