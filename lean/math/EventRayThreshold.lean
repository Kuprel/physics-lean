import math.EventLightPath

/-!
# The exact threshold for outward passage and circular light

Positive radial velocity throughout the open exterior is possible
strictly below the barrier. At equality a circular photon orbit carries
the same conserved quantities. A photon on that circle is not an
outgoing ray at the observer.
-/
namespace Theory.EventGeometry.Orbital.Ray
noncomputable section
open Set Orbit

def Passage (m E L : ℝ) : Prop :=
  ∃ (I : Set ℝ) (r w v ω : ℝ → ℝ), IsOpen I ∧ Convex ℝ I ∧ r '' I = Ioi (2*m) ∧
    ∀ t ∈ I, Geodesic m 0 r w v ω t ∧ 0 < v t ∧
      energy m (r t) (w t) (v t) = E ∧ angular (r t) (ω t) = L

def Circular (m E L : ℝ) : Prop :=
  ∃ w ω : ℝ, energy m (3*m) w 0 = E ∧ angular (3*m) ω = L ∧
    ∀ t, Geodesic m 0 (fun _ => 3*m) (fun _ => w) (fun _ => 0) (fun _ => ω) t

variable {m E L : ℝ}

theorem at_peak (hm : 0 < m) (L : ℝ) :
    27*m^2*potential m 0 L (3*m) = L^2 := by
  rw [show potential m 0 L (3*m) = L^2*barrier m (3*m) from by
    rw [potential,barrier]; ring,mul_left_comm,critical hm,mul_one]

theorem passage_iff (hm : 0 < m) (he : 0 < E) :
    Passage m E L ↔ L^2 < 27*m^2*E^2 := by
  constructor
  · rintro ⟨I,r,w,v,ω,_,_,im,h⟩
    obtain ⟨t,u,e⟩ := (show 3*m ∈ r '' I from by rw [im,mem_Ioi]; linarith)
    obtain ⟨a,b,c,d⟩ := h t u
    have g := (radial_integral a).2.2.1
    rw [c,d,e] at g
    rw [← g,mul_add,at_peak hm]
    exact lt_add_of_pos_left _ (by positivity)
  · intro k
    have h : Clear m E L := ⟨hm,he,k⟩
    exact ⟨_,_,_,_,_,h.open_window,h.window_convex,h.cover,fun _ => h.solution⟩

theorem circular_iff (hm : 0 < m) :
    Circular m E L ↔ L^2 = 27*m^2*E^2 := by
  constructor
  · rintro ⟨w,ω,c,d,h⟩
    have g : (0:ℝ)^2 + potential m 0 (angular (3*m) ω) (3*m) = (energy m (3*m) w 0)^2 :=
      (radial_integral (h 0)).2.2.1
    rw [c,d,zero_pow (by decide : 2 ≠ 0),zero_add] at g
    rw [← g,at_peak hm]
  · intro e
    have hr : 0 < 3*m := by positivity
    have f : 0 < lapse m (3*m) := sub_pos.mpr ((div_lt_one hr).mpr (by linarith))
    have p : (0:ℝ)^2 = E^2 - potential m 0 L (3*m) := by
      have k := at_peak hm L
      have eq := mul_left_cancel₀ (show 27*m^2 ≠ 0 by positivity) (k.trans e)
      rw [eq,sub_self]; norm_num
    have b : Orbit.slope m 0 L (3*m) = 0 := by simp [Orbit.slope]
    refine ⟨(E+0)/lapse m (3*m),L/(3*m)^2,?_,?_,fun t => ?_⟩
    · rw [energy,mul_div_cancel₀ _ f.ne']; ring
    · rw [angular,mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
    exact assembled (r := fun _ => 3*m) (v := fun _ => 0) hr f
      (hasDerivAt_const t _) (by rw [b,neg_zero,zero_div]; exact hasDerivAt_const t _) p

end
end Theory.EventGeometry.Orbital.Ray
