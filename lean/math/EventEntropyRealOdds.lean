import math.EventEntropySoft
import math.EventEntropyFlux

/-!
# Continuum uniqueness and finite integrality

A smooth interpolation calibrated by the soft spectrum exists.
It gives the unique allowed finite jump, including its sign. No
literal finite state enumeration at every positive real mass can
give that continuous interpolation.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

def ideal (G x y : ℝ) := exp (4*π*G*(x^2-y^2))

variable {G : ℝ}

theorem smooth (g : 0 < G) : SmoothLaw G (ideal G) := by
  refine ⟨fun _ _ _ _ => exp_pos _,?_,?_⟩
  · intro x _ y _ z _
    rw [ideal,ideal,ideal,← exp_add]
    congr 1
    ring
  intro x a
  let k := 8*π*G*x
  have p : 0 < k := by unfold k; positivity
  have d : HasDerivAt (fun h => ideal G (x+h) x) k 0 := by
    apply ((((((hasDerivAt_id' (0:ℝ)).const_add x).pow 2).sub_const
      (x^2)).const_mul (4*π*G)).exp).congr_deriv
    simp [k]
    ring
  have e := ((hasDerivAt_id' (0:ℝ)).const_mul k).exp.tendsto_slope
  rw [mul_zero,exp_zero,mul_one,one_mul] at e
  have t := d.tendsto_slope.div e p.ne'
  rw [div_self p.ne'] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with h v
  have n : h ≠ 0 := v
  rw [Pi.div_apply,slope_def_field,slope_def_field,sub_zero,div_div_div_cancel_right₀ n]
  simp [ideal,k,stationary]

theorem soft_spectrum (g : 0 < G) {x : ℝ} (a : 0 < x) :
    Tendsto (fun h => (ideal G (x+h) x - 1)*production G x h) (𝓝[>] 0) (𝓝 1) := by
  apply (((smooth g).soft x a).mono_left (nhdsGT_le_nhdsNE _)).congr'
  filter_upwards [self_mem_nhdsWithin] with h v
  rw [strength g a v,stationary,mul_one_div]

theorem no_integer_continuum (g : 0 < G) {d : ℝ → ℕ} (p : ∀ x > 0, 0 < d x) :
    ¬SmoothLaw G (fun x y => (d x:ℝ)/d y) := by
  intro w
  have m : 0 < (d 1:ℝ) := by exact_mod_cast p 1 one_pos
  have v := (w.slope g one_pos).continuousAt
  rw [ContinuousAt,w.diagonal one_pos] at v
  have l := v.eventually (eventually_lt_nhds
    (show (1:ℝ) < ((d 1:ℝ)+1)/d 1 by rw [lt_div_iff₀ m,one_mul]; linarith))
  obtain ⟨x,u,k⟩ := (eventually_mem_nhdsWithin.and
    (l.filter_mono (nhdsWithin_le_nhds (s:=Ioi 1)))).exists
  have a : 1 < x := u
  have t := w.integrate g (one_pos.trans a) one_pos
  have j : 0 < log ((d x:ℝ)/d 1) := by
    rw [t]
    apply mul_pos (by positivity)
    exact sub_pos.mpr (pow_lt_pow_left₀ a zero_le_one (by decide : 2 ≠ 0))
  have z : 0 < (d x:ℝ) := by exact_mod_cast p x (one_pos.trans a)
  have i := (log_pos_iff (div_pos z m).le).mp j
  rw [lt_div_iff₀ m,one_mul] at i
  rw [div_lt_div_iff_of_pos_right m] at k
  have h : d 1 < d x := by exact_mod_cast i
  have e : d x < d 1 + 1 := by exact_mod_cast k
  omega

end
end Theory.EventGeometry.Entropy
