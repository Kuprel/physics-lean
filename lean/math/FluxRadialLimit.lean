import math.FluxRadial
import math.OrbitalConcentration

/-!
# The orbital window at a fixed rescaled height

Only the orbital number per unit flux enters the limit. The omitted
probability vanishes for every limiting squared radius below one.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Husimi Filter Topology

def scaledHeight (N : ℕ) (Y : ℝ) := Real.sqrt N * Y

def weightLimit (r : ℕ) (b Y : ℝ) := (Y^2 / (b + Y^2))^r

variable {J : ℕ → ℕ} {b Y : ℝ} {N : ℕ}

theorem shift_limit (e : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 b)) (q : ℕ) :
    Tendsto (fun N => ((J N+q:ℕ):ℝ)/N) atTop (𝓝 b) := by
  have h : Tendsto (fun N : ℕ => (q:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Nat.cast_add,add_div,add_zero] using e.add h

theorem scaled_pos (hn : 0 < N) (hy : 0 < Y) : 0 < scaledHeight N Y := by
  unfold scaledHeight
  positivity

theorem scaled_square (N : ℕ) (Y : ℝ) : (scaledHeight N Y)^2 = N*Y^2 := by
  rw [scaledHeight,mul_pow,Real.sq_sqrt (by positivity)]

theorem full_limit (b₀ : 0 ≤ b) (e : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 b))
    (r : ℕ) (hy : 0 < Y) :
    Tendsto (fun N => Husimi.average (J N) r (scaledHeight N Y)) atTop
      (𝓝 (weightLimit r b Y)) := by
  have h : Tendsto (fun N => radiusMean (J N)/N) atTop (𝓝 b) := by
    simpa only [Nat.cast_add,Nat.cast_one,radiusMean] using shift_limit e 1
  have d : 0 < b+Y^2 := by positivity
  have a : Tendsto (fun N => atMean (J N) r (scaledHeight N Y)) atTop
      (𝓝 (weightLimit r b Y)) := by
    apply (((tendsto_const_nhds (x := Y^2)).div (h.add_const (Y^2)) d.ne').pow r).congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [atMean,scaled_square]
    congr 1
    simp only [Pi.div_apply]
    field_simp
  have t := ((h.const_mul (ReciprocalPower.coefficient r)).div
    ((h.add_const (Y^2)).pow 2) (by positivity)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have w : Tendsto (fun N => width (J N) r (scaledHeight N Y) * radiusMean (J N))
      atTop (𝓝 0) := by
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [width,scaled_square]
    simp only [Pi.div_apply]
    field_simp
  have z : Tendsto (fun N => Husimi.average (J N) r (scaledHeight N Y) -
      atMean (J N) r (scaledHeight N Y)) atTop (𝓝 0) := by
    have c := (eventually_gt_atTop 0).mono fun N hn => concentration (J N) r (scaled_pos hn hy)
    exact squeeze_zero' (c.mono fun _ p => p.1) (c.mono fun _ p => p.2) w
  simpa only [sub_add_cancel,zero_add] using z.add a

theorem radial_limit (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 b)) (r : ℕ) (hy : 0 < Y) :
    Tendsto (fun N => radial N (J N) r (scaledHeight N Y)) atTop
      (𝓝 (weightLimit r b Y)) := by
  have t := radial_rate b₀ b₁ e r 0 (Y := fun N => scaledHeight N Y)
    ((eventually_gt_atTop 0).mono fun _ hn => scaled_pos hn hy)
  simpa only [pow_zero,one_mul,sub_add_cancel,zero_add] using t.add (full_limit b₀ e r hy)

end
end Theory.Droplet.Flux.Position
