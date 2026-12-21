import math.LoopReadings

/-!
# Passing from unscaled cross differences to physical forces

At each fixed resolution j the measured sides in units of h and rh
tend to 2/j. Thus it suffices to know the limit of an unscaled
four-corner log combination at that resolution.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

def Frame.cross (u : Frame) (s : Size) (j : ℕ) :=
  let k := s.h / j
  let m := s.r * k
  u.f (u.x+k+1) (u.y-m) + u.f (u.x-k) (u.y+m+1) -
    u.f (u.x-k) (u.y-m) - u.f (u.x+k+1) (u.y+m+1)

def Size.unitX (s : Size) (j : ℕ) := (2*((s.h/j:ℕ):ℝ)+1)/s.h
def Size.unitY (s : Size) (j : ℕ) := (2*((s.r*(s.h/j):ℕ):ℝ)+1)/((s.r*s.h:ℕ):ℝ)

theorem Frame.rescale (u : Frame) {s : Size} (p : 0 < s.h) (q : 0 < s.r) (j : ℕ) :
    u.sample s j = u.factor s*u.cross s j / (s.unitX j*s.unitY j) := by
  unfold sample factor cross Size.unitX Size.unitY reading mixed secant
  dsimp only
  push_cast
  field_simp
  ring

variable {X : Type*} {l : Filter X} {s : X → Size} {t : X → Frame} {j : ℕ}

theorem chunks (p : 0 < j) :
    Tendsto (fun n : ℕ => ((n/j:ℕ):ℝ)/n) atTop (𝓝 (1/(j:ℝ))) := by
  have z := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat p)
  rw [sub_zero] at z
  refine (z.div_const (j:ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n q
  have e : ((n%j:ℕ):ℝ) + j*((n/j:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n j
  field_simp
  linarith only [e]

theorem depth_large (h : Tendsto (fun x => (s x).h) l atTop)
    (r : ∀ᶠ x in l, 0 < (s x).r) :
    Tendsto (fun x => (s x).r*(s x).h) l atTop := by
  apply tendsto_atTop_mono' l _ h
  filter_upwards [r] with x a
  exact Nat.le_mul_of_pos_left _ a

theorem width_limit (h : Tendsto (fun x => (s x).h) l atTop) (p : 0 < j) :
    Tendsto (fun x => (s x).unitX j) l (𝓝 (2/(j:ℝ))) := by
  have m := (((chunks p).comp h).const_mul 2).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp h)
  rw [add_zero,← mul_div_assoc,mul_one] at m
  apply m.congr
  intro x
  simp only [Function.comp_apply,Size.unitX]
  ring

theorem depth_limit (h : Tendsto (fun x => (s x).h) l atTop)
    (r : ∀ᶠ x in l, 0 < (s x).r) (p : 0 < j) :
    Tendsto (fun x => (s x).unitY j) l (𝓝 (2/(j:ℝ))) := by
  have m := (((chunks p).comp h).const_mul 2).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (depth_large h r))
  rw [add_zero,← mul_div_assoc,mul_one] at m
  apply m.congr'
  filter_upwards [r,h.eventually (eventually_gt_atTop 0)] with x a b
  simp only [Function.comp_apply,Size.unitY,Nat.cast_mul]
  field_simp

theorem sample_limit (h : Tendsto (fun x => (s x).h) l atTop)
    (r : ∀ᶠ x in l, 0 < (s x).r) (p : 0 < j)
    {A c : ℝ} (v : Tendsto (fun x => (t x).factor (s x)) l (𝓝 A))
    (e : Tendsto (fun x => (t x).cross (s x) j) l (𝓝 c)) :
    Tendsto (fun x => (t x).sample (s x) j) l (𝓝 (A*c/(2/(j:ℝ))^2)) := by
  rw [sq]
  refine ((v.mul e).div ((width_limit h p).mul (depth_limit h r p)) (by positivity)).congr' ?_
  filter_upwards [r,h.eventually (eventually_gt_atTop 0)] with x a b
  exact ((t x).rescale b a j).symm

theorem probes_of_cross {A B : ℝ} {c : ℕ → ℝ} (z : 0 ≤ B)
    (h : Tendsto (fun x => (s x).h) l atTop)
    (u : ∀ᶠ x in l, Allows (t x) (s x) B)
    (v : Tendsto (fun x => (t x).factor (s x)) l (𝓝 A))
    (e : ∀ᶠ j in atTop, Tendsto (fun x => (t x).cross (s x) j) l (𝓝 (c j))) :
    Probes l t (fun j => A*c j/(2/(j:ℝ))^2) := by
  refine ⟨s,A+1,B,z,u.and (v.eventually (ge_mem_nhds (by linarith))),?_⟩
  filter_upwards [eventually_gt_atTop 0,e] with j p a
  exact sample_limit h (u.mono fun _ g => g.ratio) p v a

end
end Theory.LoopBounds
