import math.JacobiChange

/-!
# A family with hidden launch curvature

Writing r = h + ε/h², the added part of φ at time t is
t³ ((h−t)²/h + ε/h²) / 1000. At the reading time h the first
part and its derivative vanish exactly. The second part produces
an error small enough to hide inside the allowed noise.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Real Set UnsolvedTargets.MovingProbe

def warp (h r : ℝ) : Curve where
  φ t := t + (r*t^3-2*t^4+t^5/h)/1000
  q t := 1 + (3*r*t^2-8*t^3+5*t^4/h)/1000
  u t := (6*r*t-24*t^2+20*t^3/h)/1000
  p t := (6*r-48*t+60*t^2/h)/1000
  j t := (-48+120*t/h)/1000
  first t := by
    have d := (((hasDerivAt_pow 3 t).const_mul r).fun_sub
      ((hasDerivAt_pow 4 t).const_mul 2)).fun_add ((hasDerivAt_pow 5 t).div_const h)
    apply ((hasDerivAt_id' t).fun_add (d.div_const 1000)).congr_deriv
    norm_num
    ring
  second t := by
    have d := (((hasDerivAt_pow 2 t).const_mul (3*r)).fun_sub
      ((hasDerivAt_pow 3 t).const_mul 8)).fun_add (((hasDerivAt_pow 4 t).const_mul 5).div_const h)
    apply ((d.div_const 1000).const_add 1).congr_deriv
    norm_num
    ring
  third t := by
    have d := (((hasDerivAt_id' t).const_mul (6*r)).fun_sub
      ((hasDerivAt_pow 2 t).const_mul 24)).fun_add (((hasDerivAt_pow 3 t).const_mul 20).div_const h)
    apply (d.div_const 1000).congr_deriv
    norm_num
    ring
  fourth t := by
    have d := (((hasDerivAt_id' t).const_mul 48).const_sub (6*r)).fun_add
      (((hasDerivAt_pow 2 t).const_mul 60).div_const h)
    apply (d.div_const 1000).congr_deriv
    norm_num
    ring

variable {h ε r : ℝ}

theorem control (hh : 0 < h) (hi : h ≤ 1/1000) (hr : r ∈ Icc (0:ℝ) 2)
    (t : ℝ) (ht : t ∈ Icc 0 (2*h)) : (warp h r).Control t := by
  have t₀ := ht.1
  have t₁ : t ≤ 1/2 := by linarith [ht.2]
  have r₀ := hr.1
  have r₁ := hr.2
  have u₀ : 0 ≤ t/h := by positivity
  have u₁ : t/h ≤ 2 := (div_le_iff₀ hh).mpr ht.2
  have t₂ : t^2 ≤ 1 := pow_le_one₀ t₀ (by linarith)
  have t₃ : t^3 ≤ 1 := pow_le_one₀ t₀ (by linarith)
  constructor
  · change 1/2 ≤ 1+(3*r*t^2-8*t^3+5*t^4/h)/1000
    linarith [show 0 ≤ 3*r*t^2 by positivity,show 0 ≤ 5*t^4/h by positivity]
  · change |(6*r*t-24*t^2+20*t^3/h)/1000| ≤ 1/10
    rw [show 20*t^3/h = 20*t^2*(t/h) by ring,abs_le]
    have v := mul_le_mul t₂ u₁ u₀ zero_le_one
    have z := mul_le_mul r₁ t₁ t₀ (by norm_num)
    constructor <;> linarith [sq_nonneg t,mul_nonneg r₀ t₀,mul_nonneg (sq_nonneg t) u₀]
  · change |(6*r-48*t+60*t^2/h)/1000| ≤ 1/10
    rw [show 60*t^2/h = 60*t*(t/h) by ring,abs_le]
    have v := mul_le_mul t₁ u₁ u₀ (by norm_num)
    constructor <;> linarith [mul_nonneg t₀ u₀]
  change |(-48+120*t/h)/1000| ≤ 1/2
  rw [mul_div_assoc,abs_le]
  constructor <;> linarith

theorem launch (h r : ℝ) : (warp h r).K 0 = 3*r/1000 := by
  norm_num [Curve.K,warp]
  ring

theorem parameter (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    h+ε/h^2 ∈ Icc (0:ℝ) 2 := by
  have p := he.1
  exact ⟨by positivity,by linarith [(div_le_one (by positivity : 0 < h^2)).mpr he.2]⟩

def altered (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) : Run h :=
  let f := warp h (h+ε/h^2)
  let c := control hh hi (parameter hh hi he)
  { K := f.K, A := f.A, B := f.B, v := f.v, w := f.w
    t := h
    time := ⟨le_rfl,by linarith⟩
    start := by simp [f,Curve.A,Curve.B,Curve.v,Curve.w,warp]
    bounded := fun s hs => (c s hs).magnitude
    variation := fun _ hs _ ht => Curve.lipschitz c hs ht
    motion := fun s hs =>
      let p := (c s hs).pos
      ⟨f.dA p,f.dB p,f.dv p,f.dw p⟩ }

theorem endpoint (hh : 0 < h) (ε : ℝ) :
    let f := warp h (h+ε/h^2)
    f.φ h = h+h*ε/1000 ∧ f.q h = 1+3*ε/1000 := by
  dsimp [warp]
  constructor <;> field_simp <;> ring

end
end Theory.JacobiBounds
