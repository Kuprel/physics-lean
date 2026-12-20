import math.BMNWrapMass

/-!
# The four elementary Cauchy integrals in the virtual momentum
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set Filter Topology
variable {f g : ℝ → ℝ} {a b q : ℝ}

theorem Primitive.add (m : Primitive f a) (n : Primitive g b) :
    Primitive (fun x => f x + g x) (a+b) := by
  obtain ⟨F,d,z,t⟩ := m
  obtain ⟨G,e,w,v⟩ := n
  exact ⟨fun x => F x+G x,fun x => (d x).add (e x),by simp only [z,w,zero_add],by rw [mul_add]; exact t.add v⟩

theorem Primitive.scale (m : Primitive f a) (c : ℝ) :
    Primitive (fun x => c*f x) (c*a) := by
  obtain ⟨F,d,z,t⟩ := m
  exact ⟨fun x => c*F x,fun x => (d x).const_mul c,by simp only [z,mul_zero],
    by rw [mul_left_comm]; exact t.const_mul c⟩

theorem Primitive.congr (m : Primitive f a) (e : ∀ x, f x = g x) (h : a = b) :
    Primitive g b := by rwa [← funext e,← h]

def pole (q : ℝ) (n : ℕ) (x : ℝ) := 1/(x^2+q^2)^n

theorem pole_mass {n : ℕ} (m : Primitive (pole q n) a) : Mass (pole q n) a :=
  m.mass (by intro x; simp only [pole,neg_sq]) (by intro x; unfold pole; positivity)

theorem pole_one (hq : 0 < q) : Primitive (pole q 1) (1/(2*q)) := by
  refine ⟨fun x => arctan (x/q)/q,?_,by simp,?_⟩
  · intro x
    convert! (((hasDerivAt_id' x).div_const q).arctan).div_const q using 1
    rw [pole,pow_one]
    field_simp
    ring
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const hq)
  rw [show π*(1/(2*q)) = π/2/q by ring]
  exact h.div_const _

theorem vanishing (q : ℝ) (n : ℕ) :
    Tendsto (fun x => x/(x^2+q^2)^(n+1)) atTop (𝓝 0) := by
  have s : Tendsto (fun x : ℝ => x^2+q^2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by decide))
  have r := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul
    (((tendsto_const_nhds (x := q^2)).div_atTop s).const_sub 1)
  have p := r.mul (s.inv_tendsto_atTop.pow n)
  rw [zero_mul,zero_mul] at p
  apply p.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Pi.inv_apply,inv_pow,pow_succ]
  field_simp
  ring

theorem pole_step (hq : 0 < q) {n : ℕ} (m : Primitive (pole q (n+1)) a) :
    Primitive (pole q (n+2)) ((2*(n:ℝ)+1)*a/(2*((n:ℝ)+1)*q^2)) := by
  let r := 2*((n:ℝ)+1)
  have p : Primitive (fun x => r*q^2*pole q (n+2) x - (r-1)*pole q (n+1) x) 0 := by
    refine ⟨fun x => x/(x^2+q^2)^(n+1),?_,by simp,by rw [mul_zero]; exact vanishing q n⟩
    intro x
    have d := ((((hasDerivAt_id' x).pow 2).add_const (q^2)).pow (n+1))
    convert! (hasDerivAt_id' x).div d (by simp only [Pi.pow_apply]; positivity) using 1
    simp only [pole,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,Nat.reduceSub,pow_one,r]
    rw [pow_succ _ (n+1),pow_succ _ n]
    field_simp
    ring
  have k := (p.add (m.scale (r-1))).scale (r*q^2)⁻¹
  apply k.congr
  · intro x
    rw [sub_add_cancel,inv_mul_cancel_left₀ (show r*q^2 ≠ 0 by unfold r; positivity)]
  unfold r
  field_simp
  ring

end
end Theory.PlaneWave.Wrapping
