import math.BMNBetheContact

/-!
# First-order expansions on a punctured right neighborhood
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Filter Topology

/-- Both limits are from g>0. The actual value at g=0 is immaterial. -/
structure First (f : ℝ → ℝ) (a b : ℝ) : Prop where
  value : Tendsto f (𝓝[>] 0) (𝓝 a)
  rate : Tendsto (fun g => (f g-a)/g) (𝓝[>] 0) (𝓝 b)

namespace First

variable {f h : ℝ → ℝ} {a b c d : ℝ}

theorem congr (p : First f a b) (k : f =ᶠ[𝓝[>] 0] h) : First h a b :=
  ⟨p.value.congr' k,p.rate.congr' (k.mono fun g e => by rw [e])⟩

theorem const (a : ℝ) : First (fun _ => a) a 0 :=
  ⟨tendsto_const_nhds,by simp⟩

theorem add (p : First f a b) (q : First h c d) :
    First (fun g => f g+h g) (a+c) (b+d) := by
  refine ⟨p.value.add q.value,(p.rate.add q.rate).congr ?_⟩
  intro g
  ring

theorem neg (p : First f a b) : First (fun g => -f g) (-a) (-b) := by
  refine ⟨p.value.neg,p.rate.neg.congr ?_⟩
  intro g
  ring

theorem mul (p : First f a b) (q : First h c d) :
    First (fun g => f g*h g) (a*c) (b*c+a*d) := by
  refine ⟨p.value.mul q.value,((p.rate.mul q.value).add (q.rate.const_mul a)).congr ?_⟩
  intro g
  ring

theorem mul_zero (p : First f 0 b) (q : Tendsto h (𝓝[>] 0) (𝓝 c)) :
    First (fun g => f g*h g) 0 (b*c) := by
  have a := p.value.mul q
  rw [zero_mul] at a
  refine ⟨a,(p.rate.mul q).congr ?_⟩
  intro g
  ring

theorem div_const (p : First f a b) (r : ℝ) :
    First (fun g => f g/r) (a/r) (b/r) := by
  refine ⟨p.value.div_const _,(p.rate.div_const r).congr ?_⟩
  intro g
  ring

theorem div (p : First f a b) (q : First h c d) (hp : c ≠ 0) :
    First (fun g => f g/h g) (a/c) ((b*c-a*d)/c^2) := by
  have t := ((p.rate.mul_const c).sub (q.rate.const_mul a)).div (q.value.mul_const c)
    (mul_ne_zero hp hp)
  rw [← sq] at t
  refine ⟨p.value.div q.value hp,t.congr' ?_⟩
  filter_upwards [q.value.eventually_ne hp] with g hg
  rw [Pi.div_apply]
  ring_nf
  field_simp

theorem comp (p : First f a b) (hh : HasDerivAt h d a) :
    First (fun g => h (f g)) (h a) (b*d) :=
  ⟨hh.continuousAt.tendsto.comp p.value,chain_rate p.value p.rate hh⟩

theorem of_expansion (p : Expansion f a b) : First (fun g => f g/g) a b := by
  refine ⟨p.1,p.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  field_simp

theorem from_quotient (p : First (fun g => f g/g) a b) : First f 0 a := by
  have z : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have u := z.mul p.value
  rw [zero_mul] at u
  refine ⟨u.congr' ?_,by simpa using p.value⟩
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact mul_div_cancel₀ _ (ne_of_gt (show 0 < g from hg))

end First


open Real

theorem sinc_error (x : ℝ) : |sinc x - 1| ≤ x^2/6 := by
  have aux (y : ℝ) (h : 0 ≤ y) : |sinc y-1| ≤ y^2/6 := by
    rcases h.eq_or_lt with h|h
    · simp [← h]
    rw [abs_of_nonpos (sub_nonpos.mpr (sinc_le_one _)),sinc_of_ne_zero h.ne']
    field_simp
    linarith [sin_ge_sub_cube h.le]
  rcases le_total 0 x with h|h
  · exact aux x h
  simpa using aux (-x) (neg_nonneg.mpr h)

theorem sinc_deriv : HasDerivAt sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have l : Tendsto (fun t : ℝ => |t|/6) (𝓝[≠] 0) (𝓝 0) := by
    have t : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using t.abs.div_const 6
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [zero_add,sinc_zero,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_inv,← div_eq_inv_mul,
    div_le_iff₀ (abs_pos.mpr ht)]
  exact (sinc_error t).trans_eq (by rw [div_mul_eq_mul_div,← sq,sq_abs])

theorem atan_chord (x : ℝ) :
    dslope arctan 0 x * sinc (arctan x) = cos (arctan x) := by
  by_cases h : x = 0
  · simp [h]
  apply mul_left_cancel₀ h
  have k := sub_smul_dslope arctan 0 x
  rw [sub_zero,smul_eq_mul,arctan_zero,sub_zero] at k
  rw [← mul_assoc,k,sinc_identity]
  exact (div_eq_iff (cos_arctan_pos x).ne').mp
    (by rw [← tan_eq_sin_div_cos,tan_arctan])

theorem chord_deriv : HasDerivAt (dslope arctan 0) 0 0 := by
  have a : HasDerivAt (fun x => sinc (arctan x)) 0 0 := by
    have t := sinc_deriv
    rw [← arctan_zero] at t
    simpa using! t.comp 0 (hasDerivAt_arctan 0)
  have b := ((hasDerivAt_arctan 0).cos).fun_div a (by simp)
  have r : HasDerivAt (fun x => cos (arctan x) / sinc (arctan x)) 0 0 := by simpa using b
  apply r.congr_of_eventuallyEq
  filter_upwards [(continuous_sinc.comp continuous_arctan).continuousAt.eventually_ne
    (by simp : (sinc ∘ arctan) 0 ≠ 0)] with x hx
  exact (eq_div_iff hx).mpr (atan_chord x)

end
end Theory.PlaneWave.Bethe
