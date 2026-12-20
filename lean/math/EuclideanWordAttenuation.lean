import math.EuclideanWordPulse

/-!
# Uniform error over all finite probes for an arbitrarily large excitation energy
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

namespace Pulse
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Filter Topology

def baseline : List (Symbol ℝ) → ℂ
  | [] => 1
  | none :: w => baseline w
  | some _ :: w => baseline w / 2

/-- The excitation coordinate is of order r, so the effect on a
separated vacuum response is of order r squared, uniformly in length. -/
theorem coordinates (r : Band) (w : List (Symbol ℝ)) :
    ∃ x y, (model r).state w = ket x y ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ r.val ∧
      ‖x - baseline w‖ ≤ r.val^2 := by
  have hr := r.property.1
  have h1 := r.property.2
  induction w with
  | nil => exact ⟨1,0,rfl,by simp,by simpa using hr,by simp [baseline,sq_nonneg]⟩
  | cons a w ih =>
    obtain ⟨x,y,e,u,v,d⟩ := ih
    have k : ‖(r.val : ℂ)*y‖ ≤ r.val^2 := by
      rw [norm_mul,Complex.norm_of_nonneg hr,sq]
      exact mul_le_mul_of_nonneg_left v hr
    have b : r.val^2 ≤ r.val := by nlinarith
    change ∃ p q, (model r).letters a ((model r).state w) = ket p q ∧ _
    rw [e]
    cases a with
    | none => exact ⟨x,_,move r x y,u,k.trans b,d⟩
    | some i =>
      have l : ‖(x+(r.val : ℂ)*y)/2‖ ≤ 1 := by
        rw [norm_div,Complex.norm_ofNat]
        linarith only [norm_add_le x ((r.val : ℂ)*y),u,k,b,h1]
      refine ⟨_,_,separated r x y i,l,?_,?_⟩
      · rw [norm_mul,Complex.norm_of_nonneg hr]
        exact mul_le_of_le_one_right hr l
      · rw [baseline,← sub_div,show x + (r.val:ℂ)*y - baseline w =
          (x - baseline w) + (r.val:ℂ)*y by ring,norm_div,Complex.norm_ofNat]
        linarith only [norm_add_le (x-baseline w) ((r.val:ℂ)*y),d,k]

theorem attenuation (r : Band) (w : List (Symbol ℝ)) :
    ‖(model r).table w - baseline w‖ ≤ r.val^2 := by
  obtain ⟨x,y,h,_,_,e⟩ := coordinates r w
  change ‖⟪ket 1 0,(model r).state w⟫_ℂ - _‖ ≤ _
  rw [h,dot,map_one,map_zero,mul_one,mul_zero,add_zero]
  exact e

/-- Just two insertions already identify the transfer eigenvalue. -/
theorem double (r : Band) : (model r).table [some 0,some 0] = (1+(r.val:ℂ)^2)/4 := by
  have g : (model r).Ω = ket 1 0 := rfl
  rw [Sample.table,CyclicDictionary.response,CyclicDictionary.word,CyclicDictionary.word,
    CyclicDictionary.word,g,separated,separated,dot,map_one,map_zero]
  ring

theorem identify {r s : Band} (h : (model r).table [some 0,some 0] =
    (model s).table [some 0,some 0]) : r = s := by
  rw [double,double] at h
  have k : r.val ^ 2 = s.val ^ 2 := by
    have a : (r.val : ℂ) ^ 2 = (s.val : ℂ) ^ 2 := by linear_combination 4 * h
    exact_mod_cast a
  exact Subtype.ext ((sq_eq_sq₀ r.property.1 s.property.1).mp k)

def decay (n : ℕ) : Band :=
  ⟨Real.exp (-(n:ℝ)),(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by simp)⟩

theorem decay_pos (n : ℕ) : 0 < (decay n).val := Real.exp_pos _

theorem error {n k : ℕ} (h : n ≤ k) (w : List (Symbol ℝ)) :
    ‖(model (decay k)).table w - baseline w‖ ≤ Real.exp (-(n:ℝ)) := by
  have p := (decay k).property
  refine (attenuation _ w).trans ((show (decay k).val^2 ≤ (decay k).val by
    nlinarith [p.1,p.2]).trans ?_)
  exact Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr h))

theorem limiting : Tendsto (fun n => (model (decay n)).table) atTop (𝓝 baseline) := by
  apply tendsto_pi_nhds.mpr
  intro w
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    (fun _ => norm_nonneg _) (fun _ => error le_rfl w)

end Pulse

end
end Theory.EuclideanWord
