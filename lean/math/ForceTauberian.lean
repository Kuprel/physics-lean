import Mathlib
import math.Irreducible

/-!
# From the static potential to the force at integer distances

Assume the potential is σ R + b − c/R + o(1/R) and that the force is
a supporting slope at large integer separations. No differentiability of
the remainder is needed. Secants to proportional distances have a
computable scaled limit, and squeeze the local force. The statement
works for either endpoint convention for a concave discrete potential.
-/
namespace Theory.ForceTauberian
noncomputable section
set_option autoImplicit false
open Filter Set Topology

def supports (V F : ℕ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ r s : ℕ, n ≤ r → n ≤ s → V s - V r ≤ F r * ((s:ℝ)-r)

def expansion (V : ℕ → ℝ) (σ b c : ℝ) : Prop :=
  Tendsto (fun r : ℕ => (r:ℝ) * (V r - σ*r - b)) atTop (𝓝 (-c))

def scaled (F : ℕ → ℝ) (σ : ℝ) (r : ℕ) := (r:ℝ)^2 * (F r-σ)

def dilate (a : ℝ) (r : ℕ) := ⌊a*r⌋₊

def slope (V : ℕ → ℝ) (a : ℝ) (r : ℕ) :=
  (V (dilate a r) - V r) / ((dilate a r:ℝ)-r)

variable {V F : ℕ → ℝ} {σ b c a : ℝ}

theorem between {n : ℕ} (u : ∀ r : ℕ, n ≤ r → V (r+1)-V r ≤ F r)
    (l : ∀ r : ℕ, n ≤ r → F (r+1) ≤ V (r+1)-V r)
    {r s : ℕ} (hr : n ≤ r) (h : r ≤ s) :
    F s * ((s:ℝ)-r) ≤ V s-V r ∧ V s-V r ≤ F r * ((s:ℝ)-r) ∧ F s ≤ F r := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ s h ih =>
    have u' := u s (hr.trans h)
    have l' := l s (hr.trans h)
    have p : (0:ℝ) ≤ (s:ℝ) - r := sub_nonneg.mpr (by exact_mod_cast h)
    push_cast
    refine ⟨?_,?_,l'.trans (u'.trans ih.2.2)⟩
    · linarith only [l',ih.1,mul_le_mul_of_nonneg_right (l'.trans u') p]
    linarith only [ih.2.1,u',ih.2.2]

theorem supports_of_bounds {n : ℕ} (u : ∀ r : ℕ, n ≤ r → V (r+1)-V r ≤ F r)
    (l : ∀ r : ℕ, n ≤ r → F (r+1) ≤ V (r+1)-V r) : supports V F := by
  refine ⟨n,?_⟩
  intro r s hr hs
  rcases le_total r s with h|h
  · exact (between u l hr h).2.1
  linarith only [(between u l hs h).1]

theorem supports.antitone (s : supports V F) : ∃ n : ℕ, AntitoneOn F (Ici n) := by
  obtain ⟨n,s⟩ := s
  refine ⟨n,?_⟩
  intro i hi j hj h
  rcases h.eq_or_lt with rfl|h'
  · exact le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (show (i:ℝ) < j by exact_mod_cast h'))
  linarith only [s i j hi hj,s j i hj hi]

theorem ratio (p : 0 < a) :
    Tendsto (fun r : ℕ => (dilate a r:ℝ)/r) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop p.le).comp tendsto_natCast_atTop_atTop

theorem far (p : 0 < a) : Tendsto (dilate a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop p)

theorem above (h : 1 < a) : ∀ᶠ r in atTop, r < dilate a r := by
  filter_upwards [(ratio (zero_lt_one.trans h)).eventually (lt_mem_nhds h),
    eventually_gt_atTop 0] with r e hr
  have u := (lt_div_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r)).mp e
  simpa using u

theorem below (p : 0 < a) (h : a < 1) : ∀ᶠ r in atTop, dilate a r < r := by
  filter_upwards [(ratio p).eventually (gt_mem_nhds h),eventually_gt_atTop 0] with r e hr
  have u := (div_lt_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r)).mp e
  simpa using u

theorem secant (e : expansion V σ b c) (p : 0 < a) (ha : a ≠ 1) :
    Tendsto (scaled (slope V a) σ) atTop (𝓝 (c/a)) := by
  have u := ratio p
  have y := far p
  have w := ((e.comp y).div u p.ne').sub e
  have lim := w.div (u.sub_const 1) (sub_ne_zero.mpr ha)
  rw [show (-c/a - -c)/(a-1) = c/a by field_simp; ring] at lim
  refine lim.congr' ?_
  have ne : ∀ᶠ r in atTop, dilate a r ≠ r := by
    rcases ha.lt_or_gt with h|h
    · exact (below p h).mono fun _ hz => hz.ne
    exact (above h).mono fun _ hz => hz.ne'
  filter_upwards [ne,eventually_gt_atTop 0,y.eventually (eventually_gt_atTop 0)] with r d hr hy
  have dr : (r:ℝ) ≠ 0 := by positivity
  have dy : (dilate a r:ℝ) ≠ 0 := by positivity
  have dn : (dilate a r:ℝ) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast d)
  simp only [Pi.div_apply,Function.comp_apply,scaled,slope]
  rw [div_sub_one dr]
  field_simp
  ring

theorem correction (e : expansion V σ b c) (s : supports V F) :
    Tendsto (scaled F σ) atTop (𝓝 c) := by
  obtain ⟨m,s⟩ := s
  have t : Tendsto (fun a : ℝ => c/a) (𝓝 1) (𝓝 c) := by
    have l : ContinuousAt (fun a : ℝ => c/a) 1 := by fun_prop (disch := norm_num)
    simpa using l.tendsto
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have r : ∀ᶠ a in 𝓝[>] (1:ℝ), z < c/a :=
      (t.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hz)
    obtain ⟨a,hz',ha⟩ := (r.and self_mem_nhdsWithin).exists
    have p : 0 < a := zero_lt_one.trans ha
    have k := secant e p (ne_of_gt ha)
    filter_upwards [k.eventually (lt_mem_nhds hz'),above ha,eventually_ge_atTop m] with n u v hn
    apply lt_of_lt_of_le u
    have g : slope V a n ≤ F n :=
      (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast v : (n:ℝ) < dilate a n))).mpr
        (s n _ hn (hn.trans v.le))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right g _) (sq_nonneg _)
  intro z hz
  have r : ∀ᶠ a in 𝓝[<] (1:ℝ), c/a < z :=
    (t.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz)
  have pos : ∀ᶠ a in 𝓝[<] (1:ℝ), 0 < a :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨a,hz',p,ha⟩ := (r.and (pos.and self_mem_nhdsWithin)).exists
  have k := secant e p (ne_of_lt ha)
  filter_upwards [k.eventually (gt_mem_nhds hz'),below p ha,
    (far p).eventually (eventually_ge_atTop m)] with n u v hn
  apply lt_of_le_of_lt _ u
  have g : F n ≤ slope V a n :=
    (le_div_iff_of_neg (sub_neg.mpr (by exact_mod_cast v : (dilate a n:ℝ) < n))).mpr
      (s n _ (hn.trans v.le) hn)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right g _) (sq_nonneg _)

theorem leading (h : Tendsto (scaled F σ) atTop (𝓝 c)) : Tendsto F atTop (𝓝 σ) := by
  have q : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have r := (h.div_atTop q).add_const σ
  rw [zero_add] at r
  refine r.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [scaled]
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

end
end Theory.ForceTauberian
