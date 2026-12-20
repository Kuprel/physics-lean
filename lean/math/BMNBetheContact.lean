import math.BMNBetheWeak
import math.BMNCoefficients

/-!
# Matching the actual two-loop contact contribution at fixed charge
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology

theorem chain_rate {x : ℝ → ℝ} {a b : ℝ}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 a))
    (hr : Tendsto (fun t => (x t-a)/t) (𝓝[>] 0) (𝓝 b))
    {f : ℝ → ℝ} {c : ℝ} (h : HasDerivAt f c a) :
    Tendsto (fun t => (f (x t)-f a)/t) (𝓝[>] 0) (𝓝 (b*c)) := by
  have t := hr.mul ((continuousAt_dslope_same.mpr h.differentiableAt).tendsto.comp hx)
  rw [dslope_same,h.deriv] at t
  apply t.congr
  intro g
  have k := sub_smul_dslope f a (x g)
  rw [smul_eq_mul] at k
  rw [Function.comp_apply,div_mul_eq_mul_div,k]

def velocity (J : ℕ) (x : ℝ) := 2*((J:ℝ)/π)^2*sin x*cos x

theorem band_deriv (J : ℕ) (x : ℝ) : HasDerivAt (band J) (velocity J x) x := by
  convert! ((hasDerivAt_sin x).const_mul ((J:ℝ)/π)).pow 2 using 1
  unfold velocity
  norm_num
  ring

theorem contact (J n : ℕ) :
    displacement J n * velocity J (angle J n) - firstCoeff J n ^ 2 / 4 =
      secondCoeff J n := by
  rw [displacement,velocity,secondCoeff,firstCoeff]
  field_simp
  ring

theorem excess_eq (J : ℕ) {g : ℝ} (hg : 0 ≤ g) (x : ℝ) :
    excess J g x + excess J g x^2 / 4 = g * band J x := by
  rw [excess,energy]
  linear_combination freq_sq J hg x

variable {J n : ℕ} {d : ℝ} {x : ℝ → ℝ}

theorem first_weak (hx : Tendsto x (𝓝[>] 0) (𝓝 (angle J n))) :
    Tendsto (fun g => excess J g (x g)/g) (𝓝[>] 0) (𝓝 (firstCoeff J n)) := by
  have k := (band_deriv J (angle J n)).continuousAt.tendsto.comp hx
  rw [band_eq] at k
  have z : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have w : Tendsto (fun g : ℝ => freq J g (x g)) (𝓝[>] 0) (𝓝 1) := by
    simpa [freq,Function.comp_def] using ((z.mul k).const_add 1).sqrt
  have t := (k.const_mul 2).div (w.add_const 1) (by norm_num)
  rw [show 2*firstCoeff J n/(1+1)=firstCoeff J n by ring] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  rw [Pi.div_apply,Function.comp_apply,excess,energy,
    show 2*freq J g (x g)-2 = 2*(freq J g (x g)-1) by ring,freq_shift J hg.le]
  field_simp

theorem two_loop_expansion (hn : 0 < n) (h : 2*n ≤ J)
    (s : ∀ᶠ g in 𝓝[>] 0, Solution J n g d (x g))
    (hx : Tendsto x (𝓝[>] 0) (𝓝 (angle J n))) :
    Expansion (fun g => excess J g (x g)) (firstCoeff J n) (secondCoeff J n) := by
  have a := first_weak hx
  refine ⟨a,?_⟩
  have k := chain_rate hx (weak_rate hn h s hx) (band_deriv J (angle J n))
  have t := k.sub ((a.pow 2).div_const 4)
  rw [contact,band_eq] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  field_simp
  linear_combination -4 * excess_eq J hg.le (x g)

theorem common_expansion (d : ℝ) (hJ : 2 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) :
    ∃ (x f : ℝ → ℝ), (∀ᶠ g in 𝓝[>] 0, Solution J n g d (x g) ∧ Actual J g (f g)) ∧
      Expansion f (firstCoeff J n) (secondCoeff J n) ∧
      Expansion (fun g => excess J g (x g)) (firstCoeff J n) (secondCoeff J n) ∧
      Tendsto (fun g => (excess J g (x g)-f g)/g^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨x,s,hx⟩ := weak_solutions d hn h
  obtain ⟨f,hf,k⟩ := particle_expansion hJ h
  have e := two_loop_expansion hn h s hx
  refine ⟨x,f,s.and hf,k,e,?_⟩
  have q := e.2.sub k.2
  rw [sub_self] at q
  apply q.congr
  intro g
  rw [← sub_div,sub_sub_sub_cancel_right]

end
end Theory.PlaneWave.Bethe
