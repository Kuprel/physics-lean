import FromAxioms.GreenPowers

/-!
# Cutoff-uniform integrability of powers of the free propagator

For each fixed p ≥ 1 the lattice integral of G^p, multiplied by the
mass squared, is bounded by a number depending only on p whenever the
side of the torus is at least one Compton wavelength. No Fourier
asymptotics or continuum comparison are used.
-/
namespace FromAxioms.UniformGreen
open QuarticLattice MassiveGreen GridVariation GreenPowers Finset Real
noncomputable section

private theorem cauchy {I : Type} [Fintype I] (a b c : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, 64*(a i)^2 ≤ b i*c i) :
    64*(∑ i, a i)^2 ≤ (∑ i, b i) * ∑ i, c i := by
  have p : |8 * ∑ i, a i| ≤ √(∑ i, b i) * √(∑ i, c i) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans
      (sum_sqrt_mul_sqrt_le univ hb hc))
    rw [← sqrt_mul (hb i),← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    nlinarith only [h i]
  have r := pow_le_pow_left₀ (abs_nonneg _) p 2
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt (sum_nonneg fun i _ => hb i),
    sq_sqrt (sum_nonneg fun i _ => hc i)] at r
  linarith only [r]

variable {n : ℕ} {m : ℝ}

theorem count (p : Site n → ℝ) :
    (∑ e : Bond n, (p (nextSite e) + p e.1)) = 4 * ∑ i, p i := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,nextSite,neighbor,↓reduceIte,one_ne_zero,sum_add_distrib]
  have h : (∑ i : Site n, p (i.1+1,i.2)) = ∑ i, p i := by
    refine Fintype.sum_equiv (Equiv.addRight ((1,0) : Site n)) _ _ (fun i => ?_)
    change _ = p (i.1+1,i.2+0)
    rw [add_zero]
  have v : (∑ i : Site n, p (i.1,i.2+1)) = ∑ i, p i := by
    refine Fintype.sum_equiv (Equiv.addRight ((0,1) : Site n)) _ _ (fun i => ?_)
    change _ = p (i.1+0,i.2+1)
    rw [add_zero]
  rw [h,v]
  ring

theorem totalVariation (hm : 0 < m) (j : Site n) (k : ℕ) :
    64 * (variation (fun i => high k (green m j i)))^2 ≤
      4 * ∑ i, power k (green m j i) := by
  let u := green m j
  let w := fun i => high k (u i)
  let p := fun i => power k (u i)
  let b := fun e : Bond n => energy (level k) (u (nextSite e)) (u e.1)
  let c := fun e : Bond n => p (nextSite e) + p e.1
  have a := nonneg hm j
  have hc (e) : 0 ≤ c e := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := cauchy (fun e => |diff w e|) b c
    (fun _ => energy_nonneg (pos k) (a _) (a _)) hc
    (fun _ => edge k (a _) (a _))
  refine h.trans ((mul_le_of_le_one_left (sum_nonneg (fun i _ => hc i))
    (dissipation hm j (pos k))).trans (le_of_eq (count p)))

theorem bound (hm : 0 < m) (size : 1 ≤ (((n+1)*(n+1) : ℕ):ℝ) * (m*spacing n))
    (j : Site n) (k : ℕ) :
    (m*spacing n)^2 * (∑ i, (green m j i^(k+1))^2) ≤ 4 * level k ^ (2*k+1) := by
  let u := green m j
  let w := fun i => high k (u i)
  let p := fun i => power k (u i)
  let d := m * spacing n
  have hu := nonneg hm j
  have a : 64 * (∑ i, w i)^2 ≤ (∑ i, u i) * ∑ i, p i :=
    cauchy w u p hu (fun _ => sq_nonneg _) (fun i => high_dom k (hu i))
  have b : 64 * (d^2 * ∑ i, w i)^2 ≤ d^2 * ∑ i, p i := by
    have e : d^2 * (∑ i, u i) = 1 := mass hm j
    calc
      _ = d^2 * (d^2 * (64 * (∑ i, w i)^2)) := by ring
      _ ≤ d^2 * (d^2 * ((∑ i, u i) * ∑ i, p i)) := by gcongr
      _ = _ := by rw [← mul_assoc (d^2) (∑ i, u i),e,one_mul]
  have c : 64 * (d * variation w)^2 ≤ 4 * (d^2 * ∑ i, p i) := by
    have h : 64 * (variation w)^2 ≤ 4 * ∑ i, p i := totalVariation hm j k
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d)]
  have r : d^2 * (∑ i, (w i)^2) ≤ (d^2 * (∑ i, w i) + d * variation w)^2 :=
    GridVariation.square size w (fun _ => le_max_right _ _)
  have l : (∑ i, p i) ≤ ∑ i, (2 * level k^(2*k+1) * u i + 2 * (w i)^2) :=
    sum_le_sum fun i _ => low k (hu i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at l
  have z := mul_le_mul_of_nonneg_left l (sq_nonneg d)
  rw [mul_add (d^2),mul_left_comm (d^2) (2 * _),show d^2 * (∑ i, u i) = 1 from mass hm j] at z
  have nn : 0 ≤ level k ^ (2*k+1) := pow_nonneg (pos k).le _
  change d^2 * (∑ i, p i) ≤ _
  linarith only [b,c,r,z,nn,sq_nonneg (d^2 * (∑ i, w i) - d * variation w)]

/-- Includes odd powers, with no scale-dependent volume term. -/
theorem all_powers (hm : 0 < m)
    (size : 1 ≤ (((n+1)*(n+1) : ℕ):ℝ) * (m*spacing n)) (j : Site n) (k : ℕ) :
    (m*spacing n)^2 * (∑ i, green m j i^(k+1)) ≤ 1 + 4*level k^(2*k+1) := by
  have h (i) : green m j i^(k+1) ≤ green m j i + (green m j i^(k+1))^2 := by
    have a := nonneg hm j i
    rcases le_total (green m j i) 1 with p|p
    · exact (pow_le_of_le_one a p (Nat.succ_ne_zero k)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · exact (le_self_pow₀ (one_le_pow₀ p) (by decide : (2:ℕ) ≠ 0)).trans
        (le_add_of_nonneg_left a)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => h i)
    (sq_nonneg ((m:ℝ)*spacing n))).trans ?_
  rw [sum_add_distrib,mul_add ((m*spacing n)^2),mass hm j]
  exact add_le_add le_rfl (bound hm size j k)

theorem fits (hm : 1 ≤ m) (n : ℕ) :
    1 ≤ (((n+1)*(n+1) : ℕ):ℝ) * (m*spacing n) := by
  unfold spacing
  push_cast
  field_simp
  nlinarith only [hm,show 0 ≤ (n:ℝ) by positivity]

end
end FromAxioms.UniformGreen
