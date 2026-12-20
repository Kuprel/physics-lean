import math.CoupledWaves

/-!
# Nonzero fields on the open chart

The Jacobi polynomials are one at the boundary. Pick one interior
point with nonzero product for each angular factor and for the
radial wave. This avoids any inference from a zero solution.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Set AdSNormal Filter Topology

theorem near_zero (u v b a : ℝ) (j : ℕ) :
    ∃ x ∈ Ioo (0:ℝ) 1, powers u v x * poly b a j x ≠ 0 := by
  have h : Tendsto (poly b a j) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (poly_smooth b a j).continuous.continuousAt.tendsto
      (x := 0) |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 ∧ poly b a j x ≠ 0 :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
      (h.eventually_ne one_ne_zero)
  obtain ⟨x,hx,p⟩ := e.exists
  exact ⟨x,hx,mul_ne_zero (powers_pos _ _ hx).ne' p⟩

theorem turn_ne (m : ℤ) (s : ℝ) : turn m s ≠ 0 := Complex.exp_ne_zero _

theorem witness3 (a : Three) : ∃ q, InThree q ∧ three a q ≠ 0 := by
  obtain ⟨y,hy,e⟩ : ∃ y ∈ Ioo (0:ℝ) 1,
    angular 1 a.1.natAbs a.2.1.natAbs a.2.2 y ≠ 0 := near_zero _ _ _ _ _
  exact ⟨(y,0,0),hy,mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr e)
    (turn_ne a.1 0)) (turn_ne a.2.1 0)⟩

theorem witness5 (b : Five) : ∃ q, InFive q ∧ five b q ≠ 0 := by
  obtain ⟨y,hy,e⟩ : ∃ y ∈ Ioo (0:ℝ) 1,
    angular 2 b.1.natAbs (deg3 b.2.1) b.2.2 y ≠ 0 := near_zero _ _ _ _ _
  obtain ⟨p,hp,g⟩ := witness3 b.2.1
  exact ⟨(y,0,p),⟨hy,hp⟩,mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr e)
    (turn_ne b.1 0)) g⟩

theorem nonzero_wave (i : Label) : ∃ p, Inside p ∧ scalar i p ≠ 0 := by
  obtain ⟨x,hx,e⟩ : ∃ x ∈ Ioo (0:ℝ) 1, mode 4 (deg3 i.outer) (dimension i) i.radial x ≠ 0 :=
    near_zero _ _ _ _ _
  obtain ⟨a,ha,u⟩ := witness3 i.outer
  obtain ⟨b,hb,v⟩ := witness5 i.inner
  refine ⟨((x,0,a),b),⟨hx,ha,hb⟩,?_⟩
  apply mul_ne_zero _ v
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr e) (Complex.exp_ne_zero _)) u

theorem nontrivial (i : Label) :
    ∃ p, Inside p ∧ potentialField i p ≠ 0 ∧ metricField i p ≠ 0 := by
  obtain ⟨p,hp,e⟩ := nonzero_wave i
  have h : (0:ℝ) < k i := by
    have := (indices i).1
    exact Nat.cast_pos.mpr (by omega)
  refine ⟨p,hp,mul_ne_zero ?_ e,mul_ne_zero ?_ e⟩
  · cases i.branch <;> norm_num [potentialPart]
  · cases i.branch
    · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr h.ne')
    · exact mul_ne_zero (by norm_num) (by exact_mod_cast (show (k i:ℝ)+4 ≠ 0 by positivity))

end
end Theory.KaluzaKlein
