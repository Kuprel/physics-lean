import physics.CornerCertificate

/-!
# Combining a local branch, a weak-coupling bound and rational samples

The compact comparison can use a certified Lipschitz constant. It is
enough to exhibit any one observable dimension below the threshold at
each retained node. There is no need to follow a fixed branch globally.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Topology Metric
open scoped NNReal

variable {d f : ℂ → ℝ} {S : ℂ → Set ℝ} {H : Hessian}
  {r a A : ℝ} {m Y : ℕ} {K : ℝ≥0}

theorem radius (e : lowest S d) (h : localWitness S (d corner)) :
    ∃ r : ℝ, 0 < r ∧ ∀ τ, chamber τ → τ ≠ corner → dist τ corner < r → d τ < d corner := by
  obtain ⟨s,p,u⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨s,p,fun z c n k => ?_⟩
  obtain ⟨x,t,g⟩ := u (show z ∈ ball corner s ∩ {corner}ᶜ from ⟨k,n⟩)
  exact ((e z c).2 t).trans_lt g

theorem tail_height (p : a < d corner)
    (h : ∀ z, chamber z → 1 ≤ z.im → d z ≤ a + A/z.im) :
    ∃ Y : ℕ, ∀ z, chamber z → (Y:ℝ) < z.im → d z < d corner := by
  obtain ⟨y,b⟩ := exists_nat_gt (max 1 (A/(d corner-a)))
  refine ⟨y,fun z c k => ?_⟩
  obtain ⟨j,i⟩ := max_lt_iff.mp (b.trans k)
  apply (h z c j.le).trans_lt
  have q := (div_lt_iff₀ (sub_pos.mpr p)).mp i
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ c.1,mul_comm]
  exact q

theorem lip_variation (p : 0 < r) (l : LipschitzOnWith K d (band (r/2) Y)) (m : ℕ) :
    variation d r Y m (K/m) := by
  intro z w τ u b
  have e : τ ∈ band (r/2) Y := ⟨u.1,(half_lt_self p).le.trans u.2.1,u.2.2⟩
  have k := l.dist_le_mul τ e z w
  rw [Real.dist_eq,dist_comm τ z] at k
  have g := (abs_le.mp k).2.trans (mul_le_mul_of_nonneg_left b.le K.coe_nonneg)
  rw [← mul_div_assoc,mul_one] at g
  linarith

theorem lip_test (e : lowest S d) (p : 0 < r)
    (nearby : ∀ τ, chamber τ → τ ≠ corner → dist τ corner < r → d τ < d corner)
    (away : ∀ τ, chamber τ → (Y:ℝ) < τ.im → d τ < d corner)
    (l : LipschitzOnWith K d (band (r/2) Y)) :
    selfDualScalarMaximum S ↔
      ∃ m : ℕ, 0 < m ∧ 1/(m:ℝ) ≤ r/2 ∧ samples S (d corner) r Y m (K/m) := by
  constructor
  · intro b
    have fine : ∀ᶠ m : ℕ in atTop, 1/(m:ℝ) < r/2 :=
      tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos p))
    have pass := necessary_samples e b p l.continuousOn (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ))
    obtain ⟨m,t,j,k⟩ := (pass.and ((eventually_gt_atTop 0).and fine)).exists
    exact ⟨m,j,k.le,t⟩
  rintro ⟨m,j,k,t⟩
  exact finite_test e nearby away j k (lip_variation p l m) t

theorem branch_test (e : lowest S d) (h : invariant S) (b : branch S f)
    (v : f 0 = d corner) (u : Second f H)
    (g : fderiv ℝ f 0 ≠ 0 ∨ curvature H < 0) (p : a < d corner)
    (w : ∀ z, chamber z → 1 ≤ z.im → d z ≤ a + A/z.im) :
    ∃ r : ℝ, 0 < r ∧ (∀ τ, chamber τ → τ ≠ corner → dist τ corner < r → d τ < d corner) ∧
      ∃ Y : ℕ, (∀ τ, chamber τ → (Y:ℝ) < τ.im → d τ < d corner) ∧
        ∀ K : ℝ≥0, LipschitzOnWith K d (band (r/2) Y) →
          (selfDualScalarMaximum S ↔
            ∃ m : ℕ, 0 < m ∧ 1/(m:ℝ) ≤ r/2 ∧ samples S (d corner) r Y m (K/m)) := by
  have j : localWitness S (f 0) :=
    g.elim (first_witness h b u.first.self_of_nhds.hasFDerivAt) (second_witness h b u)
  rw [v] at j
  obtain ⟨r,n,c⟩ := radius e j
  obtain ⟨Y,t⟩ := tail_height p w
  exact ⟨r,n,c,Y,t,fun _ l => lip_test e n c t l⟩

end
end Theory.SelfDualCorner
