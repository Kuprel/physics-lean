import FromAxioms.Horizon

/-!
# Surface gravity along a connected bifurcation surface

Use the squared normal boost rate, independent of a choice of sign
for the normal axes. Parallel transport of this scalar and consistent
orientation suffice to obtain a single nonzero surface gravity.
-/
namespace FromAxioms.StationaryGeometry
noncomputable section
open Set

theorem zeroth_law {X : Type*} (κ : X → ℝ) (x₀ : X) (hx : 0 < κ x₀)
    (orientation : ∀ x, 0 ≤ κ x)
    (paths : ∀ x, ∃ p : ℝ → X, p 0 = x₀ ∧ p 1 = x ∧
      ContinuousOn (fun t => κ (p t)^2) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => κ (p s)^2) 0 t) :
    ∃ k, k ≠ 0 ∧ ∀ x, κ x = k := by
  refine ⟨κ x₀,hx.ne',?_⟩
  intro x
  obtain ⟨p,a,b,cont,flat⟩ := paths x
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) zero_lt_one cont flat
  apply (sq_eq_sq₀ (orientation x) hx.le).mp
  simpa [a,b,sub_eq_zero] using h.symm

/-- The normal boost field has the required fixed set, Killing
derivative and normalization in an adapted local frame. -/
def boost (k : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![k*x 1,k*x 0,0,0]

theorem fixed (k : ℝ) :
    (∀ x : Fin 4 → ℝ, x 0 = 0 → x 1 = 0 → boost k x = 0) ∧
    (∀ i j : Fin 4, (if i = 0 then -1 else (1:ℝ)) * boost k (Pi.single j 1) i +
      (if j = 0 then -1 else (1:ℝ)) * boost k (Pi.single i 1) j = 0) ∧
    (∀ j : Fin 4, 2 ≤ j.val → boost k (Pi.single j 1) = 0) ∧
    boost k (Pi.single 0 1) 1 = k := by
  refine ⟨?_,?_,?_,by simp [boost]⟩
  · intro x h0 h1
    funext i
    fin_cases i <;> simp [boost,h0,h1]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [boost]
  · intro j hj
    funext i
    fin_cases j <;> norm_num at hj <;> fin_cases i <;> simp [boost]

end
end FromAxioms.StationaryGeometry
