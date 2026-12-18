import math.EinsteinWave

/-!
# The exact vacuum equation for the wave metric

The profile may depend arbitrarily on retarded time. Its transverse
Laplacian is the only component left by Ricci contraction. Its full
transverse Hessian can be recovered from the Riemann tensor.
-/
namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Matrix Curvature FirstOrderAction

variable {A : Type*} [CommRing A] [Algebra ℝ A] (W : Wave A)

def laplacian := W.δ 2 (W.δ 2 W.H) + W.δ 3 (W.δ 3 W.H)

theorem along (i : Fin 4) : W.δ 1 (W.δ i W.H) = 0 := by
  rw [W.commute,W.parallel,map_zero]

theorem ricci_entry (b d : Fin 4) :
    W.patch.Ric b d = if b = 0 ∧ d = 0 then -W.laplacian else 0 := by
  rw [Patch.Ric,ricci,Fin.sum_univ_four]
  simp only [W.curvature_block]
  fin_cases b <;> by_cases h : d = 0 <;>
    simp [block,transverse,h,W.along,laplacian]
  abel

theorem ricci_matrix :
    W.patch.Ric = !![-W.laplacian,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,0] := by
  ext b d
  rw [W.ricci_entry]
  fin_cases b <;> fin_cases d <;> simp

theorem scalar_zero : W.patch.R = 0 := by
  rw [← W.patch.tr_ric,Patch.tr,W.ricci_matrix]
  change (inverse W.H * _).trace = 0
  simp [trace,diag_apply,Fin.sum_univ_four,inverse]

theorem einstein : W.patch.G = W.patch.Ric := by
  rw [Patch.einstein_correction,Patch.correct,Patch.tr_ric,W.scalar_zero,
    smul_zero,zero_smul,sub_zero]

theorem vacuum : W.patch.G = 0 ↔ W.laplacian = 0 := by
  rw [W.einstein]
  constructor
  · intro e
    have h := W.ricci_entry 0 0
    simpa [e] using h.symm
  · intro h
    ext b d
    simp [ricci_entry,h]

/-- A cosmological term cannot absorb a nonzero profile Laplacian. -/
theorem empty (Λ κ : ℝ) [Nontrivial A] :
    W.patch.Equation Λ κ 0 ↔ Λ = 0 ∧ W.laplacian = 0 := by
  constructor
  · intro h
    have e := W.patch.scalar_equation h
    have z : algebraMap ℝ A Λ = 0 := by
      simpa [scalar_zero,Patch.tr,show (4 : ℝ) ≠ 0 by norm_num] using e
    have u : Λ = 0 := (algebraMap ℝ A).injective (z.trans (map_zero _).symm)
    exact ⟨u,W.vacuum.mp (by simpa [Patch.Equation,u] using h)⟩
  · rintro ⟨rfl,h⟩
    simp [Patch.Equation,W.vacuum.mpr h]

theorem transverse_curvature (i j : Fin 4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    curvature W.patch.δ W.patch.connection i 0 j 0 = -W.δ i (W.δ j W.H) := by
  rw [W.curvature_block]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [block,transverse]

theorem flat : W.patch.Riem = 0 ↔
    W.δ 2 (W.δ 2 W.H) = 0 ∧ W.δ 2 (W.δ 3 W.H) = 0 ∧ W.δ 3 (W.δ 3 W.H) = 0 := by
  constructor
  · intro h
    have get (i j : Fin 4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
        W.δ i (W.δ j W.H) = 0 := by
      have e := W.transverse_curvature i j hi hj
      rw [W.patch.riemann_recovery,h] at e
      simpa using e.symm
    exact ⟨get _ _ (.inl rfl) (.inl rfl),get _ _ (.inl rfl) (.inr rfl),
      get _ _ (.inr rfl) (.inr rfl)⟩
  · rintro ⟨h2,h,h3⟩
    have e (j : Fin 4) (hj : j = 2 ∨ j = 3) (i : Fin 4) :
        W.δ i (W.δ j W.H) = if i = 0 then W.δ 0 (W.δ j W.H) else 0 := by
      rcases hj with rfl|rfl <;> fin_cases i <;> simp [along,h2,h,h3,W.commute 3 2]
    have t (j : Fin 4) (hj : j = 2 ∨ j = 3) (c d : Fin 4) : W.transverse j c d = 0 := by
      unfold transverse
      rw [e j hj c,e j hj d]
      split_ifs <;> simp
    have z : block (0 : A) 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [block]
    funext a b c d
    rw [Patch.Riem,W.curvature_block,t 2 (.inl rfl),t 3 (.inr rfl),z,Matrix.zero_mul]
    rfl

theorem curved_vacuum (h : W.laplacian = 0)
    (e : W.δ 2 (W.δ 2 W.H) ≠ 0 ∨ W.δ 2 (W.δ 3 W.H) ≠ 0) :
    W.patch.Ric = 0 ∧ W.patch.Weyl ≠ 0 := by
  have hr := W.einstein.symm.trans (W.vacuum.mpr h)
  refine ⟨hr,fun hw => ?_⟩
  have d := W.flat.mp (W.patch.weyl_and_ricci.mpr ⟨hw,hr⟩)
  exact e.elim (fun p => p d.1) (fun p => p d.2.1)

end
end Theory.EinsteinGeometry.Wave
