import math.AnalyticGraph

/-!
# A dense family of analytic vectors forces essential self-adjointness

At any one positive radius, the closed span of the corresponding
initial vectors contains their short trajectories. Iterating a bound
on this span kills the exponential growth of a deficiency functional.
The radius may depend on the initial vector.
-/
namespace Theory.AnalyticOrbit
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex Submodule GraphDeficiency
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Submodule ℂ (H × H)} {w : ℕ → H} {c : ℂ} {r t : ℝ} {z : H}

def starts (G : Submodule ℂ (H × H)) (c : ℂ) {r : ℝ} (p : 0 < r) : Submodule ℝ H where
  carrier := {x | ∃ w, Orbit G c w ∧ Regular r w ∧ w 0 = x}
  zero_mem' := ⟨0,fun _ => by simp; exact G.zero_mem,fun _ => by simp,rfl⟩
  add_mem' := by
    rintro _ _ ⟨v,h,b,rfl⟩ ⟨w,k,d,rfl⟩
    exact ⟨v+w,h.add k,b.add d p.le,rfl⟩
  smul_mem' := by
    rintro a _ ⟨v,h,b,rfl⟩
    exact ⟨a • v,h.smul a,b.smul a,rfl⟩

theorem Orbit.tail (h : Orbit G c w) (b : Regular r w) (p : 0 < r) (n : ℕ) :
    w n ∈ starts G c p := by
  induction n generalizing w with
  | zero => exact ⟨w,h,b,rfl⟩
  | succ n ih => exact ih h.next b.next

variable [CompleteSpace H]

theorem Orbit.in_span (h : Orbit G c w) (b : Regular r w) (p : 0 < r) (a : t ∈ Ioo (-r) r) :
    path w t ∈ (starts G c p).topologicalClosure := by
  apply (starts G c p).isClosed_topologicalClosure.mem_of_tendsto (b.series a)
  exact Eventually.of_forall fun f => (starts G c p).le_topologicalClosure
    ((starts G c p).sum_mem fun n _ => (starts G c p).smul_mem _ (h.tail b p n))

theorem growth_bound (s : G ≤ G.adjoint) (e : c = I ∨ c = -I)
    (j : (z,c • z) ∈ G.adjoint) (p : 0 < r) (a : t ∈ Ioo (-r) r) (m : ℕ) :
    ∀ x ∈ starts G c p, Real.exp t ^ m * ‖⟪z,x⟫_ℂ‖ ≤ ‖z‖ * ‖x‖ := by
  induction m with
  | zero => intro x _; rw [pow_zero,one_mul]; exact norm_inner_le_norm _ _
  | succ m ih =>
    rintro x ⟨v,h,b,rfl⟩
    have d : IsClosed {y : H | Real.exp t ^ m * ‖⟪z,y⟫_ℂ‖ ≤ ‖z‖ * ‖y‖} :=
      isClosed_le (continuous_const.mul (continuous_const.inner continuous_id).norm)
        (continuous_const.mul continuous_id.norm)
    have f : Real.exp t ^ m * ‖⟪z,path v t⟫_ℂ‖ ≤ ‖z‖ * ‖path v t‖ :=
      closure_minimal (fun _ q => ih _ q) d (h.in_span b p a)
    rw [h.isometry s e b a,h.overlap e j b a,← mul_assoc,← pow_succ] at f
    exact f

theorem vanish (s : G ≤ G.adjoint) (e : c = I ∨ c = -I)
    (j : (z,c • z) ∈ G.adjoint) (h : Orbit G c w) (b : Regular r w) (p : 0 < r) :
    ⟪w 0,z⟫_ℂ = 0 := by
  have a : r/2 ∈ Ioo (-r) r := by constructor <;> linarith
  rw [← inner_conj_symm,map_eq_zero,← norm_eq_zero]
  by_contra! q
  have f := lt_of_le_of_ne (norm_nonneg _) (Ne.symm q)
  obtain ⟨m,k⟩ := pow_unbounded_of_one_lt (‖z‖*‖w 0‖ / ‖⟪z,w 0⟫_ℂ‖)
    (Real.one_lt_exp_iff.mpr (half_pos p))
  exact ((div_lt_iff₀ f).mp k).not_ge (growth_bound s e j p a m _ (h.tail b p 0))

theorem essential {ι : Type} {u : ι → H} (d : ∀ x : H, (∀ i, ⟪u i,x⟫_ℂ = 0) → x = 0)
    (hd : Dense {x | ∃ y, (x,y) ∈ G}) (s : G ≤ G.adjoint)
    (a : ∀ c : ℂ, c = I ∨ c = -I → ∀ i,
      ∃ w, Orbit G c w ∧ w 0 = u i ∧ ∃ r : ℝ, 0 < r ∧ Regular r w) :
    IsSelfAdjoint G.toLinearPMap.closure := by
  apply GraphDeficiency.essential hd s
  intro c e z j
  apply d
  intro i
  obtain ⟨v,h,m,r,p,b⟩ := a c e i
  rw [← m]
  exact vanish s e j h b p

end
end Theory.AnalyticOrbit
