import math.SchrodingerDriven

/-!
# Where a driven weak solution has a strong derivative

At any given time, subtract the free orbit through the present state.
The difference has a strong derivative even if neither summand does.
This gives the exact domain test and the value of the derivative,
without assuming that a time-dependent perturbation preserves the domain.
-/
namespace Theory.SchrodingerMath.Interaction
noncomputable section
open Complex Stone Series Filter Topology
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (F : Flow E)

/-- Moving an operator past a zero increment only uses continuity
on vectors and the isometry identity. -/
theorem moving_increment {u : ℝ → E} {v : E} {t : ℝ} (d : HasDerivAt u v t) :
    HasDerivAt (fun r => F.U r (u r - u t)) (F.U t v) t := by
  have ht : Tendsto (fun h => t + h) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
    simpa only [Pi.add_def,add_zero] using! (continuous_const.add continuous_id : Continuous (fun r => t + r)).continuousAt.tendsto
      |>.mono_left (nhdsWithin_le_nhds (a := 0) (s := {0}ᶜ))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((F.strong v).continuousAt.tendsto.comp ht).congr_dist ?_
  have s := tendsto_iff_dist_tendsto_zero.mp d.tendsto_slope_zero
  refine s.congr fun h => ?_
  simp only [Function.comp_apply,sub_self,map_zero,sub_zero,← Complex.coe_smul,
    ← map_smul,LinearIsometryEquiv.isometry,Isometry.dist_eq]
  exact dist_comm _ _

theorem free_rate (x y : E) (t : ℝ) :
    HasDerivAt (fun r => F.U (r-t) x) (-I • y) t ↔ (x,y) ∈ (generator F).graph := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · intro d
    have p : HasDerivAt (fun s => F.U s x) (-I • y) 0 := by
      simpa using HasDerivAt.comp_add_const 0 t (by simpa using d :
        HasDerivAt (fun r => F.U (r-t) x) (-I • y) (0+t))
    let z : (generator F).domain := ⟨x,p.differentiableAt⟩
    exact ⟨z,rfl,smul_right_injective E (neg_ne_zero.mpr I_ne_zero)
      ((at_zero F z).unique p)⟩
  · rintro ⟨z,rfl,rfl⟩
    exact HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact at_zero F z)

variable [CompleteSpace E] {V : ℝ → E →L[ℂ] E} {T A : D → E} {ψ : ℝ → E}

theorem relative_rate (b : Tests F T A) (h : Regular V)
    (q : Tested T A V ψ) (t : ℝ) :
    HasDerivAt (ψ - fun r => F.U (r-t) (ψ t)) (-I • V t (ψ t)) t := by
  have d := moving_increment F (to_picture F b h q t)
  have eq (r : ℝ) : F.U r (pull F ψ r - pull F ψ t) = ψ r - F.U (r-t) (ψ t) := by
    rw [map_sub,pull,pull,← F.add,add_neg_cancel,F.zero,← F.add,sub_eq_add_neg r t]
  simp only [eq] at d
  simpa only [Pi.sub_def,map_smul,rotate_apply,pull,← F.add,add_neg_cancel,F.zero] using d

/-- Graph characterization of the equation, valid for time-dependent
driving. It is local in time and makes no differentiability assumption. -/
theorem rate_iff (b : Tests F T A) (h : Regular V) (q : Tested T A V ψ)
    (t : ℝ) (y : E) :
    HasDerivAt ψ (-I • (y + V t (ψ t))) t ↔ (ψ t,y) ∈ (generator F).graph := by
  rw [← free_rate F _ _ t,smul_add]
  have d := relative_rate F b h q t
  constructor
  · intro p
    simpa only [sub_sub_cancel,add_sub_cancel_right] using p.sub d
  · intro p
    simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,add_comm,
      sub_add_cancel] using d.add p

theorem differentiable_iff (b : Tests F T A) (h : Regular V) (q : Tested T A V ψ)
    (t : ℝ) : DifferentiableAt ℝ ψ t ↔ ψ t ∈ (generator F).domain := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · intro d
    refine ⟨I • deriv ψ t - V t (ψ t),(rate_iff F b h q t _).mp ?_⟩
    rw [sub_add_cancel,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]
    exact d.hasDerivAt
  · rintro ⟨y,hy⟩
    exact ((rate_iff F b h q t y).mpr hy).differentiableAt

end
end Theory.SchrodingerMath.Interaction
