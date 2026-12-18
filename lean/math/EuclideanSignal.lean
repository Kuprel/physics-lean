import math.LaplaceEdge

/-!
# Euclidean mass extraction with imperfect overlaps

A comparison by constant factors is enough, even for complex data. The
mass interval needs only a floor on the visible levels and one trial
level. Neither a pole at the edge nor a finite number of levels is needed.
-/

namespace Theory.EuclideanSignal
noncomputable section
open LaplacePressure PressureSlope Filter Topology Set Real

def Mass (C : ℝ → ℂ) (m : ℝ) : Prop :=
  (∀ᶠ t in atTop, C t ≠ 0) ∧ Tendsto (fun t => -log ‖C t‖ / t) atTop (𝓝 m)

def Compares (C : ℝ → ℂ) (p : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ᶠ t in atTop, exp (p t + a) ≤ ‖C t‖ ∧ ‖C t‖ ≤ exp (p t + b)

variable {C : ℝ → ℂ} {p : ℝ → ℝ} {m a b : ℝ}

theorem Compares.mass (h : Compares C p)
    (v : Tendsto (fun t => -p t / t) atTop (𝓝 m)) : Mass C m := by
  obtain ⟨l,u,r⟩ := h
  have hn : ∀ᶠ t in atTop, C t ≠ 0 :=
    r.mono fun _ ht => norm_pos_iff.mp ((exp_pos _).trans_le ht.1)
  refine ⟨hn,?_⟩
  have aux (d : ℝ) : Tendsto (fun t => -p t / t - d/t) atTop (𝓝 m) := by
    simpa using v.sub (tendsto_id.const_div_atTop d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux u) (aux l)
  · filter_upwards [r,hn,eventually_gt_atTop 0] with t ht ht' pos
    rw [← sub_div,div_le_div_iff_of_pos_right pos]
    have k := log_le_log (norm_pos_iff.mpr ht') ht.2
    rw [log_exp] at k
    linarith
  · filter_upwards [r,eventually_gt_atTop 0] with t ht pos
    rw [← sub_div,div_le_div_iff_of_pos_right pos]
    have k := log_le_log (exp_pos _) ht.1
    rw [log_exp] at k
    linarith

/-- Finite-time contamination is irrelevant if the lighter states can
be separated at large times. In particular complex phases may vary. -/
theorem residual {d : ℝ} (hd : 0 ≤ d) (h1 : d < 1)
    (h : ∀ᶠ t in atTop, |‖C t‖ - exp (p t)| ≤ d * exp (p t)) : Compares C p := by
  refine ⟨log (1-d),log (1+d),?_⟩
  filter_upwards [h] with t ht
  rw [exp_add,exp_add,exp_log (sub_pos.mpr h1),exp_log (by positivity)]
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

variable {ι : Type*} {w E : ι → ℝ}

/-- Two bounds on visible states yield a certified interval for the
large-time limit of a measured signal. -/
theorem extract (h : Data w E p) (obs : Compares C p)
    (floor : ∀ i, 0 < w i → a ≤ E i) (trial : ∃ i, 0 < w i ∧ E i ≤ b) :
    ∃ m ∈ Icc a b, Mass C m ∧ Tendsto (mean w E) atTop (𝓝 m) := by
  obtain ⟨i,hi,lo⟩ := trial
  have low : a ∈ lowerBounds (visible w E) := by
    rintro _ ⟨j,hj,rfl⟩
    exact floor j hj
  have hit : E i ∈ visible w E := ⟨i,hi,rfl⟩
  have gl := isGLB_csInf (show (visible w E).Nonempty from ⟨_,hit⟩) ⟨a,low⟩
  obtain ⟨u,v⟩ := h.edge gl
  exact ⟨_,⟨gl.2 low,(gl.1 hit).trans lo⟩,obs.mass u,v⟩

/-- Combining independent spectral windows. The pion and baryon probes
need not see the same levels. -/
theorem ratio {κ : Type*} {v F : κ → ℝ} {D : ℝ → ℂ} {q : ℝ → ℝ} {c d : ℝ}
    (A : Data w E p) (B : Data v F q) (h : Compares C p) (k : Compares D q)
    (pa : 0 < a) (pc : 0 < c)
    (f : ∀ i, 0 < w i → a ≤ E i) (u : ∃ i, 0 < w i ∧ E i ≤ b)
    (g : ∀ j, 0 < v j → c ≤ F j) (z : ∃ j, 0 < v j ∧ F j ≤ d) :
    ∃ m n : ℝ, 0 < m ∧ 0 < n ∧ Mass C m ∧ Mass D n ∧ n/m ∈ Icc (c/b) (d/a) := by
  obtain ⟨m,⟨am,mb⟩,hm,_⟩ := extract A h f u
  obtain ⟨n,⟨cn,nd⟩,hn,_⟩ := extract B k g z
  have mp := pa.trans_le am
  have np := pc.trans_le cn
  exact ⟨m,n,mp,np,hm,hn,
    div_le_div₀ np.le cn mp mb,div_le_div₀ (np.le.trans nd) nd pa am⟩

end
end Theory.EuclideanSignal
