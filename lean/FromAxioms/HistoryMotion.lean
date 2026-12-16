import FromAxioms.HistorySpectrum
import FromAxioms.Stone

/-!
# Reconstruct continuous time evolution from one real reading per history

Assume continuity only at zero of the real part of the overlap of a
history with its own translation. Composition and stationarity turn this
into strong continuity on every vector of the reconstructed Hilbert space.
-/
namespace FromAxioms.HistoryMotion
open Filter Topology LaboratoryLimit LocalVacuum HistorySpectrum
noncomputable section

section Continuity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (D : Multiplicative ℝ →* (E ≃ₗᵢ[ℂ] E))

/-- A single real function controls continuity at every time. -/
theorem motion (x : E)
    (h : ContinuousAt (fun t => (inner ℂ x (D (Multiplicative.ofAdd t) x)).re) 0) :
    Continuous fun t => D (Multiplicative.ofAdd t) x := by
  let f := fun t => D (Multiplicative.ofAdd t) x
  have hz : ContinuousAt f 0 := by
    have hf : f 0 = x := by simp [f]
    have hd (t : ℝ) : dist (f t) (f 0) =
        Real.sqrt (‖x‖^2 - 2 * (inner ℂ x (f t)).re + ‖x‖^2) := by
      rw [dist_comm,hf,dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),
        norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex]
      exact congrArg Real.sqrt (by rw [show ‖f t‖ = ‖x‖ from (D _).norm_map x])
    have hc : ContinuousAt (fun t => dist (f t) (f 0)) 0 := by
      simp_rw [hd]
      exact ((continuousAt_const.sub (continuousAt_const.mul h)).add continuousAt_const).sqrt
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    simpa only [dist_self] using hc.tendsto
  apply continuous_iff_continuousAt.mpr
  intro t
  have l : ContinuousAt (fun r : ℝ => r-t) t := continuousAt_id.sub continuousAt_const
  have hh := ((D (Multiplicative.ofAdd t)).continuous.continuousAt.comp
    (hz.comp_of_eq l (sub_self t)))
  have eq : f = fun r => D (Multiplicative.ofAdd t) (f (r-t)) := by
    funext r
    change D (Multiplicative.ofAdd r) x =
      (D (Multiplicative.ofAdd t) * D (Multiplicative.ofAdd (r-t))) x
    rw [← map_mul,← ofAdd_add,add_sub_cancel]
  change ContinuousAt f t
  rw [eq]
  exact hh

theorem strong {A : Type*} (j : A → E) (dense : DenseRange j)
    (h : ∀ a, ContinuousAt
      (fun t => (inner ℂ (j a) (D (Multiplicative.ofAdd t) (j a))).re) 0) (x : E) :
    Continuous fun t => D (Multiplicative.ofAdd t) x := by
  rw [Metric.continuous_iff]
  intro t ε he
  have hp : 0 < ε/3 := by linarith
  obtain ⟨a,ha⟩ := dense.exists_dist_lt x hp
  obtain ⟨δ,hd,hh⟩ := Metric.continuous_iff.mp (motion D (j a) (h a)) t (ε/3) hp
  refine ⟨δ,hd,fun r hr => ?_⟩
  let U := fun t => D (Multiplicative.ofAdd t)
  apply lt_of_le_of_lt (dist_triangle4_right (U r x) (U t x) (U r (j a)) (U t (j a)))
  rw [(U r).isometry.dist_eq,(U t).isometry.dist_eq]
  have hl : dist (U r (j a)) (U t (j a)) < ε/3 := hh r hr
  linarith

end Continuity

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [AddCommGroup F] [Module ℂ F] (B : Histories A ι F) (s : State A)
    (d : ℝ × ℝ)

def shift (t : ℝ) := B.move (t * d.1) (t * d.2)

def action (hc : compose B) : Multiplicative ℝ →* Module.End ℂ A where
  toFun g := (shift B d (Multiplicative.toAdd g)).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro a
    change B.move (0*d.1) (0*d.2) a = a
    rw [zero_mul,zero_mul,B.origin]
  map_mul' g h := by
    apply LinearMap.ext
    intro a
    change B.move ((g.toAdd + h.toAdd)*d.1) ((g.toAdd + h.toAdd)*d.2) a =
      B.move (g.toAdd*d.1) (g.toAdd*d.2) (B.move (h.toAdd*d.1) (h.toAdd*d.2) a)
    rw [hc,add_mul,add_mul]

def continuousTests :=
  ∀ a, ContinuousAt (fun t => (s.mean (star a * shift B d t a)).re) 0

def implements (T : Stone.Flow s.model.F) :=
  ∀ (t : ℝ) a, T.U t (s.model.j a) = s.model.j (shift B d t a)

/-- Existence and uniqueness of time evolution. No Hilbert space
representation of translations is provided by the experimenter. -/
theorem reconstruction (hc : compose B)
    (inv : ∀ t u a, s.mean (B.move t u a) = s.mean a)
    (h : continuousTests B s d) : ∃! T, implements B s d T := by
  have hi (g : Multiplicative ℝ) (a : A) :
      s.form.inner (action B d hc g a) (action B d hc g a) = s.form.inner a a := by
    change s.mean (star (shift B d g.toAdd a) * shift B d g.toAdd a) =
      s.mean (star a * a)
    rw [← map_star (shift B d g.toAdd),← map_mul (shift B d g.toAdd)]
    exact inv _ _ _
  obtain ⟨D,hD⟩ := GramCompletion.extend s.model (action B d hc) hi
  have life (t : ℝ) (a : A) :
      D (Multiplicative.ofAdd t) (s.model.j a) = s.model.j (shift B d t a) :=
    hD (Multiplicative.ofAdd t) a
  have cont := strong D s.model.j s.model.dense (by
    intro a
    simp_rw [life,s.model.gram]
    exact h a)
  let T : Stone.Flow s.model.F := {
    U t := D (Multiplicative.ofAdd t)
    zero x := by simp
    add t u x := by rw [ofAdd_add,map_mul]; rfl
    strong := cont }
  refine ⟨T,life,fun Q hQ => ?_⟩
  have he : Q.U = T.U := by
    funext t
    apply LinearIsometryEquiv.ext
    intro x
    apply CyclicIsometry.determine (GramCompletion.total s.model)
      (A := (Q.U t).toLinearIsometry) (B := (T.U t).toLinearIsometry) _ x
    exact fun a => (hQ t a).trans (life t a).symm
  suffices ∀ P Q : Stone.Flow s.model.F, P.U = Q.U → P = Q from this _ _ he
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ hU
  dsimp at hU
  cases hU
  rfl

end
end FromAxioms.HistoryMotion
