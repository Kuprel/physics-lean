import FromAxioms.NullScreens
import FromAxioms.HeatEquation
import FromAxioms.LightSheets

/-!
# Local existence of the optical pencil

Solve the central geodesic, parallel transport of two screen vectors and
the matrix Jacobi equation together by local ODE existence. The curvature
is evaluated on the evolving ray. The initial data are the point, a null
direction and a screen. The screen and null velocity are calibrated at the
point in an orthonormal coordinate chart. No solution of a differential
equation is part of the input.
-/

namespace FromAxioms.PencilExistence
open Matrix Filter Topology Curvature Raychaudhuri Horizon
noncomputable section

abbrev Point := Fin 4 → ℝ
abbrev Field := Matrix (Fin 4) (Fin 4) (SmoothFn 4)
abbrev PathData := Point × (Fin 3 → Point)
abbrev Table := Fin 2 → Fin 2 → ℝ
abbrev State := PathData × Table × Table
abbrev Screen := Matrix (Fin 2) (Fin 2) ℝ

def motion (Γ : Fin 4 → Field) (x : PathData) : PathData :=
  (x.2 0, fun i a => -∑ b, ∑ c, (Γ b a c).val x.1 * x.2 0 b * x.2 i c)

def curvatureAt (g : Field) (Γ : Fin 4 → Field) (p : Point) (a b c d : Fin 4) :=
  (g * curvature (smoothD 4) Γ c d) a b |>.val p

def tidal (g : Field) (Γ : Fin 4 → Field) (x : PathData) : Screen :=
  screenTidal (curvatureAt g Γ x.1) (x.2 0) (fun i => x.2 i.succ)

def rhs (g : Field) (Γ : Fin 4 → Field) (s : State) : State :=
  (motion Γ s.1, s.2.2, fun i j => -(∑ a, tidal g Γ s.1 i a * s.2.1 a j))

private theorem sample (f : SmoothFn 4) : ContDiff ℝ 1 (fun s : State => f.val s.1.1) :=
  ((smooth_contDiff f).of_le (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)))).comp (by fun_prop)

theorem regular (g : Field) (Γ : Fin 4 → Field) : ContDiff ℝ 1 (rhs g Γ) := by
  unfold rhs motion
  apply ContDiff.prodMk
  · apply ContDiff.prodMk
    · fun_prop
    · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun a => ?_
      apply ContDiff.neg
      refine ContDiff.sum fun b _ => ContDiff.sum fun c _ => ?_
      exact ((sample _).mul (by fun_prop)).mul (by fun_prop)
  · apply ContDiff.prodMk
    · fun_prop
    · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
      apply ContDiff.neg
      refine ContDiff.sum fun a _ => ContDiff.mul ?_ (by fun_prop)
      simp only [tidal, screenTidal, Matrix.of_apply, tidalForm, curvatureAt]
      refine ContDiff.sum fun b _ => ContDiff.sum fun c _ => ContDiff.mul (by fun_prop) ?_
      refine ContDiff.sum fun d _ => ContDiff.sum fun e _ => ?_
      exact ((sample _).mul (by fun_prop)).mul (by fun_prop)

private theorem parts {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → E × F} {v : E × F} {t : ℝ}
    (hd : HasDerivAt x v t) :
    HasDerivAt (fun r => (x r).1) v.1 t ∧ HasDerivAt (fun r => (x r).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hd,
   (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hd⟩

theorem exists_pencil (g : Field) (Γ : Fin 4 → Field) (p : Point) (v : Fin 3 → Point) :
    ∃ (x : ℝ → PathData) (J V : ℝ → Screen),
      x 0 = (p,v) ∧ J 0 = 1 ∧ V 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (motion Γ (x t)) t ∧
        Deviation J V (fun s => tidal g Γ (x s)) t := by
  let s₀ : State := ((p,v), fun i j => (1 : Screen) i j, 0)
  have hc := (regular g Γ).contDiffAt (x := s₀)
  obtain ⟨s,hs,ε,he,h⟩ :=
    hc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨fun t => (s t).1, fun t => Matrix.of (s t).2.1,
    fun t => Matrix.of (s t).2.2, by dsimp only; rw [hs], by dsimp only; rw [hs]; rfl, by dsimp only; rw [hs]; rfl, ?_⟩
  filter_upwards [Ioo_mem_nhds (show 0 - ε < 0 by linarith) (show 0 < 0 + ε by linarith)]
    with t ht
  obtain ⟨dx,hj⟩ := parts (h t ht)
  obtain ⟨dj,dv⟩ := parts hj
  exact ⟨dx, ⟨dj,dv⟩⟩


/-- The screen basis, geodesic, transported vectors and Jacobi matrices all
exist for each nonzero null direction. Use a chart orthonormal at the event. -/
theorem initial_focusing (g gi : Field) (Γ : Fin 4 → Field) (p : Point)
    (hi : g * gi = 1) (hg : gᵀ = g) (ht : TorsionFree Γ)
    (hc : Compatible (smoothD 4) Γ g) (hf : gi.map (HeatEquation.ev p) = eta)
    {k : Point} (hk : IsLightRay k) (hn : k ≠ 0) :
    ∃ (x : ℝ → PathData) (J V : ℝ → Screen) (l : Point),
      (x 0).1 = p ∧ (x 0).2 0 = k ∧ ScreenFrame k l (fun i => (x 0).2 i.succ) ∧
      J 0 = 1 ∧ V 0 = 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (motion Γ (x t)) t ∧
        Deviation J V (fun s => tidal g Γ (x s)) t) ∧
      HasDerivAt (expansion J V) (-quad ((ricci (smoothD 4) Γ).map (HeatEquation.ev p)) k) 0 ∧
      Tendsto (fun ε => (1 - (J (-ε)).det) / ε ^ 2) (𝓝[>] 0)
        (𝓝 (quad ((ricci (smoothD 4) Γ).map (HeatEquation.ev p)) k / 2)) := by
  obtain ⟨l,e,he⟩ := exists_screenFrame hk hn
  let v : Fin 3 → Point := ![k, e 0, e 1]
  obtain ⟨x,J,V,hx,hJ,hV,hd⟩ := exists_pencil g Γ p v
  have hv : (x 0).2 0 = k := by rw [hx]; rfl
  have he' : ScreenFrame k l (fun i => (x 0).2 i.succ) := by
    have : (fun i : Fin 2 => (x 0).2 i.succ) = e := by
      rw [hx]
      funext i
      fin_cases i <;> rfl
    rwa [this]
  let R := curvatureAt g Γ p
  have hs : LightSheets.RiemannSymmetries R :=
    LightSheets.atEvent_symmetries _ _ _ (HeatEquation.ev p) (smoothD_commuting 4) ht hg hc
  have hr : ricciOf R = (ricci (smoothD 4) Γ).map (HeatEquation.ev p) := by
    rw [← LightSheets.atEvent_contraction _ Γ g gi _ hi hf]
    change ricciOf R = LightSheets.contraction R
    ext i j
    simp [ricciOf, LightSheets.contraction, eta, Fin.sum_univ_four]
  let K := fun t => tidal g Γ (x t)
  have hp : (x 0).1 = p := by rw [hx]
  have hK : (K 0).trace = quad ((ricci (smoothD 4) Γ).map (HeatEquation.ev p)) k := by
    unfold K tidal
    rw [hp, hv, ← hr]
    apply screen_trace_eq_ricci R (fun a b c d => hs.skew b a c d) _ he'
    intro a b c d
    rw [hs.pair a b d c, hs.skew d c, hs.pair c d]
  have hdet : (J 0).det ≠ 0 := by simp [hJ]
  have hpar : deformation J V 0 = 0 := by simp [deformation, hV]
  refine ⟨x,J,V,l,hp,hv,he',hJ,hV,hd,?_,?_⟩
  · rw [← hK]
    exact focusing J V K hd.self_of_nhds.2 hdet hpar
  · simpa only [hK, hJ, det_one, mul_one] using
      true_area_limit J V K (hd.mono fun _ h => h.2) hdet hpar

end
end FromAxioms.PencilExistence

