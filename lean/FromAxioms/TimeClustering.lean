import FromAxioms.TimeSpatial
import FromAxioms.SchwingerMixing

/-!
# Clustering for the local theory

The integrated boundary values intertwine the two spatial actions.
Consequently the unitary identification of Hilbert spaces respects
the whole translation group. Matrix coefficients cluster at either
end of the spatial line.
-/
namespace FromAxioms.TimeClustering
open Filter Topology MeasureTheory
open SmearFourth (Weak)
open BulkDistribution (Plane Test)
open SchwingerVectors (A K)
open SchwingerSpace (space)
open SchwingerSpatial (momentumFlow)
open SectionDecay (Tests)
open TimeRealization (Space)
open TimeIdentification (unitary)
open WightmanDomain (Motion ket transform_ket Ω)
open TimeSpatial (shift)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (hs : 2*t ≤ UniformClustering.radius)
  (M : Space (A ht)) (D : Motion M PlanePoincare)

private theorem integrated {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f g : SectionDecay.Times k → E} (X Y : E)
    (a : Integrable f volume) (b : Integrable g volume)
    (p : ∀ s, ⟪X,f s⟫_ℂ = ⟪Y,g s⟫_ℂ) :
    ⟪X,∫ s, f s⟫_ℂ = ⟪Y,∫ s, g s⟫_ℂ := by
  rw [← integral_inner a,← integral_inner b]
  exact integral_congr_ae (ae_of_all _ p)

theorem boundary (r : ℝ) (X : space ht hs) (F : Tests k) :
    ⟪((momentumFlow ht hs).U r X).val,TimeVectors.vector (A ht) k (shift r F)⟫_ℂ =
      ⟪X.val,TimeVectors.vector (A ht) k F⟫_ℂ := by
  have e (Y : K ht) (G : Tests k) :=
    (tendsto_const_nhds (x := Y) (f := 𝓝[>] (0:ℝ))).inner (𝕜 := ℂ) (TimeVectors.tendsto (A ht) G)
  refine tendsto_nhds_unique_of_eventuallyEq
    (e ((momentumFlow ht hs).U r X).val (shift r F)) (e X.val F) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_two : (0:ℝ) < 2)] with y hy
  have a (G : Tests k) := TimeKernel.integrable (TimeVectors.family (A ht) k) G hy.1 hy.2
  refine integrated ((momentumFlow ht hs).U r X).val X.val (a (shift r F)) (a F) fun s => ?_
  have m (Y : K ht) (G : Tests k) := congrArg (fun z : K ht => ⟪Y,z⟫_ℂ)
    (TimeVectors.value (A ht) s hy.1 (SectionDecay.q s G))
  have d := TimeSpatial.analytic r X F s (TimeGaps.below s hy.1)
  exact (m _ (shift r F)).trans (d.trans (m X.val F).symm)

private theorem compare {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Submodule ℂ E} (T : S ≃ₗᵢ[ℂ] S) {Y Z : S} {v w : E}
    (h : Y.val = v) (g : Z.val = w) (p : ∀ X, ⟪(T X).val,v⟫_ℂ = ⟪X.val,w⟫_ℂ) :
    Y = T Z := by
  apply ext_inner_left ℂ
  intro B
  obtain ⟨X,rfl⟩ := T.surjective B
  rw [T.inner_map_map]
  have a := p X
  rw [← h,← g] at a
  exact a

theorem on_word (r : ℝ) (F : Tests k) :
    unitary hs M (D.U (PlanePoincare.translate (0,r)) (M.j (ket (List.ofFn F)))) =
      (momentumFlow ht hs).U r (unitary hs M (M.j (ket (List.ofFn F)))) := by
  have e (G : Tests k) : (unitary hs M (M.j (ket (List.ofFn G)))).val =
      TimeVectors.vector (A ht) k G :=
    (TimeIdentification.read hs M (M.j (ket (List.ofFn G)))).trans
      ((TimeRealization.embed_word (A ht) M (List.ofFn G)).trans (TimeWords.tensor (A ht) G))
  have d : (List.ofFn F).map (PlanePoincare.translate (0,r) • ·) = List.ofFn (shift r F) := by
    simp only [List.map_ofFn,Function.comp_def,PlanePoincare.translate_test]
    rfl
  have a := (transform_ket (PlanePoincare.translate (0,r)) (List.ofFn F)).trans (congrArg ket d)
  have j := (D.acts (PlanePoincare.translate (0,r)) (ket (List.ofFn F))).trans (congrArg M.j a)
  have m := compare ((momentumFlow ht hs).U r) (e (shift r F)) (e F)
    (fun X => boundary hs r X F)
  exact (congrArg (unitary hs M) j).trans m

private theorem total {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (J : E ≃ₗᵢ[ℂ] F)
    (V : E ≃ₗᵢ[ℂ] E) (W : F ≃ₗᵢ[ℂ] F)
    (j : WightmanDomain.Words Test →ₗ[ℂ] E) (d : DenseRange j)
    (a : ∀ n (G : Tests n), J (V (j (ket (List.ofFn G)))) = W (J (j (ket (List.ofFn G)))))
    (x : E) : J (V x) = W (J x) := by
  refine d.induction_on x
    (isClosed_eq (J.continuous.comp V.continuous) (W.continuous.comp J.continuous)) ?_
  intro u
  induction u using WightmanDomain.induction with
  | zero => simp
  | add x y h k => simp only [map_add,h,k]
  | smul c x h => simp only [map_smul,h]
  | word w => simpa only [List.ofFn_get] using a w.length w.get

theorem spatial (r : ℝ) (x : M.F) :
    unitary hs M (D.U (PlanePoincare.translate (0,r)) x) =
      (momentumFlow ht hs).U r (unitary hs M x) :=
  total (unitary hs M) (D.U (PlanePoincare.translate (0,r))) ((momentumFlow ht hs).U r)
    M.j M.dense (fun _ G => on_word hs M D r G) x

theorem translation (u : Plane) (x : M.F) :
    unitary hs M (D.U (PlanePoincare.translate u) x) = SchwingerSpatial.translate ht hs u (unitary hs M x) := by
  have e : PlanePoincare.translate u = PlanePoincare.clock 0 u.1 * PlanePoincare.translate (0,u.2) := by
    apply PlanePoincare.ext
    · change u = PlaneAction.boost.L 0 (u.1,0) + PlaneAction.boost.L 0 (0,u.2)
      rw [PlaneAction.boost.zero,PlaneAction.boost.zero]
      simp
    exact (zero_add _).symm
  have a := congrArg (fun g => D.U g x) e
  rw [map_mul] at a
  have b := TimeIdentification.time hs M D u.1 (D.U (PlanePoincare.translate (0,u.2)) x)
  have c := congrArg ((SchwingerClock.time ht hs).U u.1) (spatial hs M D u.2 x)
  exact (congrArg (unitary hs M) a).trans (b.trans c)

private theorem carry {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (J : E ≃ₗᵢ[ℂ] F)
    (x y o : E) (v : F) (f : ℝ → E) (g : ℝ → F) (a : J o = v)
    (b : ∀ r, J (f r) = g r) (l : Filter ℝ)
    (p : Tendsto (fun r => ⟪J x,g r⟫_ℂ) l (𝓝 (⟪J x,v⟫_ℂ * ⟪v,J y⟫_ℂ))) :
    Tendsto (fun r => ⟪x,f r⟫_ℂ) l (𝓝 (⟪x,o⟫_ℂ * ⟪o,y⟫_ℂ)) := by
  simpa only [← a,← b,LinearIsometryEquiv.inner_map_map] using p

include hs in
theorem cluster (x y : M.F) (u : ℝ) :
    Tendsto (fun r => ⟪x,D.U (PlanePoincare.translate (u,r)) y⟫_ℂ)
      atTop (𝓝 (⟪x,(Ω M).val⟫_ℂ * ⟪(Ω M).val,y⟫_ℂ)) ∧
    Tendsto (fun r => ⟪x,D.U (PlanePoincare.translate (u,r)) y⟫_ℂ)
      atBot (𝓝 (⟪x,(Ω M).val⟫_ℂ * ⟪(Ω M).val,y⟫_ℂ)) := by
  have h := SchwingerMixing.spacetime ht hs (unitary hs M x) (unitary hs M y) u
  have m := carry (unitary hs M) x y (Ω M).val
    (SchwingerSpace.Ω ht hs) (fun r => D.U (PlanePoincare.translate (u,r)) y)
    (fun r => SchwingerSpatial.translate ht hs (u,r) (unitary hs M y))
    (TimeIdentification.vacuum hs M) (fun r => translation hs M D (u,r) y)
  exact ⟨m atTop h.1,m atBot h.2⟩

end
end FromAxioms.TimeClustering
