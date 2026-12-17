import FromAxioms.CyclicIsometry

/-!
# Separating variables in scalar one-particle space

Products of wave functions have factorizing matrix elements and total
complex span. For totality, first test against indicators of sets of
finite measure in the first coordinate. A countable dense family in
the second coordinate then suffices to read off almost every section.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open CyclicIsometry

variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]

abbrev Waves (Z : Type*) [MeasureSpace Z] := Lp ℂ 2 (volume : Measure Z)

theorem product_mem (f : Waves X) (g : Waves Y) :
    MemLp (fun z : X × Y => f z.1 * g z.2) 2 volume := by
  have h : AEStronglyMeasurable (fun z : X × Y => f z.1 * g z.2) volume :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  rw [memLp_two_iff_integrable_sq_norm h]
  simp only [norm_mul,mul_pow]
  exact (Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq

def tensor (f : Waves X) (g : Waves Y) : Waves (X × Y) :=
  (product_mem f g).toLp _

theorem tensor_ae (f : Waves X) (g : Waves Y) :
    ⇑(tensor f g) =ᵐ[volume] fun z => f z.1 * g z.2 :=
  (product_mem f g).coeFn_toLp

theorem first_ae {p : X → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ z : X × Y, p z.1 := Measure.quasiMeasurePreserving_fst.ae h

theorem second_ae {p : Y → Prop} (h : ∀ᵐ y, p y) :
    ∀ᵐ z : X × Y, p z.2 := Measure.quasiMeasurePreserving_snd.ae h

variable [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]

theorem tensor_inner (f u : Waves X) (g v : Waves Y) :
    ⟪tensor f g,tensor u v⟫_ℂ = ⟪f,u⟫_ℂ * ⟪g,v⟫_ℂ := by
  simp only [L2.inner_def]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_ae f g,tensor_ae u v] with z h k
  simp only [h,k,RCLike.inner_apply,map_mul]
  ring

theorem section_mem (u : Waves (X × Y)) :
    ∀ᵐ x, MemLp (fun y => u (x,y)) 2 volume := by
  have k : Integrable (fun p => ‖u p‖ ^ 2) ((volume : Measure X).prod (volume : Measure Y)) :=
    (Lp.memLp u).norm.integrable_sq
  have j : AEStronglyMeasurable (⇑u) ((volume : Measure X).prod (volume : Measure Y)) :=
    Lp.aestronglyMeasurable _
  filter_upwards [k.prod_right_ae,j.prodMk_left] with x hx e
  exact (memLp_two_iff_integrable_sq_norm e).mpr hx

theorem section_inner (u : Waves (X × Y)) (g : Waves Y)
    (h : ∀ f, ⟪tensor f g,u⟫_ℂ = 0) :
    ∀ᵐ x, (∫ y, ⟪g y,u (x,y)⟫_ℂ) = 0 := by
  classical
  let F := fun x => ∫ y, ⟪g y,u (x,y)⟫_ℂ
  have part (s : Set X) (hs : MeasurableSet s) (hfin : volume s < ⊤) :
      IntegrableOn F s ∧ (∫ x in s, F x) = 0 := by
    let f : Waves X := indicatorConstLp 2 hs hfin.ne (1:ℂ)
    have i : Integrable (fun z => ⟪tensor f g z,u z⟫_ℂ)
        ((volume : Measure X).prod (volume : Measure Y)) :=
      L2.integrable_inner _ _
    have b : ⇑f =ᵐ[volume] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    have a : ⇑(tensor f g) =ᵐ[(volume : Measure X).prod (volume : Measure Y)]
        fun z => f z.1 * g z.2 := tensor_ae _ _
    have eq : (fun x => ∫ y, ⟪tensor f g (x,y),u (x,y)⟫_ℂ) =ᵐ[volume] s.indicator F := by
      filter_upwards [Measure.ae_ae_of_ae_prod a,b] with x hx j
      rw [Set.indicator_apply]
      split_ifs with hxs
      · refine integral_congr_ae ?_
        filter_upwards [hx] with y hy
        simp only [hy,j,indicator_of_mem hxs,one_mul]
      rw [← integral_zero Y ℂ]
      refine integral_congr_ae ?_
      filter_upwards [hx] with y hy
      simp only [hy,j,indicator_of_notMem hxs,zero_mul,inner_zero_left]
    refine ⟨(integrable_indicator_iff hs).mp (i.integral_prod_left.congr eq),?_⟩
    rw [← integral_indicator hs,← integral_congr_ae eq,← integral_prod _ i]
    exact h f
  exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (f:=F)
    (fun s hs hf => (part s hs hf).1) (fun s hs hf => (part s hs hf).2)

variable [TopologicalSpace.SeparableSpace (Waves Y)]

theorem tensor_total : Total (fun a : Waves X × Waves Y => tensor a.1 a.2) := by
  intro u h
  let G := TopologicalSpace.denseSeq (Waves Y)
  have b (n : ℕ) := section_inner u (G n) (fun f => h (f,G n))
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [L2.inner_def]
  refine (integral_prod _ (L2.integrable_inner (𝕜:=ℂ) u u)).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [section_mem u,ae_all_iff.mpr b] with x hx j
  let v : Waves Y := hx.toLp _
  have e (w : Waves Y) : ⟪w,v⟫_ℂ = 0 := by
    have k : closure (range G) ⊆ {z | ⟪z,v⟫_ℂ = 0} := by
      refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
        continuous_const)
      rintro _ ⟨n,rfl⟩
      change ⟪G n,v⟫_ℂ = 0
      rw [L2.inner_def,← j n]
      apply integral_congr_ae
      filter_upwards [hx.coeFn_toLp] with y a
      rw [show v y = _ from a]
    exact k (TopologicalSpace.denseRange_denseSeq (Waves Y) w)
  change _ = (0 : ℂ)
  rw [← e v,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with y a
  rw [show v y = _ from a]

end
end FromAxioms.LightFront
