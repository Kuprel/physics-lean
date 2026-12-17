import FromAxioms.SharpAnalytic

/-!
# A moving test at one insertion

Changing a time and the spatial test at that time produces two terms.
For the second term joint continuity suffices, since the difference
quotient is placed entirely inside the multilinear slot.
-/
namespace FromAxioms.SharpAnalytic
open TimeGaps (Points gaps)
open SectionDecay (Profiles Times)
open SliceMaps (Spatial)
open ScalarHamiltonian (vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open Filter Topology Complex Function
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht) {z : Points k}

def form (p : z ∈ tube k) : SectionTransport.Operator k ℂ :=
  ((innerSL ℂ (vacuum A)).restrictScalars ℝ).compContinuousMultilinearMap
    (SliceMaps.operator A some (z := gaps 0 z) p)

theorem form_apply (p : z ∈ tube k) (g : Profiles k) :
    form A p g = M A z g := by
  rw [M,read A p]
  rfl

theorem sub (p : z ∈ tube k) (g : Profiles k) (i : Fin k) (a b : Spatial) :
    M A z (update g i (a-b)) = M A z (update g i a) - M A z (update g i b) := by
  simp only [← form_apply A p]
  exact (form A p).map_update_sub g i a b

theorem smul (p : z ∈ tube k) (g : Profiles k) (i : Fin k) (c : ℝ) (a : Spatial) :
    M A z (update g i (c • a)) = c • M A z (update g i a) := by
  simp only [← form_apply A p]
  exact (form A p).map_update_smul g i c a

private theorem update_slope {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : ℝ} (g : Fin k → Y) (i : Fin k) {G : ℝ → Y} {v : Y} (d : HasDerivAt G v s) :
    Tendsto (fun x : ℝ => update g i (x⁻¹ • (G (s+x) - G s))) (𝓝[≠] 0)
      (𝓝 (update g i v)) :=
  (tendsto_const_nhds (x := g)).update i d.tendsto_slope_zero

theorem varying {s : ℝ} {Z : ℝ → Points k} {G : ℝ → Spatial} {v : Spatial}
    (p : Z s ∈ tube k) (g : Profiles k) (i : Fin k)
    (c : ContinuousAt Z s) (d : HasDerivAt G v s) :
    HasDerivAt (fun r => M A (Z r) (update g i (G r)) - M A (Z r) (update g i (G s)))
      (M A (Z s) (update g i v)) s := by
  have a : Tendsto (fun x : ℝ => Z (s+x)) (𝓝[≠] 0) (𝓝 (Z s)) := by
    have b : Tendsto (fun x : ℝ => s+x) (𝓝[≠] 0) (𝓝 s) := by
      have e : Continuous (fun x : ℝ => s+x) := continuous_const.add continuous_id
      simpa only [add_zero] using (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact c.tendsto.comp b
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have e := (joint A p (update g i v)).tendsto.comp
    (a.prodMk_nhds (update_slope (Y := Spatial) g i d))
  apply e.congr'
  filter_upwards [a.eventually (opened.eventually_mem p)] with x hx
  simp only [Function.comp_apply,Function.uncurry,sub_self,sub_zero,
    smul A hx,sub A hx]

def slide (z : Points k) (i : Fin k) (α : ℂ) (s r : ℝ) :=
  change z i (((r:ℂ)-s)*α)

@[simp] theorem slide_self (z : Points k) (i : Fin k) (α : ℂ) (s : ℝ) :
    slide z i α s s = z := by simp [slide]

theorem slide_cont (z : Points k) (i : Fin k) (α : ℂ) (s : ℝ) :
    Continuous (slide z i α s) :=
  (change_diff i).continuous.comp (continuous_const.prodMk
    ((continuous_ofReal.sub continuous_const).mul continuous_const))

theorem moving {s : ℝ} {G : ℝ → Spatial} {v : Spatial} (p : z ∈ tube k)
    (g : Profiles k) (i : Fin k) (α : ℂ) (d : HasDerivAt G v s) :
    HasDerivAt (fun r => M A (slide z i α s r) (update g i (G r)))
      (α * D A i z (update g i (G s)) + M A z (update g i v)) s := by
  have j : HasDerivAt (fun r : ℝ => ((r:ℂ)-s)*α) α s := by
    simpa only [ofReal_one,one_mul] using
      (((hasDerivAt_id' s).ofReal_comp.sub_const (s:ℂ)).mul_const α)
  have b : HasDerivAt (fun r => M A (slide z i α s r) (update g i (G s)))
      (α * D A i z (update g i (G s))) s := by
    simpa only [smul_eq_mul,Function.comp_def,slide] using
      (derivative A p i (update g i (G s))).scomp_of_eq s j (by simp)
  have a := varying A (Z := slide z i α s) (by rwa [slide_self]) g i
    (slide_cont z i α s).continuousAt d
  rw [slide_self] at a
  simpa only [add_sub_cancel,add_sub_cancel_left,← add_sub_assoc] using b.fun_add a

end
end FromAxioms.SharpAnalytic
