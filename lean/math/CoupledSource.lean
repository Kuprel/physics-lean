import math.CoupledPlane

/-!
# Observed power, hidden coupling and a genuinely coupled wave

The measured trace tests a product of the coupling with intensity.
Even fixing the entire geometry and all probe transition probabilities
does not determine a positive coupling when the source can be rescaled.
-/

namespace Theory.EinsteinGeometry.Wave.Coupled
noncomputable section
open Matrix JacobiEvolution JacobiEvolution.Coupled Set
open scoped Matrix.Norms.Operator ContDiff

def scaleProfile (s : ℝ) (a : Profile) : Profile :=
  ⟨fun t => s * a.fn t,contDiff_const.mul a.smooth⟩

theorem rescale (X : Profiles) {k : ℝ} (hx : 0 < X.κ) (hk : 0 < k) :
    ∃ Y : Profiles, Y.κ = k ∧ Y.field = X.field ∧ Y.wave.patch.g = X.wave.patch.g := by
  let s := Real.sqrt (X.κ / k)
  have sq : s^2 = X.κ / k := Real.sq_sqrt (div_pos hx hk).le
  have eq (t : ℝ) :
      (X.field.K t).trace = k * power (scaleProfile s X.a) (scaleProfile s X.b) t := by
    have h : (X.field.K t).trace = X.κ * power X.a X.b t :=
      tidal_trace X.a X.b X.p X.q X.κ t
    rw [h,power,power]
    simp only [scaleProfile,mul_pow,sq]
    field_simp
  obtain ⟨Y,c,e⟩ := Profiles.as_field (κ := k) X.smooth_field
    (scaleProfile s X.a) (scaleProfile s X.b) eq
  exact ⟨Y,c,e,(Y.metric_iff X).mpr e⟩

variable {E : Type*} {r : Fin 2} {P : E → Report 2} {z : Outcome E}

theorem change_coupling {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (d : SourceFits k r P z) : SourceFits l r P z := by
  obtain ⟨X,τ,c,h,e⟩ := d
  obtain ⟨Y,q,f,g⟩ := rescale X (c.symm ▸ hk) hl
  exact ⟨Y,τ,q,by rw [f]; exact h,by rw [g,f]; exact e⟩

theorem coupling_iff {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    SourceFits k r P z ↔ SourceFits l r P z :=
  ⟨change_coupling hk hl,change_coupling hl hk⟩

theorem trace_nonneg {k : ℝ} (hk : 0 < k) (d : SourceFits k r P z) (e : E) :
    0 ≤ (force r P (time r P e)).trace := by
  obtain ⟨X,τ,c,h,_⟩ := d
  rw [measured_power X h,c]
  exact mul_nonneg hk.le (power_nonneg X.a X.b _)

/-- One independently measured positive intensity determines the coupling. -/
theorem calibrated (X : Profiles) {τ : E → ℝ} (d : Describes r P X.field τ)
    (e : E) {w : ℝ} (pos : 0 < w) (known : power X.a X.b (time r P e) = w) :
    (force r P (time r P e)).trace / w = X.κ := by
  rw [measured_power X d,known,mul_div_cancel_right₀ _ pos.ne']

/-- A vacuum profile with both polarizations. -/
def turning : Profiles :=
  ⟨⟨fun _ => 0,contDiff_const⟩,⟨fun _ => 0,contDiff_const⟩,
    ⟨fun _ => -1/2,contDiff_const⟩,⟨fun u => -u/2,by fun_prop⟩,1⟩

theorem turning_field (t : ℝ) : turning.field.K t = !![1,t;t,-1] := by
  simp [Profiles.field,Profiles.wave,tidal_formula,turning,power]
  all_goals ring_nf; simp

theorem turning_vacuum : turning.wave.patch.G = 0 := by
  have e : turning.wave.H = (plane turning.p turning.q).H := by
    apply point_separates
    intro x
    change turning.p.fn (x 0) * (x 2^2 - x 3^2) +
      turning.q.fn (x 0) * (2 * x 2 * x 3) -
      turning.κ / 4 * (power turning.a turning.b (x 0) * (x 2^2 + x 3^2)) =
      turning.p.fn (x 0) * (x 2^2 - x 3^2) + turning.q.fn (x 0) * (2 * x 2 * x 3)
    simp [power,turning]
  have same : turning.wave = plane turning.p turning.q := by
    unfold Profiles.wave coupled plane
    congr 1
  rw [same]
  exact solution turning.p turning.q

theorem turning_noncommuting {t : ℝ} (ht : t ≠ 0) :
    turning.field.K 0 * turning.field.K t ≠ turning.field.K t * turning.field.K 0 := by
  intro h
  have e := congrArg (fun M : Screen 2 => M 0 1) h
  simp [turning_field,Matrix.mul_apply,Fin.sum_univ_two] at e
  exact ht (by linarith)

theorem turning_realized (r : Fin 2) :
    ∃ I : Set ℝ, ∃ P : I → Report 2, SourceTest 1 r P ∧
      ∃ s t : I, force r P (time r P s) * force r P (time r P t) ≠
        force r P (time r P t) * force r P (time r P s) := by
  obtain ⟨I,d⟩ := some_branch r turning.field
  let P := fun e : I => sample turning.field e.val
  let τ := fun e : I => e.val
  have fit : SourceFits 1 r P (outcome turning.wave.patch.g turning.field τ) :=
    ⟨turning,τ,rfl,d,rfl⟩
  refine ⟨I,P,source_iff.mpr ⟨_,fit,fun _ h => h.fits.unique fit.fits⟩,?_⟩
  obtain ⟨s,hs⟩ := d.launch
  obtain ⟨a,b,z,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.domain.mem_nhds d.launch)
  obtain ⟨u,hu,hb⟩ := exists_between z.2
  obtain ⟨t,ht⟩ := sub (show u ∈ Ioo a b from ⟨z.1.trans hu,hb⟩)
  refine ⟨s,t,?_⟩
  unfold P
  dsimp only at hs ht
  rw [d.elapsed,d.recovery (mem_range_self s),d.recovery (mem_range_self t),hs,ht]
  exact turning_noncommuting hu.ne'

end
end Theory.EinsteinGeometry.Wave.Coupled
