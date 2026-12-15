import FromAxioms.ModularStrip

/-!
# Moving and reflecting bounded strip functions

The two half strips allow a midpoint comparison without differentiability
on either edge.
-/

namespace FromAxioms.StripTransforms
noncomputable section
open ModularStrip Complex Set
open scoped ComplexConjugate

variable {F G : ℂ → ℂ}

theorem add (h : Regular F) (k : Regular G) : Regular (F + G) := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := k.bound
  exact ⟨h.hol.add k.hol,a+b,fun z hz =>
    (norm_add_le _ _).trans (add_le_add (ha z hz) (hb z hz))⟩

theorem mul (h : Regular F) (c : ℂ) : Regular (fun z => c * F z) := by
  obtain ⟨a,ha⟩ := h.bound
  refine ⟨h.hol.const_smul c,‖c‖ * a,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ha z hz) (norm_nonneg _)

theorem pre (h : Regular F) (g : ℂ → ℂ) (d : Differentiable ℂ g)
    (a : MapsTo g inside inside) (b : MapsTo g strip strip) : Regular (F ∘ g) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨⟨h.hol.differentiableOn.comp d.differentiableOn a,
    by rw [cl]; exact h.cont.comp d.continuous.continuousOn b⟩, C, fun z hz => hC _ (b hz)⟩

theorem shift (h : Regular F) (t : ℝ) : Regular (fun z => F (z + edge t)) := by
  apply pre h (fun z => z + edge t) (by fun_prop)
  · intro z hz
    change (z + edge t).re ∈ Ioo (0 : ℝ) 1
    simpa [edge] using (show z.re ∈ Ioo (0 : ℝ) 1 from hz)
  intro z hz
  change (z + edge t).re ∈ Icc (0 : ℝ) 1
  simpa [edge] using (show z.re ∈ Icc (0 : ℝ) 1 from hz)

theorem reflect (h : Regular F) : Regular (fun z => conj (F (conj z))) := by
  have b : MapsTo (conj : ℂ → ℂ) strip strip := fun _ hz => hz
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨⟨?_,?_⟩,C,fun z hz => by rw [norm_conj]; exact hC _ (b hz)⟩
  · intro z hz
    have hz' : conj z ∈ inside := hz
    have d := (h.hol.differentiableOn.differentiableAt (opened.mem_nhds hz')).conj_conj
    rw [starRingEnd_self_apply] at d
    exact d.differentiableWithinAt
  rw [cl]
  exact continuous_conj.comp_continuousOn (h.cont.comp continuous_conj.continuousOn b)

theorem half (h : Regular F) {c : ℂ} (a : 0 ≤ c.re) (b : c.re ≤ 1/2) :
    Regular (fun z => F (c + z/2)) := by
  apply pre h (fun z => c + z/2) (by fun_prop)
  · intro z hz
    change z.re ∈ Ioo (0 : ℝ) 1 at hz
    change (c + z/2).re ∈ Ioo (0 : ℝ) 1
    rw [add_re,div_ofNat_re]
    constructor <;> linarith [hz.1,hz.2]
  intro z hz
  change z.re ∈ Icc (0 : ℝ) 1 at hz
  change (c + z/2).re ∈ Icc (0 : ℝ) 1
  rw [add_re,div_ofNat_re]
  constructor <;> linarith [hz.1,hz.2]

theorem lower (h : Regular F) : Regular (fun z => F (z/2)) := by
  simpa using half h (c := 0) (by simp) (by simp)

theorem upper (h : Regular F) : Regular (fun z => F (1/2 + z/2)) :=
  half h (c := 1/2) (by norm_num) (by norm_num)

theorem mid : (1/2 : ℂ) ∈ strip := by
  change (1/2 : ℂ).re ∈ Icc (0 : ℝ) 1
  norm_num

end
end FromAxioms.StripTransforms
