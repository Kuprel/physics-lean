import FromAxioms.LocalGenerators

/-! # Deviation and focusing in the calibrated chart of a null trial -/
namespace FromAxioms.PencilReadout
noncomputable section
open Matrix Curvature Raychaudhuri Horizon RayTransport RayBundle Filter Topology Rays SourceNode

variable {g q : RayTransport.Field} {p k : Pt}

/-- The normalization used to identify the screen is the one at the starting event. -/
theorem trace (chart : A19.nullChart g q p k) {s : Path} (h : Pencil g q p k s) :
    (K g (LC g q) s 0).trace = quad (ric (LC g q) p) k :=
  h.tidal_trace chart.symmetric chart.inverse chart.calibrated

/-- The same local solution has the measured tangent, the Ricci trace and
the quadratic area loss. No continuation through a caustic is asserted. -/
theorem focusing (chart : A19.nullChart g q p k) :
    ∃ s, Pencil g q p k s ∧ (K g (LC g q) s 0).trace = quad (ric (LC g q) p) k ∧
      J g s 0 = 1 ∧ V g s 0 = 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), vel s t ≠ 0 ∧
        pair (atPoint g (pos s t)) (vel s t) (vel s t) = 0 ∧
        0 < (J g s t).det ∧ Deviation (J g s) (V g s) (K g (LC g q) s) t) ∧
      HasDerivAt (expansion (J g s) (V g s)) (-quad (ric (LC g q) p) k) 0 ∧
      Tendsto (fun ε => (1 - (J g s (-ε)).det) / ε ^ 2) (𝓝[>] 0)
        (𝓝 (quad (ric (LC g q) p) k / 2)) := by
  obtain ⟨s,hs,rest⟩ := initial_focusing chart.symmetric chart.inverse chart.calibrated
    chart.light chart.nonzero
  exact ⟨s,hs,trace chart hs,rest⟩

end
end FromAxioms.PencilReadout
