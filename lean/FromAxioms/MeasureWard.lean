import FromAxioms.ChiralMeasure

/-!
# From the determinant to the regulated current

Take the derivative with respect to the rotation of a single
multiplet. A factor of g² multiplies the change relative to the flat
background, one factor for each gravitational insertion. Compare this
derivative with the current defined by the heat regulator. The two
cutoffs need not agree at any finite stage.
-/
namespace FromAxioms.MeasureWard
open Filter Topology Charges AnomalyTraces ChiralMeasure ChiralRegulator RegulatedWard
noncomputable section

def flat : Background := ⟨0,0,fun _ => 0,fun _ => Equiv.refl _⟩

variable (R : Regulator) (B : Background) (g : Kind → ℝ) (d : Direction) (k : Kind)

def probe (N : ℕ) (θ : ℝ) :=
  measure R flat N d.a d.b d.u d.t ((1-(g k)^2)*θ) [k] *
  measure R B N d.a d.b d.u d.t ((g k)^2*θ) [k]

def coefficient (N : ℕ) :=
  (1-(g k)^2) * combine d k (density flat N) + (g k)^2 * combine d k (density B N)

theorem derivative (N : ℕ) :
    deriv (probe R B g d k N) 0 = Complex.I * coefficient B g d k N := by
  have he : probe R B g d k N = WardTraces.phase (coefficient B g d k N) := by
    funext θ
    simp only [probe,character,List.map_singleton,List.sum_singleton,ChiralMeasure.rotation,
      ← Complex.exp_add,WardTraces.phase,coefficient,combine]
    push_cast
    congr 1
    ring
  rw [he]
  have h (z : ℂ) : HasDerivAt (WardTraces.phase z) (Complex.I * z) 0 := by
    unfold WardTraces.phase
    simpa using! ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (Complex.I * z)).cexp
  exact (h _).deriv

private theorem partial_limit (B : Background) :
    Tendsto (fun N => combine d k (density B N)) atTop
      (𝓝 (combine d k (fun q => q^3 + ChiralRegulator.index B * q))) := by
  unfold combine weights
  split_ifs <;> repeat' first | apply Tendsto.const_mul | apply Tendsto.add |
    exact density_limit B _

theorem current_from_measure {τ : ℝ} (ht : 0 < τ) :
    Tendsto (fun N => deriv (probe R B g d k N) 0 - Complex.I * current τ B g d k N)
      atTop (𝓝 0) := by
  have h : Tendsto (coefficient B g d k) atTop (𝓝 (limitCharge B g d k)) := by
    unfold coefficient
    convert ((partial_limit d k flat).const_mul (1-(g k)^2)).add
      ((partial_limit d k B).const_mul ((g k)^2)) using 2
    unfold limitCharge combine weights
    simp only [flat,ChiralRegulator.index,Nat.cast_zero]
    split_ifs <;> ring
  simp_rw [derivative]
  simpa only [sub_self] using (h.ofReal.const_mul Complex.I).sub
    ((current_limit ht B g d k).ofReal.const_mul Complex.I)

variable {l : List Kind} (G : Gravity l g) (C : Background)
    (hl : Allowed l) (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    (gauge : consistent R B C l)

include G hl hi gauge in
/-- Every direction and every regular scattering geometry, including
stable corrections to the amplitude. -/
theorem polarization {τ : ℝ} (ht : 0 < τ) (D : Geometry (Channels l)) (A : Background)
    (H : ℕ → (Fin 4 → ℂ) → ℂ) (hh : Stable D H) :
    Stable D (fun N e => amplitude l g A τ D d N e + H N e) := by
  rw [test _ _ _ ht _ _ _ hh,WardTraces.universal l g G.E G.k G.angle G.positive
    G.energy G.transfer G.transverse G.frames]
  exact (criterion R B C l hl hi).mp gauge _ _ _ _ _

include G hl hi gauge in
theorem four_tests {τ : ℝ} (ht : 0 < τ) (D : Geometry (Channels l)) :
    UniversalWard.four l g τ D B C :=
  (UniversalWard.four_iff G D B C ht hl hi).mpr
    (gauge_anomaly_cancellation R B C l hl hi gauge)

end
end FromAxioms.MeasureWard
