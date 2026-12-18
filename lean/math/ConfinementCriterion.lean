import math.CutFlux
import math.EuclideanSignal
import math.UnsolvedTargets

/-!
# A sufficient condition for the two parts of U20

The flux law below is a condition on separating observations of
asymptotic particles. It would have to be derived from the gauge theory.
Quadratically growing cuts permit a constant flux at finite energy, as
`CutFlux.quadratic` demonstrates. The two overlap bounds likewise have
to be checked for the actual pion and nucleon operators.
-/

namespace UnsolvedTargets
noncomputable section
open Theory EuclideanSignal LaplacePressure Filter Topology Set

theorem qcd_of_flux_and_windows {G X Y V : Type} [NormedAddCommGroup V]
    {act : G → X → X} {pion nucleon : ℝ → ℂ} {lo hi : ℚ}
    (read : X → Y → V) (sep : Function.Injective read)
    (law : ∀ g x y, ∃ k : ℕ → ℕ, ∃ A : (n : ℕ) → Fin (k n) → V,
      (¬ Summable (fun n => 1 / (k n : ℝ))) ∧
      Tendsto (CutFlux.flux A) atTop (𝓝 (read (act g x) y - read x y)) ∧
      Summable (CutFlux.energy A))
    {ι κ : Type*} {w E : ι → ℝ} {v F : κ → ℝ} {p q : ℝ → ℝ} {a b c d : ℝ}
    (A : Data w E p) (B : Data v F q)
    (h : Compares pion p) (k : Compares nucleon q)
    (pa : 0 < a) (pc : 0 < c)
    (f : ∀ i, 0 < w i → a ≤ E i) (u : ∃ i, 0 < w i ∧ E i ≤ b)
    (g : ∀ j, 0 < v j → c ≤ F j) (z : ∃ j, 0 < v j ∧ F j ≤ d)
    (l : (lo:ℝ) ≤ c/b) (r : d/a ≤ (hi:ℝ)) :
    qcd act pion nucleon lo hi := by
  obtain ⟨m,n,mp,np,hm,hn,ml,mr⟩ := ratio A B h k pa pc f u g z
  exact ⟨CutFlux.fixed act read sep law,m,n,mp,np,hm,hn,l.trans ml,mr.trans r⟩

end
end UnsolvedTargets
